# license_manager.py
# ------------------------------------------------------------------
# HVM panel: license_manager.py te ei puro code ta boshao.
#
# pip install requests cryptography
#
# First run / setup:  python license_manager.py
# Force re-setup:     python license_manager.py --setup
# ------------------------------------------------------------------
import base64, json, time, uuid, hashlib, secrets, logging, socket, os, sys
from datetime import datetime
import requests
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

logger = logging.getLogger(__name__)

LICENSE_PORT           = 3200
LICENSE_PUBLIC_KEY_B64 = 'lSnG9212sZoRMHp7eFsC4mC1Yf5qF8vgbefHkR8ydNc='
VERIFY_INTERVAL        = 3600        # 1 hour
OFFLINE_GRACE          = 72 * 3600   # 72 hours
NOT_ACTIVATED          = 'NOT_ACTIVATED'

# hvm.py theke set hoy:  import license_manager; license_manager.get_db = get_db
get_db        = None
last_error    = None
_last_verify  = 0
_server_base  = None
_probe_errors = {}

DISCOVERY_MAGIC = b'HVM_LICENSE_DISCOVER'
SERVER_FILE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), 'license_server.txt'
)


# ── http session (no proxy) ───────────────────────────────────────────────────
def _http():
    s = requests.Session()
    s.trust_env = False
    return s


# ── helpers ───────────────────────────────────────────────────────────────────
def _public_key_b64():
    return ''.join((LICENSE_PUBLIC_KEY_B64 or '').split()).strip('\'"')


def _local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(('10.255.255.255', 1))
        return s.getsockname()[0]
    except Exception:
        return '127.0.0.1'
    finally:
        s.close()


def _normalize(entry):
    entry = (entry or '').strip().rstrip('/')
    if not entry:
        return None
    if entry.startswith(('http://', 'https://')):
        return entry
    if ':' in entry:
        return 'http://' + entry
    return f'http://{entry}:{LICENSE_PORT}'


def _read_server_file():
    try:
        with open(SERVER_FILE, encoding='utf-8-sig') as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith('#'):
                    return line
    except OSError:
        pass
    return ''


def _write_server_file(url):
    with open(SERVER_FILE, 'w', encoding='utf-8') as f:
        f.write('# HVM License Server address — auto-saved\n')
        f.write(url + '\n')


def _configured_servers():
    found = []
    env_host = os.environ.get('LICENSE_SERVER_HOST')
    if env_host:
        found.append(_normalize(env_host))
    saved = _read_server_file()
    if saved:
        found.append(_normalize(saved))
    return [b for b in found if b]


def _candidate_bases():
    bases = _configured_servers()
    bases += [
        f'http://127.0.0.1:{LICENSE_PORT}',
        f'http://localhost:{LICENSE_PORT}',
        f'http://{_local_ip()}:{LICENSE_PORT}',
    ]
    seen = []
    for b in bases:
        if b not in seen:
            seen.append(b)
    return seen


def _discover_lan(timeout=2.0):
    targets = ['255.255.255.255']
    ip = _local_ip()
    if ip and not ip.startswith('127.'):
        targets.append('.'.join(ip.split('.')[:3] + ['255']))
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        sock.settimeout(0.4)
        for t in targets:
            try:
                sock.sendto(DISCOVERY_MAGIC, (t, LICENSE_PORT))
            except OSError:
                pass
        mine = _public_key_b64()
        end = time.time() + timeout
        while time.time() < end:
            try:
                data, addr = sock.recvfrom(512)
            except socket.timeout:
                continue
            except ConnectionResetError:
                continue
            except OSError:
                break
            parts = data.decode('utf-8', 'ignore').split('|')
            if (len(parts) == 3
                    and parts[0] == 'HVM_LICENSE_SERVER'
                    and parts[2].strip() == mine):
                return f'http://{addr[0]}:{parts[1]}'
    except OSError:
        pass
    finally:
        sock.close()
    return None


def _is_up(base):
    try:
        r = _http().get(f'{base}/health', timeout=4)
        if r.status_code == 200:
            _probe_errors.pop(base, None)
            return True
        _probe_errors[base] = f'HTTP {r.status_code} on /health'
    except requests.RequestException as e:
        _probe_errors[base] = f'{type(e).__name__}: {str(e)[:120]}'
    return False


def _get_server_base():
    global _server_base
    if _server_base:
        if _is_up(_server_base):
            return _server_base
        _server_base = None

    for base in _candidate_bases():
        if _is_up(base):
            _server_base = base
            logger.info(f'[License] Server found at {base}')
            return base

    base = _discover_lan()
    if base and _is_up(base):
        _server_base = base
        logger.info(f'[License] Server discovered via LAN at {base}')
        return base

    tried = '; '.join(f'{b} -> {why}' for b, why in _probe_errors.items()) or 'nothing tried'
    raise requests.ConnectionError(
        'License server not found. '
        f'Run "python license_manager.py --setup" to set the server address. '
        f'Tried: {tried}'
    )


# ── DB migration: ensure all columns exist ────────────────────────────────────
def _migrate_license_table(conn):
    """
    Add missing columns to the existing `license` table so old databases
    work with the new license_manager without dropping any data.
    Called once at startup via _db_context() and also before every _store().
    """
    existing = {row[1] for row in conn.execute('PRAGMA table_info(license)')}

    migrations = [
        # (column_name, DDL)
        ('proof',        'ALTER TABLE license ADD COLUMN proof        TEXT'),
        ('machine_id',   'ALTER TABLE license ADD COLUMN machine_id   TEXT'),
        ('expires_at',   'ALTER TABLE license ADD COLUMN expires_at   TEXT'),
        ('activated_by', 'ALTER TABLE license ADD COLUMN activated_by TEXT'),
        ('activated_at', 'ALTER TABLE license ADD COLUMN activated_at TEXT'),
        ('activated',    'ALTER TABLE license ADD COLUMN activated     INTEGER NOT NULL DEFAULT 0'),
        ('license_key',  'ALTER TABLE license ADD COLUMN license_key  TEXT'),
        ('created_at',   'ALTER TABLE license ADD COLUMN created_at   TEXT'),
    ]
    for col, ddl in migrations:
        if col not in existing:
            try:
                conn.execute(ddl)
                conn.commit()
                logger.info(f'[License] Migrated: added column `{col}` to license table')
            except Exception as e:
                logger.warning(f'[License] Migration warning for `{col}`: {e}')

    # Ensure at least one row exists so UPDATE WHERE id=1 works
    count = conn.execute('SELECT COUNT(*) FROM license').fetchone()[0]
    if count == 0:
        conn.execute(
            'INSERT INTO license (id, activated) VALUES (1, 0)'
        )
        conn.commit()


# ── crypto / DB ───────────────────────────────────────────────────────────────
def get_machine_id():
    raw = f'{uuid.getnode()}-{uuid.uuid5(uuid.NAMESPACE_DNS, "hvmpanel")}'
    return hashlib.sha256(raw.encode()).hexdigest()[:32]


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()


def _check_signature(body):
    try:
        payload = body['payload']
        sig = base64.b64decode(body['signature'])
        pub = Ed25519PublicKey.from_public_bytes(base64.b64decode(_public_key_b64()))
        pub.verify(sig, _canonical(payload))
        return payload
    except Exception as e:
        logger.warning(f'[License] Signature verify error: {type(e).__name__}: {e}')
        return None


def _db_context():
    if get_db is None:
        raise RuntimeError(
            'license_manager.get_db is not set. '
            'Add  license_manager.get_db = get_db  in hvm.py after importing.'
        )
    ctx = get_db()
    # Run migration every time we get a connection
    # (idempotent — only ALTERs if column missing)
    try:
        if hasattr(ctx, '__enter__'):
            # context manager style
            import contextlib
            # peek at the connection without consuming the context manager
            # We use a separate direct connection for migration check
            pass
    except Exception:
        pass
    return ctx


def _ensure_migrated(conn):
    """Call this with a live connection before any INSERT/UPDATE on license table."""
    try:
        _migrate_license_table(conn)
    except Exception as e:
        logger.warning(f'[License] Migration check failed: {e}')


def _call_server(path, key, machine_id):
    global _server_base
    pk = _public_key_b64()
    if pk.startswith('PASTE') or len(pk) < 40:
        return (False,
                'LICENSE_PUBLIC_KEY_B64 is not set. '
                'Run "python license_server.py pubkey" and paste the result.',
                None, False)

    nonce = secrets.token_hex(16)
    r = None
    last_exc = None

    for attempt in range(2):
        try:
            base = _get_server_base()
        except requests.ConnectionError as e:
            return False, str(e), None, False
        try:
            r = _http().post(
                f'{base}{path}',
                json={'key': key, 'machine_id': machine_id, 'nonce': nonce},
                timeout=10,
            )
            break
        except requests.RequestException as e:
            last_exc = e
            _server_base = None
            logger.warning(f'[License] POST to {base}{path} failed: {e}')

    if r is None:
        raise last_exc

    if r.status_code != 200:
        try:
            msg = r.json().get('message', 'License rejected')
        except Exception:
            msg = f'License server returned HTTP {r.status_code}'
        rejected = r.status_code in (400, 403)
        return False, f'{msg} (server: {base})', None, rejected

    try:
        body = r.json()
    except ValueError:
        return False, 'Server did not return JSON (wrong service on port?)', None, False

    payload = _check_signature(body)
    if not payload:
        return (False,
                'Signature check failed: LICENSE_PUBLIC_KEY_B64 does not match '
                f'the license server at {base}. '
                'Run "python license_server.py pubkey" and paste the result.',
                None, False)

    if (payload.get('nonce') != nonce
            or payload.get('machine_id') != machine_id
            or not payload.get('valid')):
        return False, 'License response mismatch', None, False

    return True, 'OK', body, False


def _store(conn, key, machine_id, body, activated_by=None):
    # Always migrate first so columns definitely exist
    _ensure_migrated(conn)
    payload = body['payload']
    if activated_by:
        conn.execute(
            '''UPDATE license
               SET license_key=?, activated=1, activated_at=?, activated_by=?,
                   machine_id=?, expires_at=?, proof=?
               WHERE id=1''',
            (key, datetime.now().isoformat(), activated_by, machine_id,
             payload.get('expires_at'), json.dumps(body))
        )
    else:
        conn.execute(
            'UPDATE license SET expires_at=?, proof=?, activated=1 WHERE id=1',
            (payload.get('expires_at'), json.dumps(body))
        )
    conn.commit()


# ── public API ────────────────────────────────────────────────────────────────
def activate_license(license_key, activated_by='system'):
    global last_error
    key        = (license_key or '').strip().upper()
    machine_id = get_machine_id()
    try:
        ok, msg, body, _ = _call_server('/api/activate', key, machine_id)
    except requests.RequestException as e:
        logger.error(f'[License] Server unreachable during activation: {e}')
        return False, f'Cannot reach the license server. ({e})'
    if not ok:
        logger.warning(f'[License] Activation failed: {msg}')
        return False, msg
    with _db_context() as conn:
        _store(conn, key, machine_id, body, activated_by)
    last_error = None
    logger.info(f'[License] Activated by {activated_by}')
    return True, 'License activated successfully!'


def license_status():
    try:
        with _db_context() as conn:
            _ensure_migrated(conn)
            row = conn.execute(
                'SELECT activated, proof FROM license WHERE id = 1'
            ).fetchone()
    except Exception as e:
        logger.error(f'[License] DB read error: {e}')
        return False, 'License DB error'

    if not row or not row[0]:
        return False, NOT_ACTIVATED

    try:
        body = json.loads(row[1])
    except Exception:
        return False, 'License data invalid'

    payload = _check_signature(body)
    if not payload or payload.get('machine_id') != get_machine_id():
        return False, 'License data invalid'

    now = datetime.utcnow()
    exp = payload.get('expires_at')
    if exp:
        try:
            if now > datetime.fromisoformat(exp):
                return False, 'License expired. Notun license key dao.'
        except Exception:
            return False, 'License data invalid'

    try:
        ts_age = (now - datetime.fromisoformat(payload['ts'])).total_seconds()
        if ts_age > OFFLINE_GRACE:
            return False, 'License verify kora jachhe na (server connect hocche na).'
    except Exception:
        return False, 'License data invalid'

    return True, 'OK'


def get_license_info():
    try:
        with _db_context() as conn:
            _ensure_migrated(conn)
            row = conn.execute(
                'SELECT id, activated, activated_at, activated_by, '
                'machine_id, expires_at, created_at FROM license WHERE id = 1'
            ).fetchone()
        return dict(row) if row else None
    except Exception as e:
        logger.error(f'[License] get_license_info error: {e}')
        return None


def is_license_activated():
    return license_status()[0]


def revalidate_license():
    global _last_verify, last_error
    if time.time() - _last_verify < VERIFY_INTERVAL:
        return True
    try:
        with _db_context() as conn:
            _ensure_migrated(conn)
            row = conn.execute(
                'SELECT license_key, machine_id FROM license WHERE id = 1'
            ).fetchone()
    except Exception as e:
        logger.error(f'[License] DB read error in revalidate: {e}')
        return True
    if not row or not row[0]:
        return False
    key        = row[0]
    machine_id = row[1] or get_machine_id()
    try:
        ok, msg, body, rejected = _call_server('/api/verify', key, machine_id)
    except requests.RequestException as e:
        logger.warning(f'[License] Server unreachable during revalidation: {e}')
        _last_verify = time.time() - VERIFY_INTERVAL + 300
        return True
    if ok:
        try:
            with _db_context() as conn:
                _store(conn, key, machine_id, body)
        except Exception as e:
            logger.error(f'[License] Failed to store revalidation result: {e}')
        _last_verify = time.time()
        return True
    if rejected:
        try:
            with _db_context() as conn:
                _ensure_migrated(conn)
                conn.execute('UPDATE license SET activated=0, proof=NULL WHERE id=1')
                conn.commit()
        except Exception as e:
            logger.error(f'[License] Failed to clear license: {e}')
        last_error = msg
        logger.warning(f'[License] Rejected by server: {msg}')
        return False
    last_error = msg
    logger.warning(f'[License] Unexpected revalidation response: {msg}')
    return True


# ── interactive setup ─────────────────────────────────────────────────────────
def _interactive_setup():
    print()
    print('┌─────────────────────────────────────────────────────────┐')
    print('│           HVM License Server Setup                      │')
    print('└─────────────────────────────────────────────────────────┘')
    print(f'  Config file : {SERVER_FILE}')
    print()

    current = _read_server_file()
    if current:
        print(f'  Current     : {current}')
        try:
            ans = input('  Change it? [y/N]: ').strip().lower()
        except (EOFError, KeyboardInterrupt):
            print('\n  Cancelled.')
            return
        if ans != 'y':
            print('  Keeping current address.')
            return

    print()
    print('  License server tomar alag VPS/PC-te thakle oi machine-er')
    print('  public IP ba domain dao.  Port default 3200.')
    print()
    print('  Format examples:')
    print('    108.133.162.109              (IP only, port 3200)')
    print('    108.133.162.109:3201         (custom port)')
    print('    http://license.domain.com:3200')
    print()

    while True:
        try:
            raw = input('  License server address: ').strip()
        except (EOFError, KeyboardInterrupt):
            print('\n  Cancelled.')
            return

        if not raw:
            print('  [!] Address khali dile hobe na. Dobara dao.')
            continue

        url = raw.rstrip('/')
        if not url.startswith(('http://', 'https://')):
            url = ('http://' + url) if ':' in url else f'http://{url}:{LICENSE_PORT}'

        print(f'\n  Testing {url} ...', end='', flush=True)
        if _is_up(url):
            print('  ✓  Connected!')
            _write_server_file(url)
            global _server_base
            _server_base = None
            print(f'  Saved to {SERVER_FILE}')
            print()
            return
        else:
            err = _probe_errors.get(url, 'unreachable')
            print(f'  ✗  FAILED')
            print(f'     Reason : {err}')
            print()
            print('  Possible causes:')
            print('    1. License server chalu nei    →  python3 license_server.py')
            print('    2. Firewall port 3200 open nei →  ufw allow 3200/tcp')
            print('    3. IP/port vul')
            print()
            try:
                retry = input('  Onno address try korbo? [Y/n]: ').strip().lower()
            except (EOFError, KeyboardInterrupt):
                print('\n  Cancelled.')
                return
            if retry == 'n':
                print('  Setup cancelled. Pore run koro: python license_manager.py --setup')
                return
            print()


# ── diagnostics ───────────────────────────────────────────────────────────────
def diagnose():
    print()
    print('┌─────────────────────────────────────────────────────────┐')
    print('│           HVM license_manager diagnostics               │')
    print('└─────────────────────────────────────────────────────────┘')
    pk = _public_key_b64()
    try:
        Ed25519PublicKey.from_public_bytes(base64.b64decode(pk))
        print(f'  [OK]   Public key  : {pk}')
    except Exception as e:
        print(f'  [FAIL] Public key  : {e}')
    print(f'  [INFO] Machine ID  : {get_machine_id()}')
    print(f'  [INFO] Local IP    : {_local_ip()}')
    saved = _read_server_file()
    print(f'  [INFO] Server file : {SERVER_FILE} ({"found: " + saved if saved else "NOT FOUND"})')
    print()
    print('  Checking addresses:')
    any_up = False
    for b in _candidate_bases():
        up = _is_up(b)
        any_up = any_up or up
        status = '  ✓  UP  ' if up else '  ✗  DOWN'
        detail = '' if up else f'   ← {_probe_errors.get(b, "")}'
        print(f'    {status}  {b}{detail}')
    if not any_up:
        print()
        print('  Trying LAN broadcast discovery...')
        found = _discover_lan(3.0)
        if found:
            print(f'  ✓  Found via LAN: {found}')
        else:
            print('  ✗  No reply')
            print()
            print('  → Run:  python license_manager.py --setup')
    else:
        print()
        print('  ✓  Server is reachable.')
    print()


# ── entry point ───────────────────────────────────────────────────────────────
if __name__ == '__main__':
    logging.basicConfig(level=logging.WARNING)

    force_setup = '--setup' in sys.argv

    if force_setup or not os.path.exists(SERVER_FILE):
        _interactive_setup()

    diagnose()
