#!/usr/bin/env python3
# hvm.py - HVM Panel - Full Web-Based LXC Container VPS Management System
# Version: 8.0-FIXED - FIXED

import os
import sys
import json
import time
import shlex
import shutil
import asyncio
import sqlite3
import random
import threading
import logging
import subprocess
import ipaddress
import socket
import requests
import urllib3
import secrets
import hashlib

# Disable SSL warnings for nodes with verify_ssl=False
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
import hmac
import base64
import uuid
import re
from datetime import datetime, timedelta
from datetime import timezone
from typing import Optional, List, Dict, Any, Tuple, Union
from functools import wraps
from contextlib import contextmanager
from pathlib import Path
from urllib.parse import urlencode, parse_qs

# Web framework imports
import flask
from flask import Flask, render_template, request, jsonify, redirect, url_for, session, flash, send_file, send_from_directory, make_response, current_app, abort
from flask_login import LoginManager, UserMixin, login_user, login_required, logout_user, current_user
from werkzeug.security import generate_password_hash, check_password_hash
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.utils import secure_filename
from werkzeug.datastructures import FileStorage
import tempfile

app = Flask(__name__)
# ============================================================================
# Snapshot block part 1: everything EXCEPT the @socketio.on(...) events.
#
# Paste this right ABOVE the first line that says  @socketio.on('snapshot:list')
# (and above the _sio_snapshot_access helper, if you pasted that earlier).
#
# Before pasting, check which of these already exist so nothing is defined twice:
#   grep -n "MAX_SNAPSHOTS_PER_VPS\|def _list_snapshots\|def _snapshot_transfer_block_reason\|def _post_restore_fixups\|def _sio_snapshot_access" hvm.py
# Delete from this file whatever the grep already finds.
# ============================================================================
import tempfile

MAX_SNAPSHOTS_PER_VPS = 3                      # normal users (admins = unlimited)
MAX_SNAPSHOT_UPLOAD_BYTES = 10 * 1024 ** 3     # 10 GB
SNAPSHOT_NAME_RE = re.compile(r'^[A-Za-z0-9][A-Za-z0-9_\-]{0,62}$')
SNAPSHOT_UPLOAD_EXTS = ('.tar.gz', '.tgz', '.tar.xz', '.tar')
BUSY_STATUSES = ('installing', 'reinstalling', 'transferring', 'migrating')


def _snapshot_vps_or_error(vps_id):
    """Returns (vps, None) or (None, (json_response, http_code))."""
    vps = get_vps_by_id(vps_id)
    if not vps:
        return None, (jsonify({'success': False, 'error': 'VPS not found'}), 404)
    if vps['user_id'] != current_user.id and not current_user.is_admin:
        return None, (jsonify({'success': False, 'error': 'Access denied'}), 403)
    if is_vps_suspended(vps) and not current_user.is_admin:
        return None, (jsonify({'success': False, 'error': 'VPS is suspended'}), 403)
    if vps.get('status') in BUSY_STATUSES:
        return None, (jsonify({'success': False,
                               'error': f"VPS is busy ({vps.get('status')}), try again later"}), 409)
    return vps, None


def _snapshot_download_block_reason(vps):
    node = get_node(vps['node_id'])
    if node and is_proxmox_node(node):
        return 'Proxmox snapshots live inside Proxmox (use Proxmox backup to export them)'
    return None


def _snapshot_transfer_block_reason(vps):
    """Upload only works for LXC containers on the local node."""
    node = get_node(vps['node_id'])
    if node and is_proxmox_node(node):
        return 'Snapshot upload is not available for Proxmox VPS'
    if not node or not node.get('is_local'):
        return 'Snapshot download/upload is only available for VPS on the local node'
    meta = vps.get('metadata') or {}
    if isinstance(meta, str):
        try:
            meta = json.loads(meta)
        except Exception:
            meta = {}
    if (meta.get('vps_type') or 'lxc') == 'kvm_vm':
        return 'Snapshot download/upload is not supported for virtual machine (KVM VM) snapshots'
    return None


def _pve_snap_ctx(vps):
    node = get_node(vps['node_id'])
    if not node or not is_proxmox_node(node):
        return None
    api = ProxmoxAPI.for_node(node, timeout=30)
    vmid, kind, pn = _pve_vps_ref(vps['container_name'], node)
    return api, pn, kind, vmid


def _pve_snapshots(vps, ctx):
    api, pn, kind, vmid = ctx
    snaps = []
    for it in api.get(f"/nodes/{pn}/{kind}/{vmid}/snapshot") or []:
        if it.get('name') == 'current':
            continue
        ts = it.get('snaptime')
        created = datetime.fromtimestamp(int(ts)).isoformat() if ts else ''
        snaps.append({'name': it['name'], 'created_at': created,
                      'created_at_display': created[:19].replace('T', ' '),
                      'stateful': bool(it.get('vmstate')), 'expires_at': None})
    snaps.sort(key=lambda x: x['created_at'], reverse=True)
    return snaps


def _list_snapshots(vps):
    _ctx = _pve_snap_ctx(vps)
    if _ctx:
        return _pve_snapshots(vps, _ctx)
    c = vps['container_name']
    out = run_sync(execute_lxc(
        c, f"query /1.0/instances/{c}/snapshots?recursion=1",
        node_id=vps['node_id'], timeout=30, operation_type="general"))
    items = json.loads(out) if isinstance(out, str) and out.strip() else []
    snaps = []
    for it in items:
        created = it.get('created_at') or ''
        snaps.append({
            'name': (it.get('name') or '').split('/')[-1],
            'created_at': created,
            'created_at_display': created[:19].replace('T', ' ') if created else '',
            'stateful': bool(it.get('stateful')),
            'expires_at': it.get('expires_at'),
        })
    snaps.sort(key=lambda s: s['created_at'], reverse=True)
    return snaps


def _post_restore_fixups(vps):
    """Snapshot restore rolls back config/devices too, so re-apply what the panel owns."""
    c, node_id = vps['container_name'], vps['node_id']
    try:
        ram_mb = int(str(vps['ram']).replace('GB', '').strip()) * 1024
        cpu = int(vps['cpu'])
        disk = int(str(vps['storage']).replace('GB', '').strip())
        for cmd in (f"config set {c} limits.memory {ram_mb}MB",
                    f"config set {c} limits.cpu {cpu}",
                    f"config device set {c} root size={disk}GB"):
            try:
                run_sync(execute_lxc(c, cmd, node_id=node_id, operation_type="config"))
            except Exception as e:
                logger.warning(f"[restore] {cmd} failed (non-fatal): {e}")
    except Exception as e:
        logger.warning(f"[restore] could not re-apply limits for {c}: {e}")

    try:
        run_sync(recreate_port_forwards(c))
    except Exception as e:
        logger.warning(f"[restore] port forwards for {c}: {e}")

    try:
        _get_synced_password(vps['id'], c, node_id, force_resync=True)
    except Exception as e:
        logger.warning(f"[restore] password resync for {c}: {e}")


# ── Page (this is the route url_for('vps_snapshots') needs) ──────────────────
@app.route('/vps/<int:vps_id>/snapshots')
@login_required
def vps_snapshots(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        flash('VPS not found', 'danger')
        return redirect(url_for('vps_list'))
    if vps['user_id'] != current_user.id and not current_user.is_admin:
        flash('Access denied', 'danger')
        return redirect(url_for('vps_list'))
    if is_vps_suspended(vps):
        return redirect(url_for('vps_suspended_page', vps_id=vps_id))
    if vps.get('status') in BUSY_STATUSES:
        return redirect(url_for('vps_detail', vps_id=vps_id))

    try:
        status = run_sync(get_container_status(vps['container_name'], vps['node_id']))
    except Exception:
        status = 'unknown'

    snapshots, snapshot_error = [], None
    try:
        snapshots = _list_snapshots(vps)
    except Exception as e:
        logger.error(f"Snapshot list failed for VPS {vps_id}: {e}")
        snapshot_error = str(e)

    transfer_block = _snapshot_download_block_reason(vps)

    return render_template(
        'snapshots.html',
        panel_name=get_setting('site_name', 'HVM PANEL'),
        vps=vps,
        node=get_node(vps['node_id']),
        status=status,
        snapshots=snapshots,
        snapshot_error=snapshot_error,
        max_snapshots=None if current_user.is_admin else MAX_SNAPSHOTS_PER_VPS,
        can_transfer=transfer_block is None,
        transfer_block_reason=transfer_block,
    )


# ── Download (GET, streams the .tar.gz) ──────────────────────────────────────

# ── Snapshot download with LIVE progress (prepare -> poll -> native browser download) ──
_snap_jobs = {}


def _fmt_bytes_h(n):
    n = float(n or 0)
    for u in ('B', 'KB', 'MB', 'GB', 'TB'):
        if n < 1024 or u == 'TB':
            return f"{n:.0f} {u}" if u == 'B' else f"{n:.1f} {u}"
        n /= 1024


def _snap_prepare_thread(job_id):
    import math
    j = _snap_jobs[job_id]
    c, node_id, snap, alias, tmpdir = j['container'], j['node_id'], j['snap'], j['alias'], j['tmpdir']
    image_created = False
    t0 = time.time()
    done = threading.Event()

    def ticker():           # stage 1 has no byte counter: smooth estimate from the VPS size
        est = max(25.0, j.get('size_gb', 5) * 30.0)
        while not done.is_set():
            el = time.time() - t0
            j['pct'] = round(2 + 38 * (1 - math.exp(-el / est)), 1)
            j['eta'] = int(max(5, est - el)) if el < est else None
            j['elapsed'] = int(el)
            time.sleep(1)
    try:
        j.update(stage='publish', pct=2, message='Preparing snapshot (compressing)…')
        tk = threading.Thread(target=ticker, daemon=True); tk.start()
        try:   # zstd is several times faster than gzip; fall back if this LXD lacks it
            run_sync(execute_lxc(c, f"publish {c}/{snap} --alias {alias} --compression zstd",
                                 node_id=node_id, timeout=3600, operation_type="create"))
        except Exception as e:
            logger.info(f"[snap-dl] zstd publish failed ({e}); retrying with default compression")
            run_sync(execute_lxc(c, f"publish {c}/{snap} --alias {alias}",
                                 node_id=node_id, timeout=3600, operation_type="create"))
        image_created = True
        done.set()

        # real size of the image -> exact progress for the export stage
        total = 0
        try:
            info = run_sync(execute_lxc(c, f"image info {alias}", node_id=node_id,
                                        timeout=60, operation_type="general")) or ''
            m = re.search(r'Size:\s*([\d.]+)\s*(KiB|MiB|GiB|TiB|B)', str(info))
            if m:
                total = float(m.group(1)) * {'B': 1, 'KiB': 1024, 'MiB': 1024**2, 'GiB': 1024**3, 'TiB': 1024**4}[m.group(2)]
        except Exception:
            pass
        j.update(stage='export', pct=40, total=int(total), message='Exporting file…')

        node_ = get_node(node_id)
        remote = bool(node_ and not node_.get('is_local'))
        RDIR = '/var/tmp/hvm-transfer'
        if remote:
            node_shell(node_, f"mkdir -p {RDIR} && chmod 700 {RDIR}", 20, True)
            target = f"{RDIR}/{alias}"
        else:
            target = f"{tmpdir}/snap"

        exp = {'err': None}
        def do_export():
            try:
                run_sync(execute_lxc(c, f"image export {alias} {target}",
                                     node_id=node_id, timeout=3600, operation_type="create"))
            except Exception as e:
                exp['err'] = e
        et = threading.Thread(target=do_export, daemon=True); et.start()
        last_b, last_t, speed = 0, time.time(), 0.0
        def cur_size():
            if remote:
                o, _e, _rc = node_shell(node_, f"cat {RDIR}/{alias}* 2>/dev/null | wc -c", 15, False)
                try: return int(o.strip() or 0)
                except Exception: return 0
            return sum(os.path.getsize(os.path.join(tmpdir, f)) for f in os.listdir(tmpdir)
                       if os.path.isfile(os.path.join(tmpdir, f)))
        span = 25 if remote else 58          # remote: export 40->65, download 65->98
        while et.is_alive():
            cur = cur_size()
            now = time.time()
            if now - last_t >= 1:
                inst = (cur - last_b) / (now - last_t)
                speed = inst if speed == 0 else speed * 0.6 + inst * 0.4
                last_b, last_t = cur, now
            j['bytes'] = cur
            j['speed'] = int(speed)
            if total:
                j['pct'] = round(40 + span * min(cur / total, 1.0), 1)
                j['eta'] = int((total - cur) / speed) if speed > 1 else None
            else:
                j['pct'] = min(97, j['pct'] + 0.3)
            j['message'] = (f"Exporting… {_fmt_bytes_h(cur)}" + (f" / {_fmt_bytes_h(total)}" if total else '')
                            + (f" · {_fmt_bytes_h(speed)}/s" if speed else ''))
            time.sleep(2 if remote else 1)
        et.join()
        if exp['err']:
            raise exp['err']

        try:
            run_sync(execute_lxc(c, f"image delete {alias}", node_id=node_id, timeout=60, operation_type="general"))
            image_created = False
        except Exception as e:
            logger.warning(f"[snap-dl] temp image delete failed: {e}")

        if remote:   # pull the exported file(s) from the node into the panel
            names_out, _e, _rc = node_shell(node_, f"ls -1 {RDIR} | grep '^{alias}'", 20, False)
            rnames = [n.strip() for n in names_out.splitlines() if n.strip()]
            if not rnames:
                raise Exception('Export finished but no file was found on the node')
            sizes_out, _e, _rc = node_shell(node_, f"cd {RDIR} && stat -c '%n %s' {' '.join(rnames)}", 20, False)
            rtotal = sum(int(l.split()[-1]) for l in sizes_out.splitlines() if l.strip()) or total
            got, t1, last_s = 0, time.time(), 0
            for rn in rnames:
                dest = os.path.join(tmpdir, rn.replace(alias, 'snap', 1))
                with requests.get(f"{node_['url']}/api/file/download", params={'path': f"{RDIR}/{rn}"},
                                  headers={'X-API-Key': node_['api_key']}, stream=True,
                                  timeout=(15, 600), verify=bool(node_.get('verify_ssl', 1))) as r:
                    r.raise_for_status()
                    with open(dest, 'wb') as fh:
                        for chunk in r.iter_content(1024 * 1024):
                            fh.write(chunk)
                            got += len(chunk)
                            el = max(time.time() - t1, 0.1)
                            sp = got / el
                            j['pct'] = round(65 + 33 * min(got / rtotal, 1.0), 1) if rtotal else min(97, j['pct'] + 0.1)
                            j['eta'] = int((rtotal - got) / sp) if rtotal and sp > 1 else None
                            j['message'] = (f"Downloading from node… {_fmt_bytes_h(got)}" + (f" / {_fmt_bytes_h(rtotal)}" if rtotal else '')
                                            + f" · {_fmt_bytes_h(sp)}/s")
            node_shell(node_, f"rm -f {RDIR}/{alias}*", 30, False)

        files = sorted(f for f in os.listdir(tmpdir) if os.path.isfile(os.path.join(tmpdir, f)))
        if not files:
            raise Exception('Export finished but no file was produced')
        if len(files) > 1:      # a VM image = metadata + disk: pack both into one .tar
            j.update(message='Packing files…', pct=98)
            import tarfile
            tpath = os.path.join(tmpdir, 'snap-vm.tar')
            with tarfile.open(tpath, 'w') as tf:
                for f in files:
                    tf.add(os.path.join(tmpdir, f), arcname=f)
            for f in files:
                os.remove(os.path.join(tmpdir, f))
            files = ['snap-vm.tar']
        suffixes = Path(files[0]).suffixes
        ext = ''.join(suffixes) if suffixes else '.tar.gz'
        if files[0] == 'snap-vm.tar':
            ext = '.tar'
        j.update(stage='ready', pct=100, eta=0, path=os.path.join(tmpdir, files[0]),
                 filename=f"{c}-{snap}{ext}", size=os.path.getsize(os.path.join(tmpdir, files[0])),
                 message='Ready — download starting…')
    except Exception as e:
        done.set()
        logger.error(f"[snap-dl] failed {c}/{snap}: {e}", exc_info=True)
        j.update(stage='failed', message=str(e)[:300])
        shutil.rmtree(tmpdir, ignore_errors=True)
    finally:
        done.set()
        if image_created:
            try:
                run_sync(execute_lxc(c, f"image delete {alias}", node_id=node_id, timeout=60, operation_type="general"))
            except Exception:
                pass


@app.route('/vps/<int:vps_id>/snapshots/<snap_name>/prepare', methods=['POST'])
@login_required
def vps_snapshot_prepare(vps_id, snap_name):
    vps, err = _snapshot_vps_or_error(vps_id)
    if err:
        return err
    if not SNAPSHOT_NAME_RE.match(snap_name):
        return jsonify({'success': False, 'error': 'Invalid snapshot name'}), 400
    block = _snapshot_download_block_reason(vps)
    if block:
        return jsonify({'success': False, 'error': block}), 400
    try:
        if snap_name not in [s['name'] for s in _list_snapshots(vps)]:
            return jsonify({'success': False, 'error': 'Snapshot not found'}), 404
    except Exception as e:
        return jsonify({'success': False, 'error': f'Could not list snapshots: {e}'}), 500
    # forget old finished jobs
    for k in [k for k, v in _snap_jobs.items() if time.time() - v['created'] > 7200]:
        shutil.rmtree(_snap_jobs[k].get('tmpdir') or '', ignore_errors=True)
        _snap_jobs.pop(k, None)
    size_gb = 5
    try:
        size_gb = float(str(vps.get('storage') or vps.get('disk') or 5).replace('GB', '').strip() or 5)
    except Exception:
        pass
    job_id = secrets.token_urlsafe(18)
    _snap_jobs[job_id] = {'vps_id': vps_id, 'user_id': current_user.id, 'snap': snap_name,
                          'container': vps['container_name'], 'node_id': vps['node_id'],
                          'alias': f"hvm-dl-{vps_id}-{int(time.time())}", 'tmpdir': tempfile.mkdtemp(prefix='hvm-snap-'),
                          'stage': 'queued', 'pct': 0, 'message': 'Starting…', 'created': time.time(),
                          'size_gb': size_gb, 'eta': None}
    threading.Thread(target=_snap_prepare_thread, args=(job_id,), daemon=True).start()
    try:
        log_activity(current_user.id, 'download_snapshot', 'vps', str(vps_id), {'snapshot': snap_name})
    except Exception:
        pass
    return jsonify({'success': True, 'job': job_id})


@app.route('/vps/<int:vps_id>/snapshots/job/<job_id>/status')
@login_required
def vps_snapshot_job_status(vps_id, job_id):
    j = _snap_jobs.get(job_id)
    if not j or j['vps_id'] != vps_id or (j['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Unknown job'}), 404
    return jsonify({'success': True, 'stage': j['stage'], 'pct': j['pct'], 'message': j['message'],
                    'eta': j.get('eta'), 'speed': j.get('speed', 0), 'bytes': j.get('bytes', 0),
                    'total': j.get('total', 0), 'elapsed': int(time.time() - j['created'])})


@app.route('/vps/<int:vps_id>/snapshots/job/<job_id>/file')
@login_required
def vps_snapshot_job_file(vps_id, job_id):
    j = _snap_jobs.get(job_id)
    if not j or j['vps_id'] != vps_id or (j['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Unknown job'}), 404
    if j['stage'] != 'ready' or not j.get('path') or not os.path.isfile(j['path']):
        return jsonify({'success': False, 'error': 'File not ready'}), 409
    path, filename, tmpdir = j['path'], j['filename'], j['tmpdir']
    resp = send_file(path, as_attachment=True, download_name=filename,
                     mimetype='application/octet-stream', conditional=True)
    resp.headers['Cache-Control'] = 'no-store'
    # keep the file until the transfer finishes (also allows resume), then clean up
    resp.call_on_close(lambda: (shutil.rmtree(tmpdir, ignore_errors=True), _snap_jobs.pop(job_id, None)))
    return resp


@app.route('/vps/<int:vps_id>/snapshots/<snap_name>/download')
@login_required
def vps_snapshot_download(vps_id, snap_name):
    vps, err = _snapshot_vps_or_error(vps_id)
    if err:
        return err
    if not SNAPSHOT_NAME_RE.match(snap_name):
        return jsonify({'success': False, 'error': 'Invalid snapshot name'}), 400
    block = _snapshot_transfer_block_reason(vps)
    if block:
        return jsonify({'success': False, 'error': block}), 400

    c, node_id = vps['container_name'], vps['node_id']
    alias = f"hvm-dl-{vps_id}-{int(time.time())}"
    tmpdir = tempfile.mkdtemp(prefix='hvm-snap-')
    image_created = False

    try:
        # ── 1. Validate snapshot exists ──────────────────────────────────────
        try:
            existing = _list_snapshots(vps)
        except Exception as e:
            shutil.rmtree(tmpdir, ignore_errors=True)
            logger.error(f"Could not list snapshots for VPS {vps_id}: {e}")
            return jsonify({'success': False, 'error': f'Could not list snapshots: {e}'}), 500

        if snap_name not in [s['name'] for s in existing]:
            shutil.rmtree(tmpdir, ignore_errors=True)
            return jsonify({'success': False, 'error': 'Snapshot not found'}), 404

        # ── 2. Publish snapshot as temporary image ───────────────────────────
        try:
            run_sync(execute_lxc(
                c,
                f"publish {c}/{snap_name} --alias {alias}",
                node_id=node_id,
                timeout=1800,
                operation_type="create"
            ))
            image_created = True
        except Exception as e:
            shutil.rmtree(tmpdir, ignore_errors=True)
            logger.error(f"Snapshot publish failed for {c}/{snap_name}: {e}", exc_info=True)
            return jsonify({'success': False, 'error': f'Snapshot publish failed: {e}'}), 500

        # ── 3. Export image to tmpdir ────────────────────────────────────────
        try:
            run_sync(execute_lxc(
                c,
                f"image export {alias} {tmpdir}/snap",
                node_id=node_id,
                timeout=1800,
                operation_type="create"
            ))
        except Exception as e:
            # Delete temp image immediately before returning
            try:
                run_sync(execute_lxc(c, f"image delete {alias}",
                                     node_id=node_id, timeout=60, operation_type="general"))
            except Exception as del_e:
                logger.warning(f"Could not delete temp image {alias} after export failure: {del_e}")
            shutil.rmtree(tmpdir, ignore_errors=True)
            logger.error(f"Snapshot export failed for {c}/{snap_name}: {e}", exc_info=True)
            return jsonify({'success': False, 'error': f'Snapshot export failed: {e}'}), 500

        # ── 4. Delete temp image NOW (before streaming) ──────────────────────
        #       Do NOT defer this to finally/call_on_close — the image is
        #       no longer needed once the tarball is on disk.
        try:
            run_sync(execute_lxc(c, f"image delete {alias}",
                                 node_id=node_id, timeout=60, operation_type="general"))
            image_created = False  # already cleaned up
        except Exception as e:
            # Non-fatal — log and continue; a cron/admin can clean it later.
            logger.warning(f"Could not delete temp image {alias} (non-fatal): {e}")

        # ── 5. Locate the exported tarball ───────────────────────────────────
        files = [f for f in os.listdir(tmpdir) if os.path.isfile(os.path.join(tmpdir, f))]
        if len(files) != 1:
            shutil.rmtree(tmpdir, ignore_errors=True)
            raise Exception(f"Unexpected export result: found {len(files)} files, expected 1")

        tarball_name = files[0]
        tarball_path = os.path.join(tmpdir, tarball_name)
        suffixes = Path(tarball_name).suffixes
        ext = ''.join(suffixes) if suffixes else '.tar.gz'
        download_name = f"{c}-{snap_name}{ext}"

        log_activity(
            current_user.id, 'download_snapshot', 'vps',
            str(vps_id), {'snapshot': snap_name}
        )

        # ── 6. Stream the file, clean up tmpdir after transfer ───────────────
        def _cleanup():
            shutil.rmtree(tmpdir, ignore_errors=True)

        resp = send_file(
            tarball_path,
            as_attachment=True,
            download_name=download_name,
            mimetype='application/octet-stream',
            conditional=False,          # Don't use Range/ETag — just stream it
        )
        resp.headers['Content-Length'] = os.path.getsize(tarball_path)
        resp.headers['Cache-Control'] = 'no-store'
        resp.set_cookie(f'snapdl_{snap_name}', '1', max_age=60)
        resp.call_on_close(_cleanup)
        return resp

    except Exception as e:
        # Fallback cleanup for any unexpected error
        shutil.rmtree(tmpdir, ignore_errors=True)
        if image_created:
            try:
                run_sync(execute_lxc(c, f"image delete {alias}",
                                     node_id=node_id, timeout=60, operation_type="general"))
            except Exception as del_e:
                logger.warning(f"Could not delete temp image {alias}: {del_e}")
        logger.error(f"Snapshot download failed for {c}/{snap_name}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500


# ── Upload (restore VPS from an uploaded snapshot tarball) ───────────────────
async def restore_vps_from_image_async(vps_id, alias):
    """
    Builds a NEW container from the uploaded image under a temporary name.
    The old container is only deleted after the new one was created successfully.
    """
    vps = get_vps_by_id(vps_id)
    c, node_id = vps['container_name'], vps['node_id']
    tmp_name = f"{c}-restore"
    old_deleted = False
    try:
        ram_mb = int(str(vps['ram']).replace('GB', '').strip()) * 1024
        cpu = int(vps['cpu'])
        disk = int(str(vps['storage']).replace('GB', '').strip())

        update_vps_reinstall_progress(vps_id, 10, "Creating container from uploaded snapshot...")
        await execute_lxc(c, f"init {alias} {tmp_name} -s {DEFAULT_STORAGE_POOL}",
                          node_id=node_id, timeout=900, operation_type="create")

        update_vps_reinstall_progress(vps_id, 30, "Stopping and removing old container...")
        try:
            await execute_lxc(c, f"stop {c} --force", node_id=node_id)
        except Exception as e:
            logger.warning(f"[upload-restore] stop old failed: {e}")
        await asyncio.sleep(5)
        await execute_lxc(c, f"delete {c} --force", node_id=node_id)
        old_deleted = True

        update_vps_reinstall_progress(vps_id, 45, "Activating restored container...")
        await execute_lxc(c, f"move {tmp_name} {c}", node_id=node_id, timeout=300)

        update_vps_reinstall_progress(vps_id, 55, "Configuring resources...")
        await execute_lxc(c, f"config set {c} limits.memory {ram_mb}MB", node_id=node_id)
        await execute_lxc(c, f"config set {c} limits.cpu {cpu}", node_id=node_id)
        try:
            await execute_lxc(c, f"config device override {c} root", node_id=node_id)
        except Exception:
            pass
        try:
            await execute_lxc(c, f"config device set {c} root size={disk}GB", node_id=node_id)
        except Exception as e:
            logger.warning(f"[upload-restore] disk size not applied: {e}")

        update_vps_reinstall_progress(vps_id, 65, "Applying security settings...")
        await apply_lxc_config(c, node_id)

        update_vps_reinstall_progress(vps_id, 75, "Starting container...")
        await execute_lxc(c, f"start {c}", node_id=node_id, timeout=120, operation_type="start")
        await asyncio.sleep(12)

        if vps.get('ip_address'):
            update_vps_reinstall_progress(vps_id, 82, "Configuring IP address...")
            await configure_container_ip(c, vps['ip_address'], node_id)

        update_vps_reinstall_progress(vps_id, 88, "Applying permissions...")
        await apply_internal_permissions(c, node_id)

        update_vps_reinstall_progress(vps_id, 93, "Restoring SSH and root password...")
        pw = get_vps_password(vps_id) or generate_strong_vps_password()
        await configure_ssh_and_root_password(c, node_id, pw)
        store_vps_password(vps_id, pw)

        update_vps_reinstall_progress(vps_id, 97, "Recreating port forwards...")
        await recreate_port_forwards(c)

        update_vps_reinstall_progress(vps_id, 100, "Restore from upload complete!")
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET status = 'running', last_started = ?, updated_at = ?,
                          metadata = json_set(
                              json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', 100),
                              '$.reinstall_message', 'Restore from upload complete!')
                          WHERE id = ?''',
                        (datetime.now().isoformat(), datetime.now().isoformat(), vps_id))
            conn.commit()
        create_notification(vps['user_id'], 'success', 'Snapshot Restored',
                            f'VPS {c} was restored from an uploaded snapshot.')
    except Exception as e:
        logger.error(f"Upload-restore failed for VPS {vps_id}: {e}", exc_info=True)
        if not old_deleted:
            try:
                await execute_lxc(c, f"delete {tmp_name} --force", node_id=node_id)
            except Exception:
                pass
        with get_db() as conn:
            cur = conn.cursor()
            new_status = 'failed' if old_deleted else 'stopped'
            cur.execute('''UPDATE vps SET status = ?,
                          metadata = json_set(
                              json_set(
                                  json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', -1),
                                  '$.reinstall_message', ?),
                              '$.reinstall_error', ?)
                          WHERE id = ?''',
                        (new_status, f"Restore failed: {e}", str(e), vps_id))
            conn.commit()
        create_notification(vps['user_id'], 'danger', 'Snapshot Restore Failed',
                            f'Failed to restore VPS {c} from upload: {str(e)[:150]}')
    finally:
        try:
            await execute_lxc(c, f"image delete {alias}", node_id=node_id, timeout=60)
        except Exception:
            pass


@app.route('/vps/<int:vps_id>/snapshots/upload', methods=['POST'])
@login_required
def vps_snapshot_upload(vps_id):
    # Raise the 16 MB app-wide limit for this request only (Flask/Werkzeug >= 3.1);
    # otherwise raise app.config['MAX_CONTENT_LENGTH'] globally.
    try:
        request.max_content_length = MAX_SNAPSHOT_UPLOAD_BYTES
    except Exception:
        pass

    vps, err = _snapshot_vps_or_error(vps_id)
    if err:
        return err
    block = _snapshot_transfer_block_reason(vps)
    if block:
        return jsonify({'success': False, 'error': block}), 400

    file = request.files.get('file')
    if not file or not file.filename:
        return jsonify({'success': False, 'error': 'No file provided'}), 400
    fname = file.filename.lower()
    ext = next((e for e in SNAPSHOT_UPLOAD_EXTS if fname.endswith(e)), None)
    if not ext:
        return jsonify({'success': False,
                        'error': 'Unsupported file. Upload a snapshot tarball (.tar.gz / .tar.xz)'}), 400

    c, node_id = vps['container_name'], vps['node_id']
    alias = f"hvm-up-{vps_id}-{int(time.time())}"
    tmpdir = tempfile.mkdtemp(prefix='hvm-snap-up-')
    try:
        path = os.path.join(tmpdir, 'upload' + ext)
        file.save(path)

        # Import now so an invalid file is rejected BEFORE anything is touched
        try:
            run_sync(execute_lxc(c, f"image import {path} --alias {alias}",
                                 node_id=node_id, timeout=1800, operation_type="create"))
        except Exception as e:
            return jsonify({'success': False,
                            'error': f'Not a valid snapshot tarball: {str(e)[:300]}'}), 400
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''UPDATE vps SET status = 'reinstalling',
                      metadata = json_remove(
                          json_set(
                              json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', 0),
                              '$.reinstall_message', 'Starting restore from upload...'),
                          '$.reinstall_error')
                      WHERE id = ?''', (vps_id,))
        conn.commit()

    def run_restore():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        try:
            with app.app_context():
                loop.run_until_complete(restore_vps_from_image_async(vps_id, alias))
        except Exception as e:
            logger.error(f"Upload-restore thread crashed: {e}", exc_info=True)
        finally:
            loop.close()

    threading.Thread(target=run_restore, daemon=True).start()
    log_activity(current_user.id, 'upload_snapshot_restore', 'vps', str(vps_id), {'file': file.filename})

    return jsonify({'success': True,
                    'message': 'Upload OK, restore started',
                    'redirect': url_for('vps_reinstalling', vps_id=vps_id)})

# Socket.IO for real-time updates
try:
    from flask_socketio import SocketIO, emit, join_room, leave_room
    SOCKETIO_AVAILABLE = True
except ImportError:
    SOCKETIO_AVAILABLE = False
    print("Warning: flask-socketio not installed, real-time features disabled")

# SSH client for web SSH
try:
    import paramiko
    SSH_AVAILABLE = True
except ImportError:
    SSH_AVAILABLE = False
    print("Warning: paramiko not installed, SSH console disabled")

# Async support for Flask
try:
    from hypercorn.asyncio import serve
    from hypercorn.config import Config as HyperConfig
    HYPERCORN_AVAILABLE = True
except ImportError:
    HYPERCORN_AVAILABLE = False
    print("Warning: hypercorn not installed, using Flask development server")

# ASGI support
try:
    from asgiref.wsgi import WsgiToAsgi
    ASGIREF_AVAILABLE = True
except ImportError:
    ASGIREF_AVAILABLE = False
    print("Warning: asgiref not installed, ASGI support disabled")

# For file uploads
try:
    from PIL import Image
    PIL_AVAILABLE = True
except ImportError:
    PIL_AVAILABLE = False
    Image = None
    logging.warning("PIL not installed - image optimization disabled")

# Environment variables
PANEL_NAME = os.getenv('PANEL_NAME', 'HVM PANEL')
PANEL_VERSION = os.getenv('PANEL_VERSION', '10.0-ULTRA')
PANEL_DEVELOPER = os.getenv('PANEL_DEVELOPER', 'PapiaGamerzYT')
SECRET_KEY = os.getenv('SECRET_KEY', secrets.token_urlsafe(32))
DATABASE_PATH = os.getenv('DATABASE_PATH', 'hvm.db')
HOST = os.getenv('HOST', '0.0.0.0')
PORT = int(os.getenv('PORT', 5000))
MAIN_ADMIN_USERNAME = os.getenv('MAIN_ADMIN_USERNAME', 'admin')
MAIN_ADMIN_PASSWORD = os.getenv('MAIN_ADMIN_PASSWORD', 'admin')
MAIN_ADMIN_EMAIL = os.getenv('MAIN_ADMIN_EMAIL', 'admin@localhost')
YOUR_SERVER_IP = os.getenv('YOUR_SERVER_IP', socket.gethostbyname(socket.gethostname()))
DEFAULT_STORAGE_POOL = os.getenv('DEFAULT_STORAGE_POOL', 'default')
DEBUG_MODE = os.getenv('DEBUG_MODE', 'False').lower() == 'true'
AUTO_BACKUP_INTERVAL = int(os.getenv('AUTO_BACKUP_INTERVAL', 3600))
STATS_UPDATE_INTERVAL = int(os.getenv('STATS_UPDATE_INTERVAL', 5))

# OS Options for VPS Creation and Reinstall
OS_OPTIONS = [
    {"label": "Ubuntu 22.04 LTS",      "value": "ubuntu:22.04",           "version": "22.04", "icon": "ubuntu"},
    {"label": "Ubuntu 24.04 LTS",      "value": "ubuntu:24.04",           "version": "24.04", "icon": "ubuntu"},
    {"label": "Debian 11 (Bullseye)",  "value": "images:debian/11",       "version": "11",    "icon": "debian"},
    {"label": "Debian 12 (Bookworm)",  "value": "images:debian/12",       "version": "12",    "icon": "debian"},
    {"label": "Debian 13 (Trixie)",    "value": "images:debian/13",       "version": "13",    "icon": "debian"},
    {"label": "CentOS 9 (Stream)",     "value": "images:centos/9-Stream", "version": "9",     "icon": "centos"},
    {"label": "CentOS 10 (Stream)",    "value": "images:centos/10-Stream", "version": "10",   "icon": "centos"},
    {"label": "Rocky Linux 8",         "value": "images:rockylinux/8",    "version": "8",     "icon": "rockylinux"},
    {"label": "Rocky Linux 9",         "value": "images:rockylinux/9",    "version": "9",     "icon": "rockylinux"},
    {"label": "Rocky Linux 10",        "value": "images:rockylinux/10",   "version": "10",    "icon": "rockylinux"},
    {"label": "AlmaLinux 8",           "value": "images:almalinux/8",     "version": "8",     "icon": "almalinux"},
    {"label": "AlmaLinux 9",           "value": "images:almalinux/9",     "version": "9",     "icon": "almalinux"},
    {"label": "AlmaLinux 10",          "value": "images:almalinux/10",    "version": "10",    "icon": "almalinux"},
]

# OS Icons mapping
OS_ICONS = {
    "ubuntu": "fab fa-ubuntu",
    "debian": "fab fa-debian",
    "centos": "fab fa-centos",
    "alpine": "fas fa-mountain",
    "fedora": "fab fa-fedora",
    "rocky": "fas fa-mountain",
    "rockylinux": "fas fa-mountain",
    "almalinux": "fab fa-linux",
    "default": "fab fa-linux"
}


def static_url_exists(url_path) -> bool:
    """True if a /static/... URL points to a file that really exists."""
    try:
        if not url_path or not str(url_path).startswith('/static/'):
            return False
        return os.path.isfile(os.path.join(app.static_folder, str(url_path)[len('/static/'):]))
    except Exception:
        return False


def get_os_icon_map() -> Dict[str, str]:
    """{os_value: icon_url} for uploaded OS icons whose file still exists."""
    out = {}
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT os_name, icon_path FROM os_icons')
            for r in cur.fetchall():
                if static_url_exists(r['icon_path']):
                    out[r['os_name']] = r['icon_path']
    except Exception as e:
        logger.debug(f"os icon map failed: {e}")
    return out

# Configure logging
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(name)s - %(levelname)s - %(message)s',
    handlers=[
        logging.FileHandler('hvm.log'),
        logging.StreamHandler()
    ]
)
logger = logging.getLogger('hvm_panel')

# Initialize Flask app
app.config['SECRET_KEY'] = SECRET_KEY
app.config['SESSION_TYPE'] = 'filesystem'
app.config['PERMANENT_SESSION_LIFETIME'] = timedelta(days=1)
app.config['MAX_CONTENT_LENGTH'] = 16 * 1024 * 1024
# Absolute path so uploads land in Flask's static folder even when the panel
# is started from another working directory (fixes broken uploaded images)
app.config['UPLOAD_FOLDER'] = os.path.join(app.static_folder, 'uploads')
app.config['ALLOWED_EXTENSIONS'] = {'png', 'jpg', 'jpeg', 'gif', 'webp', 'ico', 'svg'}
app.config['MAX_IMAGE_SIZE'] = 5 * 1024 * 1024
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1, x_port=1)

# Initialize SocketIO
if SOCKETIO_AVAILABLE:
    socketio = SocketIO(app, cors_allowed_origins="*", async_mode='threading', ping_timeout=60, ping_interval=25)
else:
    socketio = None

# Login manager
login_manager = LoginManager()
login_manager.init_app(app)
login_manager.login_view = 'login'
login_manager.login_message = 'Please log in to access this page.'
login_manager.login_message_category = 'warning'

# Active console sessions tracking
active_consoles = {}
active_consoles_lock = threading.Lock()

# Database setup
@contextmanager
def get_db():
    conn = None
    try:
        conn = sqlite3.connect(DATABASE_PATH, timeout=30)
        conn.execute("PRAGMA journal_mode=WAL")
        conn.execute("PRAGMA foreign_keys=ON")
        conn.execute("PRAGMA busy_timeout=30000")
        conn.row_factory = sqlite3.Row
        yield conn
        conn.commit()
    except Exception as e:
        if conn:
            conn.rollback()
        logger.error(f"Database error: {e}")
        raise
    finally:
        if conn:
            conn.close()

def init_db():
    """Initialize database with all tables"""
    with get_db() as conn:
        cur = conn.cursor()

        # Users table
        cur.execute('''CREATE TABLE IF NOT EXISTS users (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE NOT NULL,
            email TEXT UNIQUE NOT NULL,
            password_hash TEXT NOT NULL,
            is_admin INTEGER DEFAULT 0,
            is_main_admin INTEGER DEFAULT 0,
            created_at TEXT NOT NULL,
            last_login TEXT,
            last_active TEXT,
            api_key TEXT UNIQUE,
            profile_picture TEXT,
            preferences TEXT DEFAULT '{}',
            two_factor_secret TEXT,
            two_factor_enabled INTEGER DEFAULT 0,
            theme TEXT DEFAULT 'default',
            language TEXT DEFAULT 'en'
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_users_api_key ON users(api_key)')

        # Notifications table
        cur.execute('''CREATE TABLE IF NOT EXISTS notifications (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            type TEXT NOT NULL,
            title TEXT NOT NULL,
            message TEXT NOT NULL,
            read INTEGER DEFAULT 0,
            created_at TEXT NOT NULL,
            expires_at TEXT,
            data TEXT,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_notifications_user_id ON notifications(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_notifications_read ON notifications(read)')

        # Nodes table
        cur.execute('''CREATE TABLE IF NOT EXISTS nodes (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT UNIQUE NOT NULL,
            location TEXT,
            total_vps INTEGER DEFAULT 50,
            used_vps INTEGER DEFAULT 0,
            tags TEXT DEFAULT '[]',
            api_key TEXT UNIQUE,
            api_key_last_used TEXT,
            url TEXT,
            is_local INTEGER DEFAULT 0,
            verify_ssl INTEGER DEFAULT 1,
            ip_addresses TEXT DEFAULT '[]',
            ip_aliases TEXT DEFAULT '[]',
            status TEXT DEFAULT 'unknown',
            last_seen TEXT,
            cpu_cores INTEGER DEFAULT 0,
            ram_total INTEGER DEFAULT 0,
            disk_total INTEGER DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        )''')

        # VPS table
        cur.execute('''CREATE TABLE IF NOT EXISTS vps (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            node_id INTEGER NOT NULL DEFAULT 1,
            container_name TEXT UNIQUE NOT NULL,
            hostname TEXT,
            ram TEXT NOT NULL,
            cpu TEXT NOT NULL,
            storage TEXT NOT NULL,
            config TEXT NOT NULL,
            os_version TEXT DEFAULT 'ubuntu:22.04',
            status TEXT DEFAULT 'stopped',
            suspended INTEGER DEFAULT 0,
            suspended_reason TEXT,
            whitelisted INTEGER DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL,
            last_started TEXT,
            last_stopped TEXT,
            backup_schedule TEXT,
            backup_count INTEGER DEFAULT 0,
            ip_address TEXT,
            ip_alias TEXT,
            shared_with TEXT DEFAULT '[]',
            suspension_history TEXT DEFAULT '[]',
            notes TEXT,
            metadata TEXT DEFAULT '{}',
            expires_at TEXT,
            expiration_days INTEGER DEFAULT 0,
            auto_suspend_enabled INTEGER DEFAULT 0,
            last_renewed_at TEXT,
            renewal_count INTEGER DEFAULT 0,
            root_password TEXT DEFAULT 'root',
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE,
            FOREIGN KEY(node_id) REFERENCES nodes(id) ON DELETE RESTRICT
        )''')

        # Add root_password column if it doesn't exist (for existing databases)
        try:
            cur.execute("SELECT root_password FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN root_password TEXT DEFAULT 'root'")
            logger.info("Added root_password column to vps table")

        # Proxmox VE support columns
        for _tbl, _col, _ddl in [
            ('nodes', 'node_type', "TEXT DEFAULT 'lxd'"),
            ('nodes', 'pve_host', 'TEXT'),
            ('nodes', 'pve_port', 'INTEGER DEFAULT 8006'),
            ('nodes', 'pve_token_id', 'TEXT'),
            ('nodes', 'pve_token_secret', 'TEXT'),
            ('nodes', 'pve_node', 'TEXT'),
            ('nodes', 'pve_storage', 'TEXT'),
            ('nodes', 'pve_bridge', "TEXT DEFAULT 'vmbr0'"),
            ('nodes', 'pve_agent_url', 'TEXT'),
            ('vps', 'pve_vmid', 'INTEGER'),
            ('vps', 'pve_type', 'TEXT'),
        ]:
            try:
                cur.execute(f"SELECT {_col} FROM {_tbl} LIMIT 1")
            except sqlite3.OperationalError:
                cur.execute(f"ALTER TABLE {_tbl} ADD COLUMN {_col} {_ddl}")
                logger.info(f"Added {_col} column to {_tbl} table")

        # Add network bandwidth limit columns if they don't exist
        try:
            cur.execute("SELECT network_limit_ingress FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN network_limit_ingress INTEGER DEFAULT 0")  # Mbps, 0 = unlimited
            logger.info("Added network_limit_ingress column to vps table")

        try:
            cur.execute("SELECT network_limit_egress FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN network_limit_egress INTEGER DEFAULT 0")  # Mbps, 0 = unlimited
            logger.info("Added network_limit_egress column to vps table")

        try:
            cur.execute("SELECT network_priority FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN network_priority INTEGER DEFAULT 5")  # 1-10, 5 = normal
            logger.info("Added network_priority column to vps table")

        # Check and add bandwidth quota columns
        try:
            cur.execute("SELECT bandwidth_quota_gb FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN bandwidth_quota_gb INTEGER DEFAULT 0")  # GB, 0 = unlimited
            logger.info("Added bandwidth_quota_gb column to vps table")

        try:
            cur.execute("SELECT bandwidth_used_gb FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN bandwidth_used_gb REAL DEFAULT 0.0")  # Current usage in GB
            logger.info("Added bandwidth_used_gb column to vps table")

        try:
            cur.execute("SELECT bandwidth_reset_date FROM vps LIMIT 1")
        except sqlite3.OperationalError:
            cur.execute("ALTER TABLE vps ADD COLUMN bandwidth_reset_date TEXT")  # When usage was last reset
            logger.info("Added bandwidth_reset_date column to vps table")

        # Initialize bandwidth_reset_date for existing VPS that don't have it
        try:
            cur.execute("UPDATE vps SET bandwidth_reset_date = created_at WHERE bandwidth_reset_date IS NULL")
            conn.commit()
            logger.info("Initialized bandwidth_reset_date for existing VPS")
        except Exception as e:
            logger.warning(f"Failed to initialize bandwidth_reset_date: {e}")

        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_user_id ON vps(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_node_id ON vps(node_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_status ON vps(status)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_suspended ON vps(suspended)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_expires_at ON vps(expires_at)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_auto_suspend ON vps(auto_suspend_enabled)')

        # Settings table
        cur.execute('''CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL,
            description TEXT,
            updated_at TEXT NOT NULL
        )''')

        # Initialize settings
        settings_init = [
            ('cpu_threshold', '90', 'CPU usage threshold for auto-suspension (%)'),
            ('ram_threshold', '90', 'RAM usage threshold for auto-suspension (%)'),
            ('site_name', 'HVM PANEL', 'Site name'),
            ('site_description', 'High-Performance VPS Management Panel', 'Site description'),
            ('header_icon', '/static/img/logo.png', 'Header icon path'),
            ('favicon', '/static/img/favicon.ico', 'Favicon path'),
            ('footer_text', 'Powered by HVM Panel', 'Footer text'),
            ('maintenance_mode', '0', 'Maintenance mode (1=enabled, 0=disabled)'),
            ('maintenance_message', 'Site is under maintenance. Please check back later.', 'Maintenance message'),
            ('registration_enabled', '1', 'Registration enabled (1=enabled, 0=disabled)'),
            ('default_port_quota', '5', 'Default port quota for new users'),
            ('max_vps_per_user', '10', 'Maximum VPS per user'),
            ('session_timeout', '86400', 'Session timeout in seconds'),
            ('backup_enabled', '1', 'Auto backup enabled'),
            ('backup_retention', '7', 'Number of backups to retain'),
            ('smtp_host', '', 'SMTP host'),
            ('smtp_port', '587', 'SMTP port'),
            ('smtp_user', '', 'SMTP username'),
            ('smtp_pass', '', 'SMTP password'),
            ('smtp_from', '', 'SMTP from email'),
            ('theme', 'default', 'Default theme'),
            ('language', 'en', 'Default language'),
            ('timezone', 'UTC', 'Default timezone'),
        ]

        for key, value, description in settings_init:
            cur.execute('INSERT OR IGNORE INTO settings (key, value, description, updated_at) VALUES (?, ?, ?, ?)',
                       (key, value, description, datetime.now().isoformat()))

        # Port allocations table
        cur.execute('''CREATE TABLE IF NOT EXISTS port_allocations (
            user_id INTEGER PRIMARY KEY,
            allocated_ports INTEGER DEFAULT 0,
            used_ports INTEGER DEFAULT 0,
            updated_at TEXT NOT NULL,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )''')

        # Port forwards table
        cur.execute('''CREATE TABLE IF NOT EXISTS port_forwards (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            vps_container TEXT NOT NULL,
            vps_port INTEGER NOT NULL,
            host_port INTEGER NOT NULL,
            protocol TEXT DEFAULT 'tcp,udp',
            description TEXT,
            created_at TEXT NOT NULL,
            last_used TEXT,
            hits INTEGER DEFAULT 0,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE,
            FOREIGN KEY(vps_container) REFERENCES vps(container_name) ON DELETE CASCADE
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_port_forwards_user_id ON port_forwards(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_port_forwards_vps_container ON port_forwards(vps_container)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_port_forwards_host_port ON port_forwards(host_port)')

        # Sessions table
        cur.execute('''CREATE TABLE IF NOT EXISTS sessions (
            id TEXT PRIMARY KEY,
            user_id INTEGER NOT NULL,
            expires TEXT NOT NULL,
            data TEXT,
            ip_address TEXT,
            user_agent TEXT,
            created_at TEXT NOT NULL,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )''')

        # Activity logs table
        cur.execute('''CREATE TABLE IF NOT EXISTS activity_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            action TEXT NOT NULL,
            resource_type TEXT,
            resource_id TEXT,
            details TEXT,
            ip_address TEXT,
            user_agent TEXT,
            created_at TEXT NOT NULL,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE SET NULL
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_activity_logs_user_id ON activity_logs(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_activity_logs_created_at ON activity_logs(created_at)')

        # License table
        cur.execute('''CREATE TABLE IF NOT EXISTS license (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            license_key TEXT NOT NULL,
            activated INTEGER DEFAULT 0,
            activated_at TEXT,
            activated_by TEXT,
            machine_id TEXT,
            expires_at TEXT,
            created_at TEXT NOT NULL
        )''')

        # Check if license exists, if not create initial entry
        cur.execute('SELECT COUNT(*) FROM license')
        if cur.fetchone()[0] == 0:
            cur.execute('''INSERT INTO license
                (license_key, activated, created_at)
                VALUES (?, ?, ?)''',
                ('', 0, datetime.now().isoformat()))

        # Backups table
        cur.execute('''CREATE TABLE IF NOT EXISTS backups (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            vps_id INTEGER NOT NULL,
            name TEXT NOT NULL,
            size INTEGER DEFAULT 0,
            path TEXT NOT NULL,
            created_at TEXT NOT NULL,
            expires_at TEXT,
            status TEXT DEFAULT 'completed',
            FOREIGN KEY(vps_id) REFERENCES vps(id) ON DELETE CASCADE
        )''')

        # OS Icons table
        cur.execute('''CREATE TABLE IF NOT EXISTS os_icons (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            os_name TEXT UNIQUE NOT NULL,
            icon_path TEXT NOT NULL,
            uploaded_at TEXT NOT NULL,
            uploaded_by INTEGER,
            FOREIGN KEY(uploaded_by) REFERENCES users(id) ON DELETE SET NULL
        )''')

        # API Keys table
        cur.execute('''CREATE TABLE IF NOT EXISTS api_keys (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            key TEXT UNIQUE NOT NULL,
            name TEXT NOT NULL,
            description TEXT,
            is_active INTEGER DEFAULT 1,
            created_at TEXT NOT NULL,
            last_used_at TEXT,
            expires_at TEXT,
            permissions TEXT DEFAULT '[]',
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_api_keys_user_id ON api_keys(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_api_keys_key ON api_keys(key)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_api_keys_active ON api_keys(is_active)')

        # Password Reset Tokens table
        cur.execute('''CREATE TABLE IF NOT EXISTS password_reset_tokens (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            token TEXT UNIQUE NOT NULL,
            created_at TEXT NOT NULL,
            expires_at TEXT NOT NULL,
            used INTEGER DEFAULT 0,
            used_at TEXT,
            ip_address TEXT,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )''')

        cur.execute('CREATE INDEX IF NOT EXISTS idx_password_reset_tokens_token ON password_reset_tokens(token)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_password_reset_tokens_user_id ON password_reset_tokens(user_id)')
        cur.execute('CREATE INDEX IF NOT EXISTS idx_password_reset_tokens_expires_at ON password_reset_tokens(expires_at)')

        # Create main admin if not exists
        cur.execute('SELECT COUNT(*) FROM users WHERE is_main_admin = 1')
        if cur.fetchone()[0] == 0:
            password_hash = generate_password_hash(MAIN_ADMIN_PASSWORD)
            api_key = generate_api_key(64)
            now = datetime.now().isoformat()
            cur.execute('''INSERT INTO users
                (username, email, password_hash, is_admin, is_main_admin, created_at, last_login, api_key, preferences)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (MAIN_ADMIN_USERNAME, MAIN_ADMIN_EMAIL, password_hash, 1, 1, now, now, api_key, '{}'))

            cur.execute('INSERT INTO port_allocations (user_id, allocated_ports, updated_at) VALUES (?, ?, ?)',
                       (cur.lastrowid, 100, now))

        # Add local node if not exists AND not intentionally deleted
        # This must be done AFTER settings table is created
        cur.execute('SELECT COUNT(*) FROM nodes WHERE is_local = 1')
        local_node_exists = cur.fetchone()[0] > 0

        # Check if local node was intentionally deleted (stored in settings)
        cur.execute('SELECT value FROM settings WHERE key = ?', ('local_node_deleted',))
        local_node_deleted_setting = cur.fetchone()
        local_node_deleted = local_node_deleted_setting and local_node_deleted_setting[0] == '1'

        # Only create local node if it doesn't exist AND wasn't intentionally deleted
        if not local_node_exists and not local_node_deleted:
            now = datetime.now().isoformat()
            cur.execute('''INSERT INTO nodes
                (name, location, total_vps, tags, api_key, url, is_local, ip_addresses, created_at, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                ('Local Node', 'Local', 100, '[]', None, None, 1,
                 json.dumps([YOUR_SERVER_IP]), now, now))
            logger.info("Local node created automatically during initialization")

        conn.commit()

def migrate_discord_auth():
    """Add Discord authentication fields to users table"""
    with get_db() as conn:
        cur = conn.cursor()

        # Check if discord_id column exists
        cur.execute("PRAGMA table_info(users)")
        columns = [column[1] for column in cur.fetchall()]

        if 'discord_id' not in columns:
            try:
                # SQLite doesn't support adding UNIQUE columns directly
                # Add columns without UNIQUE constraint first
                cur.execute('ALTER TABLE users ADD COLUMN discord_id TEXT')
                cur.execute('ALTER TABLE users ADD COLUMN discord_username TEXT')
                cur.execute('ALTER TABLE users ADD COLUMN discord_avatar TEXT')
                cur.execute('ALTER TABLE users ADD COLUMN discord_email TEXT')
                # Create unique index instead
                cur.execute('CREATE UNIQUE INDEX IF NOT EXISTS idx_users_discord_id ON users(discord_id) WHERE discord_id IS NOT NULL')
                conn.commit()
                logger.info("Discord authentication fields added to users table")
            except Exception as e:
                logger.error(f"Error adding Discord fields: {e}")

        # Add Discord settings if they don't exist
        discord_settings = {
            'discord_auth_enabled': '0',
            'discord_client_id': '',
            'discord_client_secret': '',
            'discord_redirect_uri': 'http://localhost:5000/auth/discord/callback',
            'discord_auto_register': '1',
            'discord_button_text': 'Continue with Discord'
        }

        for key, default_value in discord_settings.items():
            cur.execute('SELECT value FROM settings WHERE key = ?', (key,))
            if not cur.fetchone():
                cur.execute('INSERT INTO settings (key, value, updated_at) VALUES (?, ?, ?)',
                          (key, default_value, datetime.now().isoformat()))

        conn.commit()

def generate_api_key(length=64):
    return secrets.token_urlsafe(length)

def generate_strong_vps_password(length=20):
    """
    Strong AND copy-paste safe root password: letters + digits only.
    Characters like ! $ & ; | ` break shells, terminals and ssh clients, which is why a
    pasted password sometimes "did not work". 20 chars from 62 is about 119 bits.
    """
    import string
    length = max(16, int(length))
    pools = (string.ascii_uppercase, string.ascii_lowercase, string.digits)
    chars = [secrets.choice(p) for p in pools for _ in range(2)]
    allc = ''.join(pools)
    chars += [secrets.choice(allc) for _ in range(length - len(chars))]
    secrets.SystemRandom().shuffle(chars)
    return ''.join(chars)


def store_vps_password(vps_id: int, password: str):
    """Store VPS root password securely in database metadata"""
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET
                          metadata = json_set(COALESCE(metadata, '{}'), '$.root_password', ?)
                          WHERE id = ?''', (password, vps_id))
            conn.commit()
        logger.info(f"VPS {vps_id} root password stored securely")
    except Exception as e:
        logger.error(f"Failed to store password for VPS {vps_id}: {e}")

def get_vps_password(vps_id: int) -> str:
    """Retrieve VPS root password from database metadata"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return 'root'

        # 1. Check direct columns first
        for col in ('password', 'root_password', 'pass', 'vps_password'):
            val = vps.get(col)
            if val and val.strip():
                return val.strip()

        # 2. Check metadata JSON
        metadata = vps.get('metadata', {})
        if isinstance(metadata, str):
            try:
                import json
                metadata = json.loads(metadata)
            except Exception:
                metadata = {}

        if isinstance(metadata, dict):
            for key in ('root_password', 'password', 'pass', 'vps_password'):
                val = metadata.get(key)
                if val and str(val).strip():
                    return str(val).strip()

        # 3. Check separate passwords table if exists
        try:
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('''
                    SELECT password FROM vps_passwords
                    WHERE vps_id = ?
                    ORDER BY created_at DESC LIMIT 1
                ''', (vps_id,))
                row = cur.fetchone()
                if row and row['password']:
                    return row['password']
        except Exception:
            pass  # table may not exist

        return 'root'

    except Exception as e:
        logger.error(f"Failed to retrieve password for VPS {vps_id}: {e}")
        return 'root'

def get_setting(key: str, default: Any = None):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT value FROM settings WHERE key = ?', (key,))
        row = cur.fetchone()
        return row[0] if row else default

def set_setting(key: str, value: str):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('INSERT OR REPLACE INTO settings (key, value, updated_at) VALUES (?, ?, ?)',
                   (key, value, datetime.now().isoformat()))
        conn.commit()

def log_activity(user_id: Optional[int], action: str, resource_type: Optional[str] = None,
                 resource_id: Optional[str] = None, details: Optional[Dict] = None):
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''INSERT INTO activity_logs
                (user_id, action, resource_type, resource_id, details, ip_address, user_agent, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)''',
                (user_id, action, resource_type, resource_id,
                 json.dumps(details) if details else None,
                 request.remote_addr if request else None,
                 request.user_agent.string if request and hasattr(request, 'user_agent') else None,
                 datetime.now().isoformat()))
            conn.commit()
    except Exception as e:
        logger.error(f"Failed to log activity: {e}")

def create_notification(user_id: int, type: str, title: str, message: str, data: Optional[Dict] = None, expires_in: Optional[int] = None):
    try:
        expires_at = None
        if expires_in:
            expires_at = (datetime.now() + timedelta(seconds=expires_in)).isoformat()

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''INSERT INTO notifications
                (user_id, type, title, message, created_at, expires_at, data)
                VALUES (?, ?, ?, ?, ?, ?, ?)''',
                (user_id, type, title, message, datetime.now().isoformat(), expires_at, json.dumps(data) if data else None))
            conn.commit()

            if socketio:
                socketio.emit('new_notification', {
                    'id': cur.lastrowid,
                    'type': type,
                    'title': title,
                    'message': message,
                    'created_at': datetime.now().isoformat()
                }, room=f'user_{user_id}')
    except Exception as e:
        logger.error(f"Failed to create notification: {e}")

def get_user_notifications(user_id: int, unread_only: bool = False, limit: int = 50):
    with get_db() as conn:
        cur = conn.cursor()
        query = '''SELECT * FROM notifications WHERE user_id = ?'''
        params = [user_id]

        if unread_only:
            query += ' AND read = 0'

        query += ' AND (expires_at IS NULL OR expires_at > ?)'
        params.append(datetime.now().isoformat())

        query += ' ORDER BY created_at DESC LIMIT ?'
        params.append(limit)

        cur.execute(query, params)
        notifications = [dict(row) for row in cur.fetchall()]

        for notif in notifications:
            if notif['data']:
                try:
                    notif['data'] = json.loads(notif['data'])
                except:
                    notif['data'] = {}

        return notifications

def mark_notification_read(notification_id: int, user_id: int):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE notifications SET read = 1 WHERE id = ? AND user_id = ?', (notification_id, user_id))
        conn.commit()
        return cur.rowcount > 0

def mark_all_notifications_read(user_id: int):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE notifications SET read = 1 WHERE user_id = ? AND read = 0', (user_id,))
        conn.commit()
        return cur.rowcount

def get_unread_notifications_count(user_id: int):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''SELECT COUNT(*) FROM notifications
                      WHERE user_id = ? AND read = 0
                      AND (expires_at IS NULL OR expires_at > ?)''',
                   (user_id, datetime.now().isoformat()))
        return cur.fetchone()[0]

# =============================================================================
#  hvm.py — license section  (replace your old license block with this)
#
#  Requires at the top of hvm.py:
#    import license_manager
#    license_manager.get_db = get_db
#
#  pip install requests cryptography
# =============================================================================
import license_manager
license_manager.get_db = get_db

SERVER_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'license_server.txt')


# ── helpers ───────────────────────────────────────────────────────────────────
def _read_server_address():
    """Read saved license server address from license_server.txt (first non-comment line)."""
    try:
        with open(SERVER_FILE, encoding='utf-8-sig') as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith('#'):
                    return line
    except OSError:
        pass
    return ''


def _save_server_address(address):
    """Write address to license_server.txt next to hvm.py."""
    with open(SERVER_FILE, 'w', encoding='utf-8') as f:
        f.write('# HVM License Server address — auto-saved by activation page\n')
        f.write(address + '\n')


def _normalize_address(raw):
    """Accept  203.0.113.45  /  203.0.113.45:3201  /  http://...  → full URL."""
    raw = raw.strip().rstrip('/')
    if not raw:
        return None
    if raw.startswith(('http://', 'https://')):
        return raw
    if ':' in raw:
        return 'http://' + raw
    return f'http://{raw}:3200'


# ── thin wrappers ─────────────────────────────────────────────────────────────
def is_license_activated():
    return license_manager.is_license_activated()


def get_license_info():
    return license_manager.get_license_info()


def activate_license(license_key, activated_by='system'):
    return license_manager.activate_license(license_key, activated_by=activated_by)


# ── routes ────────────────────────────────────────────────────────────────────
@app.route('/activate-license', methods=['GET'])
def activate_license_page():
    """Render the activation page — inject machine ID and saved server address."""
    return render_template(
        'activate_license.html',
        panel_name     = get_setting('site_name', 'HVM Panel'),
        machine_id     = license_manager.get_machine_id(),
        server_address = _read_server_address(),
        error          = request.args.get('error'),
    )


@app.route('/activate-license', methods=['POST'])
def activate_license_submit():
    """
    JSON POST { "license_key": "HVM-XXXXX-..." }
    Returns   { "success": true/false, "message": "...", "expires_at": "..." }
    """
    data        = request.get_json(silent=True) or {}
    license_key = (data.get('license_key') or '').strip().upper()

    if not license_key:
        return jsonify(success=False, message='License key is required.'), 400

    try:
        user_label = current_user.username if current_user.is_authenticated else 'web'
    except Exception:
        user_label = 'web'

    ok, msg = activate_license(license_key, activated_by=user_label)
    if ok:
        license_manager._last_verify = 0
        # Also return expires_at for the success summary in the HTML
        info = get_license_info()
        return jsonify(success=True, message=msg,
                       expires_at=info.get('expires_at') if info else None)
    return jsonify(success=False, message=msg), 400


@app.route('/license/set-server', methods=['POST'])
def license_set_server():
    """
    JSON POST { "address": "203.0.113.45" }
    Validates that the address is reachable, saves it to license_server.txt,
    forces license_manager to re-detect the server on next call.
    Returns { "ok": true, "saved": "http://203.0.113.45:3200" }
         or { "ok": false, "error": "..." }
    """
    import requests as _req

    data = request.get_json(silent=True) or {}
    raw  = (data.get('address') or '').strip()
    if not raw:
        return jsonify(ok=False, error='Address is empty.'), 400

    url = _normalize_address(raw)
    if not url:
        return jsonify(ok=False, error='Invalid address format.'), 400

    # Health-check the server before saving
    try:
        r = _req.get(f'{url}/health', timeout=6, verify=False)
        if r.status_code != 200:
            return jsonify(ok=False,
                           error=f'Server responded with HTTP {r.status_code}. '
                                 'license_server.py chalু ache?'), 400
    except _req.exceptions.ConnectionError:
        return jsonify(ok=False,
                       error=f'{url} reach kora jacche na. '
                             'Firewall-e port 3200 TCP open ache? Server chalu ache?'), 400
    except _req.exceptions.Timeout:
        return jsonify(ok=False,
                       error=f'{url} — connection timeout. Server busy ba firewall block?'), 400
    except Exception as e:
        return jsonify(ok=False, error=str(e)), 400

    # Save and force re-detection
    _save_server_address(url)
    license_manager._server_base = None   # clear cached address

    return jsonify(ok=True, saved=url)


# ── before_request middleware ─────────────────────────────────────────────────
@app.before_request
def check_license():
    free_endpoints = {
        'static', 'activate_license_page', 'activate_license_submit',
        'license_set_server', 'health', 'favicon', 'serve_static',
    }
    if request.endpoint in free_endpoints:
        return None
    if request.path.startswith('/static/'):
        return None

    if request.path.startswith('/api/'):
        _ok, _why = license_manager.license_status()
        if not _ok:
            return jsonify({'success': False, 'error': 'Panel license not activated: %s' % _why}), 503
        return None

    # Periodic re-validation against server (every VERIFY_INTERVAL seconds)
    if not license_manager.revalidate_license():
        return redirect(url_for('activate_license_page',
                                error=license_manager.last_error or 'License revoked.'))

    # Fast local proof check
    ok, reason = license_manager.license_status()
    if not ok:
        if reason == license_manager.NOT_ACTIVATED:
            return redirect(url_for('activate_license_page'))
        return redirect(url_for('activate_license_page', error=reason))

    return None


# ── maintenance middleware ────────────────────────────────────────────────────
@app.before_request
def check_maintenance_mode():
    if request.endpoint in {'static', 'login', 'logout', 'register',
                             'health', 'favicon', 'serve_static'}:
        return None
    if request.path.startswith('/api/'):
        return None

    maintenance_mode = get_setting('maintenance_mode', '0') == '1'
    if maintenance_mode:
        if current_user.is_authenticated and current_user.is_admin:
            return None
        return render_template(
            'maintenance.html',
            message    = get_setting('maintenance_message',
                                     'Site is under maintenance. Please check back later.'),
            panel_name = get_setting('site_name', 'HVM PANEL'),
        ), 503


@app.after_request
def after_request(response):
    try:
        if not response.content_type:
            response.content_type = 'text/html; charset=utf-8'
        response.headers['X-Content-Type-Options'] = 'nosniff'
        response.headers['X-Frame-Options']        = 'SAMEORIGIN'
        response.headers['X-XSS-Protection']       = '1; mode=block'
    except Exception as e:
        logger.error(f'Error in after_request: {e}')
    return response


# ── maintenance middleware (unchanged — keep yours) ───────────────────────────

@app.before_request
def check_maintenance_mode():
    if request.endpoint in {'static', 'login', 'logout', 'register',
                             'health', 'favicon', 'serve_static'}:
        return None
    if request.path.startswith('/api/'):
        return None

    maintenance_mode = get_setting('maintenance_mode', '0') == '1'
    if maintenance_mode:
        if current_user.is_authenticated and current_user.is_admin:
            return None
        return render_template(
            'maintenance.html',
            message    = get_setting('maintenance_message',
                                     'Site is under maintenance. Please check back later.'),
            panel_name = get_setting('site_name', 'HVM PANEL'),
        ), 503


@app.after_request
def after_request(response):
    try:
        if not response.content_type:
            response.content_type = 'text/html; charset=utf-8'
        response.headers['X-Content-Type-Options'] = 'nosniff'
        response.headers['X-Frame-Options']        = 'SAMEORIGIN'
        response.headers['X-XSS-Protection']       = '1; mode=block'
    except Exception as e:
        logger.error(f'Error in after_request: {e}')
    return response

# User class for Flask-Login
class User(UserMixin):
    def __init__(self, user_data):
        self.id = user_data['id']
        self.username = user_data['username']
        self.email = user_data['email']
        self.password_hash = user_data['password_hash']
        self.is_admin = bool(user_data['is_admin'])
        self.is_main_admin = bool(user_data['is_main_admin'])
        self.created_at = user_data['created_at']
        self.last_login = user_data.get('last_login')
        self.last_active = user_data.get('last_active')
        self.api_key = user_data.get('api_key')
        self.profile_picture = user_data.get('profile_picture')
        try:
            self.preferences = json.loads(user_data.get('preferences', '{}'))
        except:
            self.preferences = {}
        self.two_factor_enabled = bool(user_data.get('two_factor_enabled', 0))
        self.theme = user_data.get('theme', 'default')
        self.language = user_data.get('language', 'en')
        # Discord fields
        self.discord_id = user_data.get('discord_id')
        self.discord_username = user_data.get('discord_username')
        self.discord_avatar = user_data.get('discord_avatar')
        self.discord_email = user_data.get('discord_email')

    @staticmethod
    def get(user_id):
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE id = ?', (user_id,))
            user_data = cur.fetchone()
            if user_data:
                return User(dict(user_data))
        return None

    @staticmethod
    def get_by_username(username):
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE username = ?', (username,))
            user_data = cur.fetchone()
            if user_data:
                return User(dict(user_data))
        return None

    @staticmethod
    def get_by_email(email):
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE email = ?', (email,))
            user_data = cur.fetchone()
            if user_data:
                return User(dict(user_data))
        return None

    @staticmethod
    def get_by_api_key(api_key):
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE api_key = ?', (api_key,))
            user_data = cur.fetchone()
            if user_data:
                cur.execute('UPDATE users SET last_active = ? WHERE id = ?',
                           (datetime.now().isoformat(), user_data['id']))
                conn.commit()
                return User(dict(user_data))
        return None

@login_manager.user_loader
def load_user(user_id):
    return User.get(int(user_id))

# Decorators for permissions
def admin_required(f):
    @wraps(f)
    def decorated_function(*args, **kwargs):
        if not current_user.is_authenticated or not current_user.is_admin:
            # Check if this is an AJAX/JSON request
            if request.is_json or request.headers.get('X-Requested-With') == 'XMLHttpRequest':
                return jsonify({'success': False, 'error': 'Admin access required'}), 403
            flash('Admin access required.', 'danger')
            return redirect(url_for('dashboard'))
        return f(*args, **kwargs)
    return decorated_function

def main_admin_required(f):
    @wraps(f)
    def decorated_function(*args, **kwargs):
        if not current_user.is_authenticated or not current_user.is_main_admin:
            # Check if this is an AJAX/JSON request
            if request.is_json or request.headers.get('X-Requested-With') == 'XMLHttpRequest':
                return jsonify({'success': False, 'error': 'Main admin access required'}), 403
            flash('Main admin access required.', 'danger')
            return redirect(url_for('dashboard'))
        return f(*args, **kwargs)
    return decorated_function

def api_key_required(f):
    @wraps(f)
    def decorated_function(*args, **kwargs):
        api_key = request.headers.get('X-API-Key') or request.args.get('api_key')
        if not api_key:
            return jsonify({'error': 'API key required'}), 401

        user = User.get_by_api_key(api_key)
        if not user:
            return jsonify({'error': 'Invalid API key'}), 401

        request.api_user = user
        return f(*args, **kwargs)
    return decorated_function

def vps_owner_or_admin_required(f):
    @wraps(f)
    def decorated_function(vps_id, *args, **kwargs):
        vps = get_vps_by_id(vps_id)
        if not vps:
            flash('VPS not found', 'danger')
            return redirect(url_for('vps_list'))

        if vps['user_id'] != current_user.id and not current_user.is_admin:
            shared_with = vps.get('shared_with', [])
            if str(current_user.id) not in [str(uid) for uid in shared_with]:
                flash('Access denied', 'danger')
                return redirect(url_for('vps_list'))

        return f(vps_id, *args, **kwargs)
    return decorated_function

app.jinja_env.globals.update(get_setting=get_setting)
app.jinja_env.globals.update(now=datetime.now)
app.jinja_env.globals.update(get_unread_notifications_count=get_unread_notifications_count)

# ============================================================================
# Socket.IO Events
# ============================================================================
if socketio:
    @socketio.on('connect')
    def handle_connect():
        if current_user.is_authenticated:
            join_room(f'user_{current_user.id}')
            emit('connected', {'status': 'connected', 'user_id': current_user.id})

            count = get_unread_notifications_count(current_user.id)
            emit('unread_count', {'count': count})

    @socketio.on('disconnect')
    def handle_disconnect():
        if current_user.is_authenticated:
            leave_room(f'user_{current_user.id}')

        # Clean up any console sessions for this socket
        with node_shells_lock:
            _ns = node_shells.pop(request.sid, None)
        if _ns:
            try: _ns.close()
            except Exception: pass
        with active_consoles_lock:
            to_remove = []
            for vps_id, info in active_consoles.items():
                if info.get('sid') == request.sid:
                    to_remove.append(vps_id)
                    try:
                        if 'proc' in info and info['proc']:
                            info['proc'].terminate()
                    except:
                        pass

            for vps_id in to_remove:
                active_consoles.pop(vps_id, None)

    @socketio.on('join_vps_room')
    def handle_join_vps_room(data):
        vps_id = data.get('vps_id')
        if current_user.is_authenticated and vps_id:
            room = f'vps_{vps_id}'
            join_room(room)
            emit('joined_vps_room', {'vps_id': vps_id, 'room': room})

    @socketio.on('leave_vps_room')
    def handle_leave_vps_room(data):
        vps_id = data.get('vps_id')
        if vps_id:
            leave_room(f'vps_{vps_id}')

    @socketio.on('request_vps_stats')
    def handle_request_vps_stats(data):
        vps_id = data.get('vps_id')
        if not current_user.is_authenticated or not vps_id:
            return

        vps = get_vps_by_id(vps_id)
        if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
            return

        try:
            stats = run_sync(get_container_stats(vps['container_name'], vps['node_id']))
            emit('vps_stats', {'vps_id': vps_id, 'stats': stats})
        except Exception as e:
            logger.error(f"Error getting VPS stats for socket: {e}")

    @socketio.on('console_input')
    def handle_console_input(data):
        vps_id = data.get('vps_id')
        input_data = data.get('input', '')

        if not current_user.is_authenticated or not vps_id:
            return

        with active_consoles_lock:
            info = active_consoles.get(vps_id)
            if not info or info.get('sid') != request.sid:
                emit('console_output', b'Console not active or not owned by you\r\n')
                return

            proc = info.get('proc')
            if not proc:
                return

            try:
                if isinstance(input_data, str):
                    input_data = input_data.encode('utf-8', errors='replace')
                proc.stdin.write(input_data)
                proc.stdin.flush()
            except (BrokenPipeError, OSError):
                emit('console_output', b'[Connection lost]\r\n')
                active_consoles.pop(vps_id, None)
            except Exception as e:
                emit('console_output', f"[Error: {e}]\r\n".encode('utf-8'))

    @socketio.on('console_resize')
    def handle_console_resize(data):
        vps_id = data.get('vps_id')
        cols = data.get('cols', 80)
        rows = data.get('rows', 24)

        with active_consoles_lock:
            info = active_consoles.get(vps_id)
            if info and info.get('sid') == request.sid and 'proc' in info:
                try:
                    import fcntl
                    import termios
                    import struct

                    fcntl.ioctl(info['proc'].stdout.fileno(), termios.TIOCSWINSZ,
                               struct.pack("HHHH", rows, cols, 0, 0))
                except:
                    pass

# ============================================================================
# LXC Command Execution
# ============================================================================
# ============================================================================
# SNAPSHOT SOCKET EVENTS
# Paste ABOVE the line:  # LXC Command Execution
# ============================================================================
if socketio:

    def _sio_reply(event, payload):
        try:
            emit(event, payload)
        except Exception as e:
            logger.error(f"[snapshot] emit {event} failed: {e}")

    def _sio_snapshot_access(data):
        """Returns (vps, None) or (None, error_text). Never raises."""
        try:
            if not current_user.is_authenticated:
                return None, 'Not logged in. Refresh the page and log in again.'
            vps_id = int((data or {}).get('vps_id'))
        except Exception:
            return None, 'Invalid request (vps_id missing)'

        vps = get_vps_by_id(vps_id)
        if not vps:
            return None, 'VPS not found'
        if vps['user_id'] != current_user.id and not current_user.is_admin:
            return None, 'Access denied'
        if is_vps_suspended(vps) and not current_user.is_admin:
            return None, 'VPS is suspended'
        if vps.get('status') in BUSY_STATUSES:
            return None, f"VPS is busy ({vps.get('status')}), try again later"
        return vps, None

    def _sio_fail(action, vps_id, msg):
        msg = (str(msg) or 'Unknown error')[:400]
        _sio_reply('snapshot:error', {'action': action, 'vps_id': vps_id, 'error': msg})
        return {'success': False, 'error': msg}

    def _sio_ok(action, vps_id, vps, extra):
        res = {'success': True, 'action': action, 'vps_id': vps_id,
               'max_snapshots': None if current_user.is_admin else MAX_SNAPSHOTS_PER_VPS}
        res.update(extra)
        try:
            res['snapshots'] = _list_snapshots(vps)
        except Exception as e:
            logger.warning(f"[snapshot:{action}] list after action failed: {e}")
        _sio_reply('snapshot:done', res)
        return res

    # ── list ──────────────────────────────────────────────────────────────
    @socketio.on('snapshot:list')
    def sio_snapshot_list(data=None):
        data = data or {}
        vps_id = data.get('vps_id')
        try:
            vps, err = _sio_snapshot_access(data)
            if err:
                return _sio_fail('list', vps_id, err)
            return _sio_ok('list', vps_id, vps, {'message': 'ok'})
        except Exception as e:
            logger.error(f"[snapshot:list] {e}", exc_info=True)
            return _sio_fail('list', vps_id, e)

    # ── create ────────────────────────────────────────────────────────────
    @socketio.on('snapshot:create')
    def sio_snapshot_create(data=None):
        data = data or {}
        vps_id = data.get('vps_id')
        logger.info(f"[snapshot:create] request vps_id={vps_id} name={data.get('name')!r}")
        try:
            vps, err = _sio_snapshot_access(data)
            if err:
                return _sio_fail('create', vps_id, err)

            c, node_id = vps['container_name'], vps['node_id']

            name = (data.get('name') or '').strip()
            if not name:
                name = 'snap-' + datetime.now().strftime('%Y%m%d-%H%M%S')
            if not SNAPSHOT_NAME_RE.match(name):
                return _sio_fail('create', vps_id,
                                 'Invalid name. Use letters, numbers, - and _ only (max 63 chars).')

            _pc = _pve_snap_ctx(vps)
            if _pc:
                if not current_user.is_admin and len(_pve_snapshots(vps, _pc)) >= MAX_SNAPSHOTS_PER_VPS:
                    return _sio_fail('create', vps_id, f'Snapshot limit reached ({MAX_SNAPSHOTS_PER_VPS}). Delete one first.')
                _api, _pn, _kind, _vmid = _pc
                _up = _api.post(f"/nodes/{_pn}/{_kind}/{_vmid}/snapshot", snapname=name,
                                description='HVM panel snapshot')
                _api.wait_task(_pn, _up, timeout=900)
                try:
                    log_activity(current_user.id, 'create_snapshot', 'vps', str(vps_id), {'snapshot': name})
                except Exception:
                    pass
                return _sio_ok('create', vps_id, vps, {'name': name, 'message': f'Snapshot "{name}" created'})
            existing = _list_snapshots(vps)
            if not current_user.is_admin and len(existing) >= MAX_SNAPSHOTS_PER_VPS:
                return _sio_fail('create', vps_id,
                                 f'Snapshot limit reached ({MAX_SNAPSHOTS_PER_VPS}). Delete one first.')
            if name in [s['name'] for s in existing]:
                return _sio_fail('create', vps_id, f'A snapshot named "{name}" already exists.')

            try:
                run_sync(execute_lxc(c, f"snapshot {c} {name} --no-expiry",
                                     node_id=node_id, timeout=600, operation_type="create"))
            except Exception as first_err:
                if 'no-expiry' in str(first_err) or 'unknown flag' in str(first_err).lower():
                    run_sync(execute_lxc(c, f"snapshot {c} {name}",
                                         node_id=node_id, timeout=600, operation_type="create"))
                else:
                    raise

            if name not in [s['name'] for s in _list_snapshots(vps)]:
                raise Exception('Snapshot command finished but the snapshot was not found')

            try:
                log_activity(current_user.id, 'create_snapshot', 'vps', str(vps_id), {'snapshot': name})
            except Exception as e:
                logger.warning(f"[snapshot:create] log_activity failed: {e}")

            logger.info(f"[snapshot:create] OK {c}/{name}")
            return _sio_ok('create', vps_id, vps, {'name': name, 'message': f'Snapshot "{name}" created'})

        except Exception as e:
            logger.error(f"[snapshot:create] failed for VPS {vps_id}: {e}", exc_info=True)
            return _sio_fail('create', vps_id, e)

    # ── delete ────────────────────────────────────────────────────────────
    @socketio.on('snapshot:delete')
    def sio_snapshot_delete(data=None):
        data = data or {}
        vps_id = data.get('vps_id')
        try:
            vps, err = _sio_snapshot_access(data)
            if err:
                return _sio_fail('delete', vps_id, err)

            c, node_id = vps['container_name'], vps['node_id']
            name = (data.get('name') or '').strip()
            if not SNAPSHOT_NAME_RE.match(name):
                return _sio_fail('delete', vps_id, 'Invalid snapshot name')

            _pc = _pve_snap_ctx(vps)
            if _pc:
                _api, _pn, _kind, _vmid = _pc
                _up = _api.delete(f"/nodes/{_pn}/{_kind}/{_vmid}/snapshot/{name}")
                _api.wait_task(_pn, _up, timeout=900)
                return _sio_ok('delete', vps_id, vps, {'name': name, 'message': f'Snapshot "{name}" deleted'})
            run_sync(execute_lxc(c, f"delete {c}/{name}", node_id=node_id,
                                 timeout=300, operation_type="general"))
            try:
                log_activity(current_user.id, 'delete_snapshot', 'vps', str(vps_id), {'snapshot': name})
            except Exception:
                pass
            return _sio_ok('delete', vps_id, vps, {'name': name, 'message': f'Snapshot "{name}" deleted'})
        except Exception as e:
            logger.error(f"[snapshot:delete] {e}", exc_info=True)
            return _sio_fail('delete', vps_id, e)

    # ── restore ───────────────────────────────────────────────────────────
    @socketio.on('snapshot:restore')
    def sio_snapshot_restore(data=None):
        data = data or {}
        vps_id = data.get('vps_id')
        try:
            vps, err = _sio_snapshot_access(data)
            if err:
                return _sio_fail('restore', vps_id, err)

            c, node_id = vps['container_name'], vps['node_id']
            name = (data.get('name') or '').strip()
            if not SNAPSHOT_NAME_RE.match(name):
                return _sio_fail('restore', vps_id, 'Invalid snapshot name')
            if name not in [s['name'] for s in _list_snapshots(vps)]:
                return _sio_fail('restore', vps_id, 'Snapshot not found')
            _pc = _pve_snap_ctx(vps)
            if _pc:
                _api, _pn, _kind, _vmid = _pc
                try:
                    _api.wait_task(_pn, _api.post(f"/nodes/{_pn}/{_kind}/{_vmid}/status/stop"), timeout=120)
                except Exception as e:
                    logger.info(f"[snapshot:restore] PVE stop: {e}")
                _api.wait_task(_pn, _api.post(f"/nodes/{_pn}/{_kind}/{_vmid}/snapshot/{name}/rollback"), timeout=1800)
                _api.wait_task(_pn, _api.post(f"/nodes/{_pn}/{_kind}/{_vmid}/status/start"), timeout=180)
                update_vps(vps_id, status='running', last_started=datetime.now().isoformat())
                return _sio_ok('restore', vps_id, vps, {'name': name, 'message': f'Restored from "{name}"'})

            try:
                run_sync(execute_lxc(c, f"stop {c} --force", node_id=node_id,
                                     timeout=120, operation_type="general"))
            except Exception as e:
                logger.warning(f"[snapshot:restore] stop failed (maybe already stopped): {e}")

            run_sync(execute_lxc(c, f"restore {c} {name}", node_id=node_id,
                                 timeout=900, operation_type="create"))

            _post_restore_fixups(vps)

            run_sync(execute_lxc(c, f"start {c}", node_id=node_id,
                                 timeout=120, operation_type="start"))
            update_vps(vps_id, status='running', last_started=datetime.now().isoformat())

            try:
                log_activity(current_user.id, 'restore_snapshot', 'vps', str(vps_id), {'snapshot': name})
            except Exception:
                pass
            return _sio_ok('restore', vps_id, vps, {'name': name, 'message': f'Restored from "{name}"'})
        except Exception as e:
            logger.error(f"[snapshot:restore] {e}", exc_info=True)
            return _sio_fail('restore', vps_id, e)

    # ── download (export snapshot → tarball, stream via SSE token) ────────
    # Download কাজ করে এভাবে:
    #   1. Client emit করে 'snapshot:download' → server একটা token generate করে
    #   2. Server background thread এ export শুরু করে, token দিয়ে status emit করে
    #   3. Export শেষ হলে 'snapshot:download_ready' emit করে download_url সহ
    #   4. Client সেই URL এ window.location = url করলে file download হয়
    # ─────────────────────────────────────────────────────────────────────

    _download_tokens = {}   # token → {'vps_id', 'snap_name', 'status', 'path', 'tmpdir', 'alias', 'node_id', 'container'}

    def _dl_export_thread(token, vps_id, c, node_id, snap_name, alias, tmpdir, sid):
        """Background thread: publish → export → notify client via socket."""
        image_created = False
        try:
            # Step 1: publish snapshot as temporary image
            _download_tokens[token]['status'] = 'publishing'
            socketio.emit('snapshot:download_progress',
                          {'token': token, 'vps_id': vps_id, 'step': 'publishing',
                           'message': 'Publishing snapshot as image…'}, to=sid)

            run_sync(execute_lxc(c, f"publish {c}/{snap_name} --alias {alias}",
                                 node_id=node_id, timeout=1800, operation_type="create"))
            image_created = True

            # Step 2: export image to tmpdir
            _download_tokens[token]['status'] = 'exporting'
            socketio.emit('snapshot:download_progress',
                          {'token': token, 'vps_id': vps_id, 'step': 'exporting',
                           'message': 'Exporting image to file… (large VPS may take a few minutes)'}, to=sid)

            run_sync(execute_lxc(c, f"image export {alias} {tmpdir}/snap",
                                 node_id=node_id, timeout=1800, operation_type="create"))

            # Step 3: delete temp image immediately (no longer needed)
            try:
                run_sync(execute_lxc(c, f"image delete {alias}",
                                     node_id=node_id, timeout=60, operation_type="general"))
                image_created = False
            except Exception as e:
                logger.warning(f"[dl-export] could not delete temp image {alias}: {e}")

            # Step 4: find the exported file
            files = [f for f in os.listdir(tmpdir) if os.path.isfile(os.path.join(tmpdir, f))]
            if len(files) != 1:
                raise Exception(f"Unexpected export result: {len(files)} files found, expected 1")

            tarball = files[0]
            suffixes = Path(tarball).suffixes
            ext = ''.join(suffixes) if suffixes else '.tar.gz'

            _download_tokens[token].update({
                'status': 'ready',
                'path': os.path.join(tmpdir, tarball),
                'filename': f"{c}-{snap_name}{ext}",
            })

            socketio.emit('snapshot:download_ready',
                          {'token': token, 'vps_id': vps_id,
                           'download_url': f"/vps/{vps_id}/snapshots/{snap_name}/download/file?token={token}",
                           'message': f'"{snap_name}" is ready — download starting…'}, to=sid)

        except Exception as e:
            logger.error(f"[dl-export] failed for {c}/{snap_name}: {e}", exc_info=True)
            _download_tokens[token]['status'] = 'failed'
            socketio.emit('snapshot:download_error',
                          {'token': token, 'vps_id': vps_id, 'error': str(e)[:400]}, to=sid)
            shutil.rmtree(tmpdir, ignore_errors=True)
        finally:
            if image_created:
                try:
                    run_sync(execute_lxc(c, f"image delete {alias}",
                                         node_id=node_id, timeout=60, operation_type="general"))
                except Exception as e:
                    logger.warning(f"[dl-export] final image delete failed for {alias}: {e}")

    @socketio.on('snapshot:download')
    def sio_snapshot_download(data=None):
        data = data or {}
        vps_id = data.get('vps_id')
        try:
            vps, err = _sio_snapshot_access(data)
            if err:
                return _sio_fail('download', vps_id, err)

            snap_name = (data.get('name') or '').strip()
            if not SNAPSHOT_NAME_RE.match(snap_name):
                return _sio_fail('download', vps_id, 'Invalid snapshot name')

            # check transfer allowed
            block = _snapshot_transfer_block_reason(vps)
            if block:
                return _sio_fail('download', vps_id, block)

            c, node_id = vps['container_name'], vps['node_id']

            # check snapshot exists
            try:
                existing = _list_snapshots(vps)
            except Exception as e:
                return _sio_fail('download', vps_id, f'Could not list snapshots: {e}')

            if snap_name not in [s['name'] for s in existing]:
                return _sio_fail('download', vps_id, 'Snapshot not found')

            # generate one-time token
            token = secrets.token_urlsafe(32)
            alias = f"hvm-dl-{vps_id}-{int(time.time())}"
            tmpdir = tempfile.mkdtemp(prefix='hvm-snap-')

            _download_tokens[token] = {
                'vps_id': vps_id,
                'snap_name': snap_name,
                'status': 'starting',
                'path': None,
                'filename': None,
                'tmpdir': tmpdir,
                'alias': alias,
                'node_id': node_id,
                'container': c,
                'created_at': time.time(),
                'user_id': current_user.id,
            }

            sid = request.sid  # socket session id — used to emit back to this client only
            t = threading.Thread(
                target=_dl_export_thread,
                args=(token, vps_id, c, node_id, snap_name, alias, tmpdir, sid),
                daemon=True
            )
            t.start()

            try:
                log_activity(current_user.id, 'download_snapshot', 'vps', str(vps_id), {'snapshot': snap_name})
            except Exception:
                pass

            _sio_reply('snapshot:download_started',
                       {'token': token, 'vps_id': vps_id, 'snap_name': snap_name,
                        'message': f'Export of "{snap_name}" started…'})
            return {'success': True, 'token': token}

        except Exception as e:
            logger.error(f"[snapshot:download] {e}", exc_info=True)
            return _sio_fail('download', vps_id, e)


# ── Token-based file serve route (used by the download socket event) ─────────
@app.route('/vps/<int:vps_id>/snapshots/<snap_name>/download/file')
@login_required
def vps_snapshot_download_file(vps_id, snap_name):
    """
    Called by the browser after it receives 'snapshot:download_ready'.
    Validates the one-time token, streams the file, then cleans up.
    """
    token = request.args.get('token', '')
    entry = _download_tokens.get(token)

    # ── Validate token ───────────────────────────────────────────────────
    if not entry:
        return jsonify({'success': False, 'error': 'Invalid or expired download token'}), 403
    if entry['user_id'] != current_user.id and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'Access denied'}), 403
    if entry['vps_id'] != vps_id:
        return jsonify({'success': False, 'error': 'Token / VPS mismatch'}), 403
    if entry['snap_name'] != snap_name:
        return jsonify({'success': False, 'error': 'Token / snapshot name mismatch'}), 403
    if entry['status'] != 'ready':
        return jsonify({'success': False,
                        'error': f"File not ready yet (status: {entry['status']})"}), 409
    if not entry.get('path') or not os.path.isfile(entry['path']):
        return jsonify({'success': False, 'error': 'Exported file missing on disk'}), 500

    # Token is one-use — remove it now so the link can't be replayed
    _download_tokens.pop(token, None)

    path     = entry['path']
    filename = entry['filename']
    tmpdir   = entry['tmpdir']

    def _cleanup():
        shutil.rmtree(tmpdir, ignore_errors=True)

    resp = send_file(
        path,
        as_attachment=True,
        download_name=filename,
        mimetype='application/octet-stream',
        conditional=False,
    )
    resp.headers['Content-Length'] = os.path.getsize(path)
    resp.headers['Cache-Control']  = 'no-store'
    resp.call_on_close(_cleanup)
    return resp


# ============================================================================
# PROXMOX VE INTEGRATION
# ----------------------------------------------------------------------------
# A node with node_type == 'proxmox' is a Proxmox VE server / cluster that the
# panel talks to through the Proxmox REST API (API token auth).
#
#   nodes.pve_host / pve_port      -> https://<host>:<port>/api2/json
#   nodes.pve_token_id             -> e.g. root@pam!hvm
#   nodes.pve_token_secret         -> token UUID secret
#   nodes.pve_node                 -> Proxmox node name inside the cluster (pve)
#   nodes.pve_storage / pve_bridge -> defaults for new guests
#
#   vps.pve_vmid / vps.pve_type    -> VMID and 'lxc' | 'qemu'
#
# execute_lxc(), get_container_status(), get_container_stats(), get_node_status()
# and get_host_stats() detect Proxmox nodes and route to the functions below,
# so start / stop / restart / delete / suspend / stats all keep working from the
# existing panel pages.
# ============================================================================
try:
    urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
except Exception:
    pass

PVE_DEFAULT_PORT = 8006


class ProxmoxError(Exception):
    pass


def is_proxmox_node(node) -> bool:
    return bool(node) and (node.get('node_type') or 'lxd') == 'proxmox'


class ProxmoxAPI:
    """Minimal synchronous Proxmox VE API client using an API token."""

    def __init__(self, host, port=PVE_DEFAULT_PORT, token_id='', token_secret='',
                 verify_ssl=False, timeout=20):
        host = (host or '').strip()
        host = re.sub(r'^https?://', '', host).rstrip('/')
        if ':' in host and host.count(':') == 1:
            host, p = host.split(':', 1)
            if p.isdigit():
                port = int(p)
        self.base = f"https://{host}:{int(port or PVE_DEFAULT_PORT)}/api2/json"
        self.token_id = token_id.strip()
        self.headers = {'Authorization': f"PVEAPIToken={token_id.strip()}={token_secret.strip()}"}
        self.verify = bool(verify_ssl)
        self.timeout = timeout

    @classmethod
    def for_node(cls, node, timeout=20):
        if not is_proxmox_node(node):
            raise ProxmoxError('Not a Proxmox node')
        return cls(node.get('pve_host'), node.get('pve_port') or PVE_DEFAULT_PORT,
                   node.get('pve_token_id') or '', node.get('pve_token_secret') or '',
                   verify_ssl=bool(node.get('verify_ssl', 0)), timeout=timeout)

    def _req(self, method, path, params=None, data=None, timeout=None):
        url = self.base + path
        try:
            r = requests.request(method, url, headers=self.headers, params=params,
                                 data=data, verify=self.verify,
                                 timeout=timeout or self.timeout)
        except requests.exceptions.SSLError:
            raise ProxmoxError('SSL error. Turn off "Verify SSL" for a self-signed Proxmox certificate.')
        except requests.exceptions.ConnectTimeout:
            raise ProxmoxError(f'Connection timed out ({url})')
        except requests.exceptions.ConnectionError as e:
            raise ProxmoxError(f'Cannot connect to Proxmox: {str(e)[:200]}')
        if r.status_code == 401:
            raise ProxmoxError('Authentication failed: check the API token ID and secret.')
        if r.status_code == 403:
            raise ProxmoxError(
                'Permission denied for the API token. Fix on the Proxmox server (as root): '
                f'pveum acl modify / --tokens \'{self.token_id}\' --roles Administrator   '
                '(or create the token without "Privilege Separation")')
        if r.status_code >= 400:
            msg = r.reason
            try:
                j = r.json()
                if j.get('errors'):
                    msg = '; '.join(f"{k}: {v}" for k, v in j['errors'].items())
                elif j.get('message'):
                    msg = j['message']
            except Exception:
                msg = (r.text or r.reason)[:300]
            raise ProxmoxError(f'Proxmox API error {r.status_code}: {msg}')
        try:
            return r.json().get('data')
        except Exception:
            return None

    def get(self, path, **params):
        return self._req('GET', path, params=params or None)

    def post(self, path, timeout=None, **data):
        return self._req('POST', path, data=data or None, timeout=timeout)

    def put(self, path, **data):
        return self._req('PUT', path, data=data or None)

    def delete(self, path, **params):
        return self._req('DELETE', path, params=params or None)

    # ── helpers ────────────────────────────────────────────────────────────
    def version(self):
        return self.get('/version')

    def nodes(self):
        return self.get('/nodes') or []

    def next_vmid(self):
        return int(self.get('/cluster/nextid'))

    def wait_task(self, node, upid, timeout=900, progress_cb=None):
        """Wait for a Proxmox task (UPID) to finish. Raises on failure."""
        if not upid or not isinstance(upid, str) or not upid.startswith('UPID'):
            return True
        start = time.time()
        while time.time() - start < timeout:
            st = self.get(f"/nodes/{node}/tasks/{requests.utils.quote(upid, safe='')}/status") or {}
            if st.get('status') == 'stopped':
                if st.get('exitstatus') == 'OK' or str(st.get('exitstatus', '')).startswith('WARNINGS'):
                    return True
                log = ''
                try:
                    lines = self.get(f"/nodes/{node}/tasks/{requests.utils.quote(upid, safe='')}/log",
                                     limit=30) or []
                    log = ' | '.join(l.get('t', '') for l in lines[-5:])
                except Exception:
                    pass
                raise ProxmoxError(f"Task failed: {st.get('exitstatus')} {log}".strip())
            if progress_cb:
                try:
                    progress_cb(int(time.time() - start))
                except Exception:
                    pass
            time.sleep(2)
        raise ProxmoxError('Timed out waiting for the Proxmox task')


def pve_client_for_node_id(node_id, timeout=20):
    node = get_node(node_id)
    if not is_proxmox_node(node):
        raise ProxmoxError('Node is not a Proxmox node')
    return node, ProxmoxAPI.for_node(node, timeout=timeout)


def pve_node_name(node, api=None):
    """Proxmox cluster member to use (saved, else the first online one)."""
    name = (node.get('pve_node') or '').strip()
    if name:
        return name
    api = api or ProxmoxAPI.for_node(node)
    members = [n for n in api.nodes() if n.get('status') == 'online'] or api.nodes()
    if not members:
        raise ProxmoxError('No Proxmox node found in the cluster')
    return members[0]['node']


def _fmt_bytes(n):
    try:
        n = float(n or 0)
    except Exception:
        return '0 B'
    for unit in ('B', 'KB', 'MB', 'GB', 'TB'):
        if n < 1024 or unit == 'TB':
            return f"{n:.1f} {unit}" if unit != 'B' else f"{int(n)} B"
        n /= 1024


def _fmt_uptime(sec):
    try:
        sec = int(sec or 0)
    except Exception:
        return 'N/A'
    if sec <= 0:
        return 'N/A'
    d, rem = divmod(sec, 86400)
    h, rem = divmod(rem, 3600)
    m, _ = divmod(rem, 60)
    if d:
        return f"{d}d {h}h {m}m"
    if h:
        return f"{h}h {m}m"
    return f"{m}m"


def _pve_vps_ref(container_name, node):
    """Return (vmid, type, pve_node_name) for a panel VPS on a Proxmox node."""
    vps = get_vps_by_container(container_name)
    if not vps or not vps.get('pve_vmid'):
        raise ProxmoxError(f'{container_name} is not linked to a Proxmox VMID')
    pnode = (vps.get('metadata') or {}).get('pve_node') if isinstance(vps.get('metadata'), dict) else None
    return int(vps['pve_vmid']), (vps.get('pve_type') or 'lxc'), (pnode or pve_node_name(node))


def pve_guest_status(node, container_name):
    api = ProxmoxAPI.for_node(node, timeout=10)
    vmid, kind, pnode = _pve_vps_ref(container_name, node)
    return api.get(f"/nodes/{pnode}/{kind}/{vmid}/status/current") or {}


def pve_status_to_panel(st):
    s = (st.get('status') or 'unknown').lower()
    if st.get('qmpstatus') == 'paused' or s == 'paused':
        return 'frozen'
    return {'running': 'running', 'stopped': 'stopped'}.get(s, s)


def pve_power(node, container_name, action, wait=True):
    """start | stop | shutdown | reboot | suspend | resume on a Proxmox guest."""
    api = ProxmoxAPI.for_node(node, timeout=30)
    vmid, kind, pnode = _pve_vps_ref(container_name, node)
    if action == 'restart':
        action = 'reboot'
    if action in ('freeze',):
        action = 'suspend'
    if action in ('unfreeze',):
        action = 'resume'
    # reboot of a stopped guest fails, just start it
    if action == 'reboot':
        cur = api.get(f"/nodes/{pnode}/{kind}/{vmid}/status/current") or {}
        if cur.get('status') != 'running':
            action = 'start'
    upid = api.post(f"/nodes/{pnode}/{kind}/{vmid}/status/{action}")
    if wait:
        api.wait_task(pnode, upid, timeout=300)
    return True


def pve_delete_guest(node, container_name):
    api = ProxmoxAPI.for_node(node, timeout=30)
    vmid, kind, pnode = _pve_vps_ref(container_name, node)
    try:
        cur = api.get(f"/nodes/{pnode}/{kind}/{vmid}/status/current") or {}
        if cur.get('status') == 'running':
            upid = api.post(f"/nodes/{pnode}/{kind}/{vmid}/status/stop")
            api.wait_task(pnode, upid, timeout=180)
    except ProxmoxError as e:
        if '404' in str(e) or 'does not exist' in str(e):
            return True
        raise
    upid = api.delete(f"/nodes/{pnode}/{kind}/{vmid}", purge=1)
    api.wait_task(pnode, upid, timeout=600)
    return True


def pve_execute_lxc_compat(node, container_name, command):
    """Translate the `lxc ...` commands the panel uses into Proxmox API calls.

    Power/info/delete commands are mapped. LXD-only commands (config device,
    exec, file push ...) have no Proxmox equivalent here; they are skipped
    with a warning so start/restart flows don't break.
    """
    parts = command.split()
    verb = parts[0] if parts else ''
    if verb in ('start', 'stop', 'restart', 'freeze', 'unfreeze', 'pause', 'resume'):
        action = {'pause': 'freeze', 'resume': 'unfreeze'}.get(verb, verb)
        if verb == 'stop' and '--force' not in parts:
            # graceful first, hard stop if the guest ignores it
            try:
                api = ProxmoxAPI.for_node(node, timeout=30)
                vmid, kind, pnode = _pve_vps_ref(container_name, node)
                upid = api.post(f"/nodes/{pnode}/{kind}/{vmid}/status/shutdown", timeout=30)
                api.wait_task(pnode, upid, timeout=90)
                return ''
            except Exception as e:
                logger.info(f"[PVE] graceful shutdown of {container_name} failed ({e}), forcing stop")
        pve_power(node, container_name, action)
        return ''
    if verb == 'delete':
        pve_delete_guest(node, container_name)
        return ''
    if verb == 'info':
        st = pve_guest_status(node, container_name)
        return (f"Name: {container_name}\nStatus: {pve_status_to_panel(st).upper()}\n"
                f"Type: {st.get('type', '')}\nVMID: {st.get('vmid', '')}\n")
    if verb == 'list':
        return ''
    logger.warning(f"[PVE] LXD command not supported on Proxmox node, skipped: lxc {command[:120]}")
    return ''


def pve_container_stats(node, container_name):
    st = pve_guest_status(node, container_name)
    status = pve_status_to_panel(st)
    maxmem = int(st.get('maxmem') or 0)
    mem = int(st.get('mem') or 0)
    maxdisk = int(st.get('maxdisk') or 0)
    disk = int(st.get('disk') or 0)
    cpu_pct = float(st.get('cpu') or 0) * 100.0
    stats = {
        'status': status,
        'cpu': round(cpu_pct, 1),
        'ram': {'used': round(mem / 1048576), 'total': round(maxmem / 1048576),
                'pct': round(mem / maxmem * 100, 1) if maxmem else 0.0},
        'disk': {'use_percent': (f"{round(disk / maxdisk * 100)}%" if maxdisk and disk else
                                 ('N/A' if st.get('type') == 'qemu' else '0%')),
                 'used': _fmt_bytes(disk), 'total': _fmt_bytes(maxdisk)},
        'uptime': _fmt_uptime(st.get('uptime')),
        'processes': 0,
        'network': {'rx': _fmt_bytes(st.get('netin')), 'tx': _fmt_bytes(st.get('netout'))},
        'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
        'pve_vmid': st.get('vmid'),
    }
    try:
        cache_vps_stats(container_name, stats)
    except Exception:
        pass
    return stats


def pve_guest_ip(node, container_name):
    api = ProxmoxAPI.for_node(node, timeout=8)
    vmid, kind, pnode = _pve_vps_ref(container_name, node)
    try:
        if kind == 'lxc':
            for iface in api.get(f"/nodes/{pnode}/lxc/{vmid}/interfaces") or []:
                if iface.get('name') == 'lo':
                    continue
                inet = iface.get('inet') or ''
                if inet:
                    return inet.split('/')[0]
        else:
            res = api.get(f"/nodes/{pnode}/qemu/{vmid}/agent/network-get-interfaces") or {}
            for iface in res.get('result', []):
                if iface.get('name') == 'lo':
                    continue
                for a in iface.get('ip-addresses', []):
                    if a.get('ip-address-type') == 'ipv4' and not a['ip-address'].startswith('127.'):
                        return a['ip-address']
    except Exception as e:
        logger.debug(f"[PVE] IP lookup failed for {container_name}: {e}")
    # fall back to configured static IP
    try:
        cfg = api.get(f"/nodes/{pnode}/{kind}/{vmid}/config") or {}
        src = cfg.get('net0', '') if kind == 'lxc' else cfg.get('ipconfig0', '')
        m = re.search(r'ip=([\d.]+)', src)
        if m:
            return m.group(1)
    except Exception:
        pass
    return 'N/A'


def pve_node_overview(node):
    """Online state + resource usage of the Proxmox node (for node pages)."""
    api = ProxmoxAPI.for_node(node, timeout=8)
    pnode = pve_node_name(node, api)
    st = api.get(f"/nodes/{pnode}/status") or {}
    mem = st.get('memory') or {}
    rootfs = st.get('rootfs') or {}
    total_m, used_m = int(mem.get('total') or 0), int(mem.get('used') or 0)
    return {
        'cpu': round(float(st.get('cpu') or 0) * 100, 1),
        'ram': {'total': round(total_m / 1048576), 'used': round(used_m / 1048576),
                'free': round((total_m - used_m) / 1048576),
                'percent': round(used_m / total_m * 100, 1) if total_m else 0.0},
        'disk': {'total': _fmt_bytes(rootfs.get('total')), 'used': _fmt_bytes(rootfs.get('used')),
                 'free': _fmt_bytes(rootfs.get('avail')),
                 'percent': f"{round(int(rootfs.get('used') or 0) / int(rootfs.get('total') or 1) * 100)}%"},
        'uptime': _fmt_uptime(st.get('uptime')),
        'cpu_cores': (st.get('cpuinfo') or {}).get('cpus', 0),
        'pve_version': st.get('pveversion', ''),
        'pve_node': pnode,
    }


def pve_list_guests(node):
    """All LXC + QEMU guests on the Proxmox node, marked if managed by the panel."""
    api = ProxmoxAPI.for_node(node)
    pnode = pve_node_name(node, api)
    managed = {}
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id, pve_vmid, container_name, user_id FROM vps WHERE node_id = ? AND pve_vmid IS NOT NULL',
                    (node['id'],))
        for r in cur.fetchall():
            managed[int(r['pve_vmid'])] = dict(r)
    out = []
    for kind in ('lxc', 'qemu'):
        for g in api.get(f"/nodes/{pnode}/{kind}") or []:
            vmid = int(g.get('vmid'))
            m = managed.get(vmid)
            out.append({
                'vmid': vmid, 'type': kind, 'name': g.get('name') or f"{kind}-{vmid}",
                'status': g.get('status'), 'template': bool(int(g.get('template') or 0)),
                'cpus': g.get('cpus') or g.get('maxcpu') or 0,
                'maxmem_mb': round(int(g.get('maxmem') or 0) / 1048576),
                'maxdisk_gb': round(int(g.get('maxdisk') or 0) / 1073741824, 1),
                'cpu_pct': round(float(g.get('cpu') or 0) * 100, 1),
                'mem_mb': round(int(g.get('mem') or 0) / 1048576),
                'uptime': _fmt_uptime(g.get('uptime')),
                'managed': bool(m), 'vps_id': m['id'] if m else None,
            })
    out.sort(key=lambda x: x['vmid'])
    return pnode, out


def pve_create_options(node):
    """Everything the create form needs: storages, bridges, CT templates, VM templates."""
    api = ProxmoxAPI.for_node(node)
    pnode = pve_node_name(node, api)
    storages = api.get(f"/nodes/{pnode}/storage", enabled=1) or []
    disk_storages, tmpl_storages, ct_templates = [], [], []
    for s in storages:
        content = s.get('content', '')
        item = {'storage': s['storage'], 'type': s.get('type'),
                'avail_gb': round(int(s.get('avail') or 0) / 1073741824, 1),
                'total_gb': round(int(s.get('total') or 0) / 1073741824, 1)}
        if 'rootdir' in content or 'images' in content:
            disk_storages.append(item)
        if 'vztmpl' in content:
            tmpl_storages.append(item)
            try:
                for c in api.get(f"/nodes/{pnode}/storage/{s['storage']}/content", content='vztmpl') or []:
                    volid = c.get('volid')
                    ct_templates.append({'volid': volid, 'name': volid.split('/')[-1],
                                         'size_mb': round(int(c.get('size') or 0) / 1048576),
                                         'downloaded': True})
            except ProxmoxError as e:
                logger.debug(f"[PVE] template list failed on {s['storage']}: {e}")
    # Appliance templates that can be downloaded on demand
    downloadable = []
    try:
        have = {t['name'] for t in ct_templates}
        for a in api.get(f"/nodes/{pnode}/aplinfo") or []:
            if a.get('section') != 'system':
                continue
            if a.get('template') in have:
                continue
            downloadable.append({'volid': f"download:{a.get('template')}", 'name': a.get('template'),
                                 'headline': a.get('headline') or a.get('os'), 'downloaded': False})
    except ProxmoxError:
        pass
    vm_templates = []
    for g in api.get(f"/nodes/{pnode}/qemu") or []:
        if int(g.get('template') or 0) == 1:
            vm_templates.append({'vmid': int(g['vmid']), 'name': g.get('name') or f"vm-{g['vmid']}",
                                 'disk_gb': round(int(g.get('maxdisk') or 0) / 1073741824, 1)})
    bridges = []
    try:
        for n in api.get(f"/nodes/{pnode}/network") or []:
            if n.get('type') in ('bridge', 'OVSBridge'):
                bridges.append({'iface': n['iface'], 'cidr': n.get('cidr') or n.get('address') or '',
                                'gateway': n.get('gateway') or ''})
    except ProxmoxError:
        pass
    if not bridges:
        bridges = [{'iface': node.get('pve_bridge') or 'vmbr0', 'cidr': '', 'gateway': ''}]
    return {
        'pve_node': pnode,
        'disk_storages': disk_storages,
        'template_storages': tmpl_storages,
        'ct_templates': sorted(ct_templates, key=lambda t: t['name']),
        'downloadable_templates': sorted(downloadable, key=lambda t: t['name']),
        'vm_templates': vm_templates,
        'bridges': bridges,
        'default_storage': node.get('pve_storage') or (disk_storages[0]['storage'] if disk_storages else 'local-lvm'),
        'default_bridge': node.get('pve_bridge') or bridges[0]['iface'],
    }


def _pve_net_ip(ip_cidr, gateway):
    """Build the ip=... part. Empty -> DHCP."""
    ip_cidr = (ip_cidr or '').strip()
    if not ip_cidr or ip_cidr.lower() == 'dhcp':
        return 'ip=dhcp'
    if '/' not in ip_cidr:
        ip_cidr += '/24'
    ipaddress.ip_interface(ip_cidr)  # validate
    s = f"ip={ip_cidr}"
    if gateway:
        ipaddress.IPv4Address(gateway.strip())
        s += f",gw={gateway.strip()}"
    return s



def pve_friendly_error(msg: str) -> str:
    """Turn raw Proxmox task errors into 'what to do' messages."""
    m = str(msg or '')
    low = m.lower()
    if 'mkfs.ext4' in low and ('no such file' in low or 'exec of' in low):
        return ("The Proxmox server has no mkfs.ext4 (package e2fsprogs is missing), so it cannot format "
                "the container disk. Run on the Proxmox server: apt update && apt install -y e2fsprogs   "
                "then create the VPS again.  [original: " + m[:160] + "]")
    if 'losetup' in low and ('loop device' in low or 'unused loop' in low):
        return ("The Proxmox server has no loop devices, so it cannot mount a container disk on a file-based "
                "storage. Run on the Proxmox server: modprobe loop && echo loop > /etc/modules-load.d/loop.conf && "
                "for i in $(seq 0 7); do [ -e /dev/loop$i ] || mknod /dev/loop$i b 7 $i; done; "
                "[ -e /dev/loop-control ] || mknod /dev/loop-control c 10 237   then create the VPS again. "
                "If Proxmox itself runs inside a container/VPS that blocks loop devices, use a LVM-thin / ZFS "
                "storage (e.g. local-lvm) for the disk instead of 'local'.  [original: " + m[:140] + "]")
    if 'permission check failed' in low or 'permission denied' in low:
        return ("Permission denied on Proxmox. Run on the Proxmox server: "
                "pveum acl modify / --tokens '<your-token-id>' --roles Administrator   "
                "(the token id is shown in Nodes > Edit).  [original: " + m[:160] + "]")
    if 'storage' in low and 'does not support' in low:
        return m + "   (choose a storage that supports this content type, e.g. 'local')"
    return m


PVE_CLOUD_IMAGES = {
    'ubuntu-22.04': ('Ubuntu 22.04', 'https://cloud-images.ubuntu.com/jammy/current/jammy-server-cloudimg-amd64.img'),
    'ubuntu-24.04': ('Ubuntu 24.04', 'https://cloud-images.ubuntu.com/noble/current/noble-server-cloudimg-amd64.img'),
    'debian-12':    ('Debian 12',    'https://cloud.debian.org/images/cloud/bookworm/latest/debian-12-genericcloud-amd64.qcow2'),
    'rocky-9':      ('Rocky Linux 9', 'https://dl.rockylinux.org/pub/rocky/9/images/x86_64/Rocky-9-GenericCloud.latest.x86_64.qcow2'),
    'alma-9':       ('AlmaLinux 9',  'https://repo.almalinux.org/almalinux/9/cloud/x86_64/images/AlmaLinux-9-GenericCloud-latest.x86_64.qcow2'),
}


def pve_ensure_cloud_template(api, pnode, key, storage, bridge, prog):
    """Return the VMID of a cloud-init VM template for `key`, creating it (download + import)
    when this Proxmox node does not have one yet."""
    label, url = PVE_CLOUD_IMAGES.get(key, PVE_CLOUD_IMAGES['ubuntu-22.04'])
    tname = f"hvm-tpl-{key}"
    for g in api.get(f"/nodes/{pnode}/qemu") or []:
        if int(g.get('template') or 0) == 1 and g.get('name') == tname:
            return int(g['vmid'])
    prog(8, f'No template yet - downloading {label} cloud image inside Proxmox...')
    # a storage that can hold "import" images (Proxmox 8.1+); enable it on a directory storage if needed
    imp = None
    for st_ in api.get(f"/nodes/{pnode}/storage") or []:
        if 'import' in (st_.get('content') or ''):
            imp = st_['storage']; break
    if not imp:
        for st_ in api.get(f"/nodes/{pnode}/storage") or []:
            if st_.get('type') in ('dir', 'nfs', 'cifs') and 'iso' in (st_.get('content') or ''):
                try:
                    api.put(f"/storage/{st_['storage']}", content=(st_.get('content') or '') + ',import')
                    imp = st_['storage']; break
                except ProxmoxError as e:
                    logger.warning(f"[PVE] could not enable import on {st_['storage']}: {e}")
    if not imp:
        raise ProxmoxError("This Proxmox needs version 8.1+ with a directory storage (e.g. 'local') to "
                           "auto-create VM templates. Upgrade Proxmox or create a cloud-init template manually.")
    fname = f"{tname}.qcow2"
    upid = api.post(f"/nodes/{pnode}/storage/{imp}/download-url", timeout=60, content='import',
                    filename=fname, url=url, **{'verify-certificates': 1})
    api.wait_task(pnode, upid, timeout=3600,
                  progress_cb=lambda s_: prog(None, f'Downloading {label} image... {s_}s'))
    vmid = int(api.next_vmid())
    prog(14, f'Building the {label} template (VMID {vmid})...')
    upid = api.post(f"/nodes/{pnode}/qemu", timeout=120, vmid=vmid, name=tname, memory=2048, cores=2,
                    cpu='host', ostype='l26', scsihw='virtio-scsi-single', agent='enabled=1',
                    net0=f"virtio,bridge={bridge}", ide2=f"{storage}:cloudinit", boot='order=scsi0',
                    serial0='socket', vga='serial0',
                    scsi0=f"{storage}:0,import-from={imp}:import/{fname}")
    api.wait_task(pnode, upid, timeout=1800, progress_cb=lambda s_: prog(None, f'Importing disk... {s_}s'))
    api.post(f"/nodes/{pnode}/qemu/{vmid}/template")
    time.sleep(3)
    return vmid


def pve_bridge_gateway(api, pnode, bridge, ip_cidr=''):
    """Gateway of the Proxmox bridge (used when the admin leaves the gateway empty)."""
    try:
        nets = api.get(f"/nodes/{pnode}/network") or []
        for n in nets:
            if n.get('iface') == bridge and n.get('gateway'):
                return n['gateway']
        for n in nets:
            if n.get('gateway'):
                return n['gateway']
    except Exception:
        pass
    try:
        net = ipaddress.ip_interface(ip_cidr if '/' in ip_cidr else ip_cidr + '/24').network
        return str(list(net.hosts())[0])
    except Exception:
        return ''


def pve_install_guest(vps_id, node_id, opts):
    """Background job: create an LXC or QEMU guest on Proxmox and record it.

    opts: kind ('lxc'|'qemu'), hostname, cores, memory_mb, disk_gb, storage,
          bridge, ostemplate (lxc) / template_vmid (qemu), ip_cidr, gateway,
          password, vlan, swap_mb, start
    """
    def prog(p, msg, status='installing'):
        update_vps_installation_progress(vps_id, p, msg, status=status)

    node = get_node(node_id)
    vmid = None
    try:
        api = ProxmoxAPI.for_node(node, timeout=60)
        pnode = opts.get('pve_node') or pve_node_name(node, api)
        kind = opts['kind']
        prog(5, 'Connecting to Proxmox...')
        vmid = int(opts.get('vmid') or api.next_vmid())
        update_vps(vps_id, pve_vmid=vmid, pve_type=kind)
        with get_db() as conn:
            conn.execute("UPDATE vps SET metadata = json_set(COALESCE(metadata,'{}'), '$.pve_node', ?) WHERE id = ?",
                         (pnode, vps_id))
            conn.commit()

        bridge = opts.get('bridge') or node.get('pve_bridge') or 'vmbr0'
        _ipc = (opts.get('ip_cidr') or '').strip()
        _gw = (opts.get('gateway') or '').strip()
        if _ipc and _ipc.lower() != 'dhcp' and not _gw:
            _gw = pve_bridge_gateway(api, pnode, bridge, _ipc)      # no gateway typed: use Proxmox's own
            if _gw:
                prog(6, f'Gateway not given - using Proxmox gateway {_gw}')
        net_ip = _pve_net_ip(opts.get('ip_cidr'), _gw)
        vlan = str(opts.get('vlan') or '').strip()
        storage = opts.get('storage') or node.get('pve_storage') or 'local-lvm'

        if kind == 'lxc':
            ostemplate = (opts['ostemplate'] or '').strip()
            tstore = opts.get('template_storage') or 'local'
            if ostemplate.startswith('download:'):
                tname = ostemplate.split(':', 1)[1]
            elif ':vztmpl/' in ostemplate:
                tstore, tname = ostemplate.split(':vztmpl/', 1)
            else:
                tname = ostemplate
            # Is it already on a storage of THIS node? If not, download it (cluster-safe).
            have = None
            try:
                for st_ in api.get(f"/nodes/{pnode}/storage") or []:
                    if 'vztmpl' not in (st_.get('content') or ''):
                        continue
                    for c_ in api.get(f"/nodes/{pnode}/storage/{st_['storage']}/content", content='vztmpl') or []:
                        if (c_.get('volid') or '').split('/')[-1] == tname:
                            have = c_['volid']
                            break
                    if have:
                        break
            except ProxmoxError as e:
                logger.warning(f"[PVE] template lookup failed: {e}")
            if have:
                ostemplate = have
            else:
                prog(10, f'Downloading image {tname} inside Proxmox ({pnode})...')
                upid = api.post(f"/nodes/{pnode}/aplinfo", storage=tstore, template=tname)
                api.wait_task(pnode, upid, timeout=1800,
                              progress_cb=lambda s: prog(None, f'Downloading image {tname}... {s}s'))
                ostemplate = f"{tstore}:vztmpl/{tname}"
            prog(25, f'Creating LXC container (VMID {vmid})...')
            net0 = f"name=eth0,bridge={bridge},{net_ip},firewall=1"
            if vlan:
                net0 += f",tag={vlan}"
            params = dict(vmid=vmid, ostemplate=ostemplate, hostname=opts['hostname'],
                          cores=int(opts['cores']), memory=int(opts['memory_mb']),
                          swap=int(opts.get('swap_mb', 512)),
                          rootfs=f"{storage}:{int(opts['disk_gb'])}",
                          net0=net0, password=opts['password'], unprivileged=1,
                          features='nesting=1', onboot=1, nameserver='1.1.1.1 8.8.8.8')
            upid = api.post(f"/nodes/{pnode}/lxc", timeout=120, **params)
            api.wait_task(pnode, upid, timeout=1200,
                          progress_cb=lambda s: prog(None, f'Creating container... {s}s'))
        else:
            if opts.get('auto_image') or not opts.get('template_vmid'):
                tmpl = pve_ensure_cloud_template(api, pnode, opts.get('auto_image') or 'ubuntu-22.04',
                                                 storage, bridge, prog)
            else:
                tmpl = int(opts['template_vmid'])
            prog(15, f'Cloning VM template {tmpl} -> VMID {vmid}...')
            clone = dict(newid=vmid, name=opts['hostname'], full=1)
            if storage:
                clone['storage'] = storage
            upid = api.post(f"/nodes/{pnode}/qemu/{tmpl}/clone", timeout=120, **clone)
            api.wait_task(pnode, upid, timeout=3600,
                          progress_cb=lambda s: prog(None, f'Cloning disk... {s}s'))
            prog(55, 'Configuring CPU, RAM and cloud-init...')
            net0_cfg = {}
            cfg = api.get(f"/nodes/{pnode}/qemu/{vmid}/config") or {}
            if cfg.get('net0'):
                model = cfg['net0'].split(',')[0].split('=')[0]
                net0_cfg['net0'] = f"{model},bridge={bridge}" + (f",tag={vlan}" if vlan else '')
            else:
                net0_cfg['net0'] = f"virtio,bridge={bridge}" + (f",tag={vlan}" if vlan else '')
            has_ci = any('cloudinit' in str(v) for v in cfg.values())
            if not has_ci:
                try:
                    api.put(f"/nodes/{pnode}/qemu/{vmid}/config", ide2=f"{storage}:cloudinit")
                except ProxmoxError as e:
                    logger.warning(f"[PVE] could not add cloud-init drive: {e}")
            api.put(f"/nodes/{pnode}/qemu/{vmid}/config", cores=int(opts['cores']),
                    memory=int(opts['memory_mb']), ciuser='root', cipassword=opts['password'],
                    ipconfig0=net_ip, nameserver='1.1.1.1 8.8.8.8', onboot=1, agent='enabled=1',
                    **net0_cfg)
            # grow the boot disk to the requested size
            disk_key = next((k for k in ('scsi0', 'virtio0', 'sata0', 'ide0')
                             if k in cfg and 'cloudinit' not in cfg[k] and 'media=cdrom' not in cfg[k]), None)
            if disk_key:
                m = re.search(r'size=(\d+)([GMT])', cfg[disk_key])
                cur_gb = 0
                if m:
                    cur_gb = int(m.group(1)) * {'G': 1, 'T': 1024, 'M': 1 / 1024}[m.group(2)]
                if int(opts['disk_gb']) > cur_gb:
                    prog(70, f'Resizing disk to {opts["disk_gb"]}GB...')
                    upid = api.put(f"/nodes/{pnode}/qemu/{vmid}/resize", disk=disk_key,
                                   size=f"{int(opts['disk_gb'])}G")
                    api.wait_task(pnode, upid, timeout=600)

        if opts.get('start', True):
            prog(85, 'Starting VPS...')
            upid = api.post(f"/nodes/{pnode}/{kind}/{vmid}/status/start")
            api.wait_task(pnode, upid, timeout=300)
            status = 'running'
        else:
            status = 'stopped'

        try:
            store_vps_password(vps_id, opts['password'])
        except Exception as e:
            logger.warning(f"[PVE] could not store password for VPS {vps_id}: {e}")
        update_vps(vps_id, status=status, last_started=datetime.now().isoformat())
        prog(100, 'VPS is ready!', status='completed')
        vps = get_vps_by_id(vps_id)
        if vps:
            create_notification(vps['user_id'], 'success', 'VPS Ready',
                                f"Your VPS {vps['container_name']} is ready on Proxmox (VMID {vmid}).")
        logger.info(f"[PVE] VPS {vps_id} created as {kind}/{vmid} on {pnode}")
    except Exception as e:
        logger.error(f"[PVE] install of VPS {vps_id} failed: {e}", exc_info=True)
        update_vps(vps_id, status='failed')
        _fe = pve_friendly_error(e)
        prog(-1, f'Installation failed: {_fe}', status='failed')
        vps = get_vps_by_id(vps_id)
        if vps:
            create_notification(vps['user_id'], 'danger', 'VPS Installation Failed', _fe[:300])


_LOCAL_LXC_BIN_CACHE = None
_REMOTE_LXC_BIN_CACHE = {}  # node_id -> absolute LXD/Incus executable


def _detect_local_lxc_binary() -> str:
    """Detect LXD/Incus CLI without accidentally selecting classic LXC."""
    incus_bin = shutil.which("incus")
    if incus_bin:
        return incus_bin

    snap_bin = shutil.which("snap") or (
        "/usr/bin/snap" if os.path.exists("/usr/bin/snap") else None
    )
    if snap_bin:
        try:
            result = subprocess.run(
                [snap_bin, "list", "lxd"],
                capture_output=True,
                text=True,
                timeout=10
            )
            if result.returncode == 0 and os.path.exists("/snap/bin/lxc"):
                return "/snap/bin/lxc"
        except (subprocess.TimeoutExpired, OSError):
            pass

    candidate = shutil.which("lxc")
    if candidate:
        try:
            result = subprocess.run(
                [candidate, "info"],
                capture_output=True,
                text=True,
                timeout=8
            )
            if result.returncode == 0:
                return candidate
        except (subprocess.TimeoutExpired, OSError):
            pass

    raise RuntimeError(
        "No working LXD/Incus CLI found. Classic LXC is not compatible."
    )


def _local_lxc_binary() -> str:
    global _LOCAL_LXC_BIN_CACHE
    if _LOCAL_LXC_BIN_CACHE is None:
        _LOCAL_LXC_BIN_CACHE = _detect_local_lxc_binary()
    return _LOCAL_LXC_BIN_CACHE


async def _remote_lxc_binary(node: dict) -> str:
    """Read the authenticated node agent's detected runtime executable."""
    node_id = node.get("id")
    if node_id in _REMOTE_LXC_BIN_CACHE:
        return _REMOTE_LXC_BIN_CACHE[node_id]

    try:
        url = f"{node['url']}/api/info"
        headers = {"X-API-Key": node["api_key"]}
        response = requests.get(
            url,
            headers=headers,
            timeout=15,
            verify=bool(node.get("verify_ssl", 1))
        )
        response.raise_for_status()
        info = response.json()

        runtime = str(info.get("runtime") or "").lower()
        runtime_binary = info.get("runtime_binary")

        if runtime not in ("lxd", "incus"):
            raise RuntimeError(
                f"Unsupported runtime '{runtime or 'unknown'}'. "
                "Install and start LXD or Incus and update the node agent."
            )

        if (
            not isinstance(runtime_binary, str)
            or not os.path.isabs(runtime_binary)
            or not re.fullmatch(r"[A-Za-z0-9_./+-]+", runtime_binary)
        ):
            raise RuntimeError(
                "Node agent did not report a valid absolute LXD/Incus binary path."
            )

        _REMOTE_LXC_BIN_CACHE[node_id] = runtime_binary
        logger.info(
            f"[LXC] Node {node.get('name', node_id)} "
            f"runtime={runtime}, binary={runtime_binary}"
        )
        return runtime_binary

    except Exception as e:
        logger.error(f"[LXC] Runtime detection failed for node {node_id}: {e}")
        raise RuntimeError(
            f"Cannot safely detect LXD/Incus runtime on node {node_id}: {e}"
        ) from e


async def execute_lxc(container_name: str, command: str, timeout=120, node_id: Optional[int] = None, operation_type: str = "general"):
    if node_id is None and container_name:
        node_id = find_node_id_for_container(container_name)

    # Check circuit breaker for remote nodes
    if node_id and is_node_circuit_open(node_id):
        logger.info(f"Circuit breaker open for node {node_id}, skipping LXC command: {command}")
        raise Exception(f"Circuit breaker open for node {node_id}")

    node = get_node(node_id)

    if not node:
        raise Exception(f"Node {node_id} not found")

    if is_proxmox_node(node):
        return await asyncio.to_thread(pve_execute_lxc_compat, node, container_name, command)

    lxc_bin = _local_lxc_binary() if node['is_local'] else await _remote_lxc_binary(node)
    full_command = f"{lxc_bin} {command}"

    # Adjust timeout based on operation type for remote nodes
    if not node['is_local']:
        if operation_type == "create":
            # Container creation operations need more time
            timeout = min(timeout, 180)  # 3 minutes max for creation
        elif operation_type == "start":
            # Container start operations
            timeout = min(timeout, 120)  # 2 minutes max for start
        elif operation_type == "config":
            # Configuration operations
            timeout = min(timeout, 60)   # 1 minute max for config
        elif operation_type == "transfer":
            # export / import / copy of a whole VPS (migration)
            timeout = min(timeout, MIGRATION_TIMEOUT)
        elif operation_type == "stats":
            # Stats and monitoring operations - increased timeout for remote nodes
            timeout = min(timeout, 30)   # 30 seconds max for stats (increased from 15)
        else:
            # General operations
            timeout = min(timeout, 30)   # 30 seconds max for general ops

    if node['is_local']:
        try:
            logger.debug(f"Executing local command: {full_command}")
            cmd = shlex.split(full_command)
            proc = await asyncio.create_subprocess_exec(
                *cmd,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE
            )
            try:
                stdout, stderr = await asyncio.wait_for(proc.communicate(), timeout=timeout)
            except asyncio.TimeoutError:
                proc.kill()
                await proc.wait()
                raise asyncio.TimeoutError(f"Command timed out after {timeout} seconds")

            stdout_str = stdout.decode().strip() if stdout else ""
            stderr_str = stderr.decode().strip() if stderr else ""

            if proc.returncode != 0:
                error = stderr_str if stderr_str else f"Command failed with return code {proc.returncode}"
                raise Exception(f"Local LXC command failed: {error}\nCommand: {full_command}")

            return stdout_str if stdout_str else True
        except asyncio.TimeoutError as te:
            logger.error(f"LXC command timed out: {full_command} - {str(te)}")
            raise
        except Exception as e:
            logger.error(f"LXC Error: {full_command} - {str(e)}")
            raise
    else:
        try:
            import requests
            url = f"{node['url']}/api/execute"
            data = {"command": full_command, "timeout": timeout}
            headers = {"X-API-Key": node["api_key"]}
            verify_ssl = bool(node.get('verify_ssl', 1))

            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('UPDATE nodes SET api_key_last_used = ? WHERE id = ?',
                           (datetime.now().isoformat(), node_id))
                conn.commit()

            logger.debug(f"Executing remote command on {node['name']} (timeout={timeout}s): {full_command}")

            # Use the calculated timeout for the HTTP request
            response = requests.post(url, json=data, headers=headers, timeout=timeout + 10, verify=verify_ssl)  # Add 10s buffer for HTTP
            response.raise_for_status()

            res = response.json()
            if not res.get("success", False):
                stderr = res.get("stderr", "Command failed")
                error_msg = f"Remote LXC command failed on {node['name']}: {stderr}\nCommand: {full_command}"
                logger.warning(error_msg)  # Changed from error to warning
                record_node_failure(node_id)
                raise Exception(error_msg)

            # Record success for circuit breaker
            record_node_success(node_id)
            return res.get("stdout", True)

        except requests.exceptions.RequestException as e:
            # Handle different types of HTTP errors differently
            if hasattr(e, 'response') and hasattr(e.response, 'status_code'):
                status_code = e.response.status_code
                if status_code >= 500:
                    # Server errors - likely temporary, record failure for circuit breaker
                    logger.error(f"Remote LXC error on node {node['name']} ({url}): {str(e)}")
                    record_node_failure(node_id, is_http_500=True)  # Mark as HTTP 500 error

                    # Mark node as having issues but don't set offline for 5xx errors
                    with get_db() as conn:
                        cur = conn.cursor()
                        cur.execute('UPDATE nodes SET last_seen = ? WHERE id = ?',
                                   (datetime.now().isoformat(), node_id))
                        conn.commit()

                    raise Exception(f"Remote execution failed on {node['name']}: HTTP {status_code} - {str(e)}")
                elif status_code >= 400:
                    # Client errors - likely configuration issue, don't trigger circuit breaker as aggressively
                    logger.warning(f"Remote LXC client error on node {node['name']} ({url}): {str(e)}")
                    raise Exception(f"Remote execution failed on {node['name']}: HTTP {status_code} - {str(e)}")
                else:
                    # Other HTTP errors
                    logger.warning(f"Remote LXC error on node {node['name']} ({url}): {str(e)}")
                    record_node_failure(node_id)
                    raise Exception(f"Remote execution failed on {node['name']}: HTTP {status_code} - {str(e)}")
            else:
                # Network errors (timeout, connection refused, etc.)
                logger.warning(f"Remote LXC network error on node {node['name']} ({url}): {str(e)}")
                record_node_failure(node_id)

                with get_db() as conn:
                    cur = conn.cursor()
                    cur.execute('UPDATE nodes SET status = ?, last_seen = ? WHERE id = ?',
                               ('offline', datetime.now().isoformat(), node_id))
                    conn.commit()

                raise Exception(f"Remote execution failed on {node['name']}: {str(e)}")
        except Exception as e:
            logger.warning(f"Unexpected error executing LXC command on node {node['name']}: {str(e)}")
            record_node_failure(node_id)
            raise

def run_sync(coro):
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        loop = None

    if loop and loop.is_running():
        import concurrent.futures
        with concurrent.futures.ThreadPoolExecutor() as executor:
            future = executor.submit(asyncio.run, coro)
            return future.result()
    else:
        return asyncio.run(coro)

async def container_action_remote(node: Dict, container_name: str, action: str, timeout: int = 60) -> bool:
    """
    Perform container action on remote node using dedicated API endpoints
    Actions: start, stop, restart
    """
    try:
        import requests
        url = f"{node['url']}/api/container/{action}"
        data = {"container": container_name, "timeout": timeout}
        headers = {"X-API-Key": node["api_key"]}
        verify_ssl = bool(node.get('verify_ssl', 1))

        response = requests.post(url, json=data, headers=headers, timeout=timeout + 5, verify=verify_ssl)
        response.raise_for_status()

        result = response.json()
        if result.get("success", False):
            logger.info(f"Container {action} successful on remote node {node['name']}: {container_name}")
            return True
        else:
            error = result.get("error", "Unknown error")
            logger.error(f"Container {action} failed on remote node {node['name']}: {error}")
            return False

    except Exception as e:
        logger.error(f"Failed to {action} container {container_name} on remote node {node['name']}: {e}")
        return False

# Docker/Wings inside the container needs this (apparmor unconfined, devices, rw cgroup/proc/sys).
_LXC_RAW_CONFIG = (
    "lxc.apparmor.profile = unconfined\n"
    "lxc.apparmor.allow_nesting = 1\n"
    "lxc.apparmor.allow_incomplete = 1\n"
    "\n"
    "lxc.cap.drop =\n"
    "lxc.cgroup.devices.allow = a\n"
    "lxc.cgroup2.devices.allow = a\n"
    "\n"
    "lxc.mount.auto = proc:rw sys:rw cgroup:rw shmounts:rw\n"
    "\n"
    "lxc.mount.entry = /dev/fuse dev/fuse none bind,create=file 0 0\n"
)


async def apply_lxc_config(container_name: str, node_id: int):
    try:
        await execute_lxc(container_name, f"config set {container_name} security.nesting true", node_id=node_id, operation_type="config")
        await execute_lxc(container_name, f"config set {container_name} security.privileged true", node_id=node_id, operation_type="config")
        await execute_lxc(container_name, f"config set {container_name} security.syscalls.intercept.mknod true", node_id=node_id, operation_type="config")
        await execute_lxc(container_name, f"config set {container_name} security.syscalls.intercept.setxattr true", node_id=node_id, operation_type="config")
        await execute_lxc(container_name, f"config set {container_name} linux.kernel_modules overlay,loop,nf_nat,ip_tables,ip6_tables,netlink_diag,br_netfilter", node_id=node_id, operation_type="config")

        try:
            await execute_lxc(container_name, f"config device add {container_name} fuse unix-char path=/dev/fuse", node_id=node_id, operation_type="config")
        except Exception as e:
            logger.warning(f"Could not add fuse device for {container_name}: {e}")

        raw_lxc_config = _LXC_RAW_CONFIG
        await execute_lxc(container_name, f"config set {container_name} raw.lxc '{raw_lxc_config}'", node_id=node_id, operation_type="config")

        logger.info(f"LXC permissions applied to {container_name} on node {node_id}")
    except Exception as e:
        logger.error(f"Failed to apply LXC config to {container_name}: {e}")
        raise

import asyncio
import base64
import hashlib
import ipaddress
import logging
import re
import secrets
import shlex
import socket
import string
import subprocess
import urllib.error
import urllib.request

# ─────────────────────────────────────────────────────────────────────────────
# Helpers (formerly "import execute_lxc" / "from host_utils import ...", two
# modules that do not exist). Each one is defined ONLY if this file does not
# already have it, so your own versions in hvm.py are never replaced.
# ─────────────────────────────────────────────────────────────────────────────

if "logger" not in globals():
    logger = logging.getLogger(__name__)


if "run_host_cmd" not in globals():
    async def run_host_cmd(cmd: str, timeout: int = 600):
        """Run a shell command on this host. Returns (stdout, stderr, returncode)."""
        proc = await asyncio.create_subprocess_shell(
            cmd,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        try:
            out, err = await asyncio.wait_for(proc.communicate(), timeout)
        except asyncio.TimeoutError:
            proc.kill()
            await proc.communicate()
            return "", f"timed out after {timeout}s", 124
        return (out.decode(errors="replace").strip(),
                err.decode(errors="replace").strip(),
                proc.returncode)


if "execute_lxc" not in globals():
    async def execute_lxc(container_name: str, command: str, node_id: int = None,
                          operation_type: str = None, timeout: int = 600):
        """
        Run `lxc <command>` on THIS machine and raise on failure.
        node_id is ignored: this fallback does not support remote nodes.
        """
        proc = await asyncio.create_subprocess_exec(
            "lxc", *shlex.split(command),
            stdin=asyncio.subprocess.DEVNULL,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        try:
            out, err = await asyncio.wait_for(proc.communicate(), timeout)
        except asyncio.TimeoutError:
            proc.kill()
            await proc.communicate()
            raise RuntimeError(f"lxc command timed out for {container_name}")
        if proc.returncode != 0:
            raise RuntimeError(err.decode(errors="replace").strip()
                               or f"lxc exited with code {proc.returncode}")
        return out.decode(errors="replace").strip()


if "get_host_default_interface" not in globals():
    def get_host_default_interface() -> str:
        """Name of the interface that carries the default route (e.g. ens5)."""
        out = subprocess.run(
            ["ip", "-4", "route", "show", "default"],
            capture_output=True, text=True, timeout=10,
        ).stdout.split()
        if "dev" in out:
            return out[out.index("dev") + 1]
        raise RuntimeError("Could not detect the host's default network interface")


if "get_host_primary_ip" not in globals():
    def get_host_primary_ip() -> str:
        """Source IP the host uses for outbound traffic (sends no packets)."""
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]


if "is_behind_nat" not in globals():
    def is_behind_nat() -> bool:
        """True if the host's own address is private (so something NATs it)."""
        return ipaddress.ip_address(get_host_primary_ip()).is_private


if "wait_for_container_ready" not in globals():
    async def wait_for_container_ready(container_name: str, node_id: int,
                                       timeout: int = 60) -> bool:
        """Poll until `lxc exec` works inside the instance."""
        loop = asyncio.get_running_loop()
        deadline = loop.time() + timeout
        while loop.time() < deadline:
            try:
                await execute_lxc(container_name,
                    f"exec {container_name} -- true",
                    node_id=node_id, operation_type="config")
                return True
            except Exception:
                await asyncio.sleep(2)
        return False


if "wait_for_lxd_agent" not in globals():
    async def wait_for_lxd_agent(container_name: str, node_id: int,
                                 timeout: int = 180) -> bool:
        """For VMs, `lxc exec` only works once the LXD agent is running."""
        return await wait_for_container_ready(container_name, node_id, timeout)



# ─────────────────────────────────────────────────────────────────────────────
# Remote-node host commands (V10 Ultra)
# ─────────────────────────────────────────────────────────────────────────────
# IPv4 routing (ip route / iptables / proxy ARP / AWS secondary IPs) has to run
# on the node that HOSTS the VPS. Before, every one of those commands ran on
# the panel server, so a public IP applied to a VPS on a remote node only
# changed the panel's own routing table and never worked.
#
# The functions below that take a node_id now set _HOST_NODE for the current
# task. run_host_cmd(), get_host_default_interface(), get_host_primary_ip(),
# is_behind_nat(), _aws_lookup() and the bridge-prefix detection then run on
# that node through the node agent's /api/host_exec endpoint.
import contextvars
import functools
import inspect

_HOST_NODE = contextvars.ContextVar('hvm_host_node', default=None)
MIGRATION_TRANSFER_DIR = '/var/tmp/hvm-transfer'
MIGRATION_TIMEOUT = 6 * 3600


def _remote_host_node(node_id):
    """The node dict if node_id is a remote LXD node (not local, not Proxmox)."""
    try:
        node = get_node(int(node_id)) if node_id is not None else None
    except Exception:
        return None
    if not node or node.get('is_local') or (node.get('node_type') or 'lxd') == 'proxmox':
        return None
    return node


def node_shell(node, cmd: str, timeout: int = 120, check: bool = False):
    """Run a shell command on a node's HOST. Returns (stdout, stderr, rc)."""
    if not node or node.get('is_local'):
        try:
            p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
            out, err, rc = p.stdout.strip(), p.stderr.strip(), p.returncode
        except subprocess.TimeoutExpired:
            out, err, rc = '', f'timed out after {timeout}s', 124
    else:
        _base = node['url']
        if is_proxmox_node(node):
            # The Proxmox API (:8006) has NO /api/host_exec. Shell access needs the optional HVM host
            # agent (node.py) running on the Proxmox host; its URL is stored in nodes.pve_agent_url.
            _base = (node.get('pve_agent_url') or '').strip().rstrip('/')
            if not _base:
                out, err, rc = '', ('Proxmox node has no HVM host agent configured '
                                    '(nodes.pve_agent_url); shell commands are not available through the Proxmox API'), 254
                if check and rc != 0:
                    raise RuntimeError(f"[{node.get('name')}] {err}")
                return out, err, rc
        try:
            r = requests.post(f"{_base}/api/host_exec",
                              json={'cmd': cmd, 'timeout': timeout},
                              headers={'X-API-Key': node['api_key']},
                              timeout=timeout + 15, verify=bool(node.get('verify_ssl', 1)))
            r.raise_for_status()
            d = r.json()
            out, err, rc = (d.get('stdout') or '').strip(), (d.get('stderr') or '').strip(), int(d.get('returncode', 1))
        except requests.exceptions.RequestException as e:
            out, err, rc = '', f"node {node.get('name')} unreachable: {e}", 255
    if check and rc != 0:
        raise RuntimeError(f"[{(node or {}).get('name', 'local')}] `{cmd[:120]}` failed (rc={rc}): {(err or out)[-400:]}")
    return out, err, rc


_local_run_host_cmd = run_host_cmd


async def run_host_cmd(cmd: str, timeout: int = 600):
    """Run on the node hosting the VPS being configured (or this server)."""
    node = _HOST_NODE.get()
    if node is None:
        return await _local_run_host_cmd(cmd, timeout)
    return await asyncio.to_thread(node_shell, node, cmd, timeout, False)


_local_get_host_default_interface = get_host_default_interface
_local_get_host_primary_ip = get_host_primary_ip


def get_host_default_interface() -> str:
    node = _HOST_NODE.get()
    if node is None:
        return _local_get_host_default_interface()
    out, err, rc = node_shell(node, "ip -4 route show default", 20)
    parts = out.split()
    if rc == 0 and "dev" in parts:
        return parts[parts.index("dev") + 1]
    raise RuntimeError(f"Could not detect the default interface on node {node.get('name')}: {err or out}")


def get_host_primary_ip() -> str:
    node = _HOST_NODE.get()
    if node is None:
        return _local_get_host_primary_ip()
    out, err, rc = node_shell(node, "ip -4 route get 8.8.8.8", 20)
    m = re.search(r"\bsrc\s+(\d+\.\d+\.\d+\.\d+)", out)
    if not m:
        raise RuntimeError(f"Could not detect the primary IP of node {node.get('name')}: {err or out}")
    return m.group(1)


def is_behind_nat() -> bool:
    return ipaddress.ip_address(get_host_primary_ip()).is_private


_NAT_RANGE_CACHE = {}


def _nat_range() -> str:
    """lxdbr0 /24 prefix of the node being configured (cached per node)."""
    node = _HOST_NODE.get()
    if node is None:
        return CONTAINER_NAT_RANGE
    if node['id'] not in _NAT_RANGE_CACHE:
        out, _, rc = node_shell(node, f"ip -4 -o addr show dev {CONTAINER_BRIDGE}", 20)
        parts = out.split()
        try:
            _NAT_RANGE_CACHE[node['id']] = parts[parts.index("inet") + 1].split("/")[0].rsplit(".", 1)[0]
        except (ValueError, IndexError):
            return CONTAINER_NAT_RANGE
    return _NAT_RANGE_CACHE[node['id']]


_AWS_LOOKUP_SH = r"""M=http://169.254.169.254/latest
T=$(curl -s -f -m 3 -X PUT "$M/api/token" -H 'X-aws-ec2-metadata-token-ttl-seconds: 60') || exit 3
[ -z "$T" ] && exit 3
for mac in $(curl -s -f -m 3 -H "X-aws-ec2-metadata-token: $T" "$M/meta-data/network/interfaces/macs/"); do
  r=$(curl -s -f -m 3 -H "X-aws-ec2-metadata-token: $T" "$M/meta-data/network/interfaces/macs/${mac%/}/ipv4-associations/__PUB__") && [ -n "$r" ] && { echo "$r"; exit 0; }
done
exit 4"""


def _aws_lookup_remote(node, public_ip: str):
    out, _, rc = node_shell(node, _AWS_LOOKUP_SH.replace("__PUB__", public_ip), 30)
    if rc == 0 and out.split():
        return True, out.split()[0]
    if rc == 4:
        return True, None
    return False, None


def bind_host_node(index: int):
    """Decorator: run the coroutine with _HOST_NODE set from its node_id argument."""
    def deco(fn):
        sig = inspect.signature(fn)

        @functools.wraps(fn)
        async def wrapper(*args, **kwargs):
            if _HOST_NODE.get() is not None:
                return await fn(*args, **kwargs)
            try:
                node_id = sig.bind_partial(*args, **kwargs).arguments.get('node_id')
            except TypeError:
                node_id = args[index] if len(args) > index else None
            node = _remote_host_node(node_id)
            if node is None:
                return await fn(*args, **kwargs)
            token = _HOST_NODE.set(node)
            try:
                logger.info(f"[host] running {fn.__name__} on remote node {node.get('name')}")
                return await fn(*args, **kwargs)
            finally:
                _HOST_NODE.reset(token)
        return wrapper
    return deco


# ── file transfer between nodes (used by migration) ─────────────────────────
def format_bytes_short(n) -> str:
    try:
        n = float(n or 0)
    except Exception:
        return '0 B'
    for u in ('B', 'KB', 'MB', 'GB', 'TB'):
        if n < 1024 or u == 'TB':
            return f"{n:.1f} {u}" if u != 'B' else f"{int(n)} B"
        n /= 1024


def require_transfer_agent(node):
    """Remote nodes need node agent V10 Ultra (file transfer endpoints)."""
    try:
        r = requests.get(f"{node['url']}/api/info", headers={'X-API-Key': node['api_key']},
                         timeout=10, verify=bool(node.get('verify_ssl', 1)))
        r.raise_for_status()
        feats = r.json().get('features') or []
    except Exception as e:
        raise RuntimeError(f"Cannot reach node agent on {node['name']}: {e}")
    if 'file_transfer' not in feats:
        raise RuntimeError(f"Node {node['name']} runs an old node agent. Update node.py to "
                           f"HVM V10 Ultra on that server, then retry the migration.")


def node_file_info(node, path: str):
    """(size, sha256) of a file on a node."""
    q = shlex.quote(path)
    out, err, rc = node_shell(node, f"stat -c %s {q} && sha256sum {q}", 3600)
    lines = out.splitlines()
    if rc != 0 or len(lines) < 2:
        raise RuntimeError(f"Cannot read {path} on {(node or {}).get('name', 'local')}: {err or out}")
    return int(lines[0].strip()), lines[1].split()[0]


class _ProgressReader:
    def __init__(self, f, total, cb):
        self.f, self.total, self.cb, self.done, self._last = f, total, cb, 0, 0

    def read(self, n=-1):
        chunk = self.f.read(n if n and n > 0 else 1024 * 1024)
        self.done += len(chunk)
        if self.cb and (self.done - self._last > 32 * 1024 * 1024 or self.done == self.total):
            self._last = self.done
            try:
                self.cb(self.done, self.total)
            except Exception:
                pass
        return chunk

    def __len__(self):
        return self.total


def _download_from_node(node, remote_path, local_path, cb=None):
    with requests.get(f"{node['url']}/api/file/download", params={'path': remote_path},
                      headers={'X-API-Key': node['api_key']}, stream=True,
                      timeout=(15, 600), verify=bool(node.get('verify_ssl', 1))) as r:
        r.raise_for_status()
        total = int(r.headers.get('Content-Length') or 0)
        done = last = 0
        with open(local_path, 'wb') as f:
            for chunk in r.iter_content(chunk_size=1024 * 1024):
                if chunk:
                    f.write(chunk)
                    done += len(chunk)
                    if cb and done - last > 32 * 1024 * 1024:
                        last = done
                        cb(done, total)


def _upload_to_node(node, local_path, name, cb=None):
    total = os.path.getsize(local_path)
    with open(local_path, 'rb') as f:
        r = requests.post(f"{node['url']}/api/file/upload", params={'name': name},
                          data=_ProgressReader(f, total, cb),
                          headers={'X-API-Key': node['api_key'], 'Content-Type': 'application/octet-stream',
                                   'Content-Length': str(total)},
                          timeout=(15, 3600), verify=bool(node.get('verify_ssl', 1)))
    r.raise_for_status()
    d = r.json()
    if not d.get('success'):
        raise RuntimeError(d.get('error') or 'upload failed')
    return d['path']


def transfer_file_between_nodes(src, dst, src_path, name, cb=None):
    """Copy src_path from node src to MIGRATION_TRANSFER_DIR/name on node dst."""
    dst_path = f"{MIGRATION_TRANSFER_DIR}/{name}"
    if src.get('is_local') and dst.get('is_local'):
        return src_path
    if src.get('is_local'):
        return _upload_to_node(dst, src_path, name, cb)
    if dst.get('is_local'):
        os.makedirs(MIGRATION_TRANSFER_DIR, exist_ok=True)
        _download_from_node(src, src_path, dst_path, cb)
        return dst_path
    # remote -> remote: relay through the panel
    os.makedirs(MIGRATION_TRANSFER_DIR, exist_ok=True)
    relay = f"{MIGRATION_TRANSFER_DIR}/relay-{name}"
    try:
        _download_from_node(src, src_path, relay, (lambda d, t: cb(d // 2, t)) if cb else None)
        total = os.path.getsize(relay)
        return _upload_to_node(dst, relay, name, (lambda d, t: cb(total // 2 + d // 2, total)) if cb else None)
    finally:
        try:
            os.remove(relay)
        except OSError:
            pass


def _vps_is_vm(vps) -> bool:
    meta = vps.get('metadata') or {}
    if isinstance(meta, str):
        try:
            meta = json.loads(meta)
        except Exception:
            meta = {}
    return meta.get('vps_type') == 'kvm_vm'


async def _strip_host_devices(c, node_id):
    """After `lxc import`, drop devices tied to the OLD host (public IP NICs,
    port-forward proxies). They are recreated for the new host afterwards."""
    try:
        raw = await execute_lxc(c, f"query /1.0/instances/{c}", node_id=node_id, operation_type="config")
        devices = (json.loads(raw) if isinstance(raw, str) and raw.strip() else {}).get('devices') or {}
    except Exception as e:
        logger.warning(f"[migrate] could not read devices of {c}: {e}")
        devices = {}
    for name, dev in devices.items():
        t, nictype = dev.get('type'), dev.get('nictype', '')
        if t == 'proxy' or (t == 'nic' and (nictype == 'routed' or name in ('pubip', 'eth1'))):
            try:
                await execute_lxc(c, f"config device remove {c} {name}", node_id=node_id, operation_type="config")
            except Exception as e:
                logger.warning(f"[migrate] remove device {name}: {e}")
        elif t == 'nic' and dev.get('ipv4.address'):
            # static bridge IP from the old host may not fit this host's lxdbr0
            try:
                await execute_lxc(c, f"config device unset {c} {name} ipv4.address",
                                  node_id=node_id, operation_type="config")
            except Exception:
                pass
    try:
        raw = await execute_lxc(c, f"query /1.0/instances/{c}?recursion=1", node_id=node_id, operation_type="config")
        expanded = (json.loads(raw) if isinstance(raw, str) and raw.strip() else {}).get('expanded_devices') or {}
        if not any(d.get('type') == 'nic' for d in expanded.values()):
            await execute_lxc(c, f"config device add {c} eth0 nic nictype=bridged parent={CONTAINER_BRIDGE} name=eth0",
                              node_id=node_id, operation_type="config")
    except Exception as e:
        logger.warning(f"[migrate] eth0 check: {e}")


# ─────────────────────────────────────────────────────────────────────────────
# Constants
# ─────────────────────────────────────────────────────────────────────────────

CONTAINER_BRIDGE    = "lxdbr0"   # LXD default bridge


def _detect_bridge_prefix(default: str = "10.89.0") -> str:
    """
    LXD rejects a static ipv4.address outside the bridge's own subnet, so read
    the real prefix from the bridge. Assumes a /24 (the LXD default).
    """
    try:
        out = subprocess.run(
            ["ip", "-4", "-o", "addr", "show", "dev", CONTAINER_BRIDGE],
            capture_output=True, text=True, timeout=10,
        ).stdout.split()
        addr = out[out.index("inet") + 1].split("/")[0]
        return addr.rsplit(".", 1)[0]
    except Exception:
        return default


CONTAINER_NAT_RANGE = _detect_bridge_prefix()  # the container's internal bridge IP range


def _derive_container_private_ip(seed_ip: str) -> str:
    """
    LEGACY / fallback only — kept for the rare case where a VPS row can't be
    looked up (e.g. mid-error-cleanup before it's been created). Do NOT call
    this directly for normal setup/teardown; use _get_container_private_ip()
    instead, which is collision-checked and persisted (see its docstring for
    why: this function alone is NOT safe — two public IPs that merely share
    the same last octet, which is extremely common across different /24s,
    would be handed the exact same bridge IP here).
    """
    try:
        last = int(seed_ip.split(".")[-1])
        if 2 <= last <= 253:
            return f"{_nat_range()}.{last}"
    except Exception:
        pass
    # hash() changes on every Python restart; sha256 stays the same
    h = int(hashlib.sha256(seed_ip.encode()).hexdigest(), 16) % 250 + 2
    return f"{_nat_range()}.{h}"


_NAT_PRIVATE_IP_LOCK = None
_NAT_IPTABLES_LOCK = None


def _nat_private_ip_lock() -> asyncio.Lock:
    """Lazy-init so the Lock binds to whatever event loop is actually running,
    instead of whichever loop happened to exist at module-import time."""
    global _NAT_PRIVATE_IP_LOCK
    if _NAT_PRIVATE_IP_LOCK is None:
        _NAT_PRIVATE_IP_LOCK = asyncio.Lock()
    return _NAT_PRIVATE_IP_LOCK


def _nat_iptables_lock() -> asyncio.Lock:
    global _NAT_IPTABLES_LOCK
    if _NAT_IPTABLES_LOCK is None:
        _NAT_IPTABLES_LOCK = asyncio.Lock()
    return _NAT_IPTABLES_LOCK


async def _get_container_private_ip(container_name: str, node_id: int, public_ip: str) -> str:
    """
    Returns the stable NAT-bridge private IP (10.89.0.x) for this container.

    ROOT CAUSE FIX: the old _derive_container_private_ip() above built this
    purely from the last octet of `public_ip`. That is NOT collision-safe —
    any two public IPs from different /24s or different providers that
    happen to share the same last octet (very common in practice) were
    handed the exact SAME bridge IP. Two containers sharing one bridge IP
    causes duplicate-IP/ARP conflicts on lxdbr0 -> packet loss. Worse,
    _setup_nat_iptables()/_teardown_nat_iptables() match and clear "stale"
    SNAT rules by container_private_ip, so reinstalling *either* colliding
    container would silently delete the *other* container's working SNAT
    rule. That is exactly the "packet loss gets worse after reinstall /
    duplication" symptom this function fixes.

    The private IP is now allocated once per container, persisted in
    vps.metadata.nat_private_ip (so it stays IDENTICAL across reinstalls —
    reinstall just reuses it), and checked against every other VPS on the
    same node before being handed out, so it can never collide.
    """
    async with _nat_private_ip_lock():
        nat_prefix = _nat_range()
        vps_row = get_vps_by_container(container_name)
        meta = (vps_row or {}).get('metadata') or {}
        if isinstance(meta, str):
            try:
                meta = json.loads(meta)
            except Exception:
                meta = {}
        existing = meta.get('nat_private_ip')

        # Every OTHER VPS's already-claimed private IP on this node/bridge.
        used = set()
        for v in get_all_vps():
            if vps_row and v.get('id') == vps_row.get('id'):
                continue
            if v.get('node_id') != node_id:
                continue
            vm = v.get('metadata') or {}
            if isinstance(vm, str):
                try:
                    vm = json.loads(vm)
                except Exception:
                    vm = {}
            claimed = vm.get('nat_private_ip')
            if claimed:
                used.add(claimed)

        # Reuse the already-persisted IP for this container, as long as it's
        # still exclusively ours (stability across reinstalls/restarts).
        if existing and existing not in used:
            try:
                last = int(existing.split('.')[-1])
                if existing.startswith(nat_prefix + ".") and 2 <= last <= 253:
                    return existing
            except Exception:
                pass

        # First time (or the stored value was bad/colliding): prefer the
        # legacy, human-predictable slot (public IP's last octet) for
        # continuity if it's free, otherwise take the first free slot.
        preferred = None
        try:
            last = int(public_ip.split('.')[-1])
            if 2 <= last <= 253:
                preferred = f"{nat_prefix}.{last}"
        except Exception:
            pass

        chosen = preferred if (preferred and preferred not in used) else None
        if not chosen:
            for i in range(2, 254):
                cand = f"{nat_prefix}.{i}"
                if cand not in used:
                    chosen = cand
                    break
        if not chosen:
            # Bridge genuinely full (>252 active NAT containers on this one
            # node) — fall back rather than crash; a collision here is a
            # capacity problem, not a logic bug.
            logger.warning(f"[NAT] No free private IP slot left on {node_id}'s bridge "
                           f"for {container_name}; falling back to derived IP (may collide).")
            chosen = _derive_container_private_ip(public_ip)

        if vps_row:
            try:
                with get_db() as conn:
                    conn.execute(
                        "UPDATE vps SET metadata = json_set(COALESCE(metadata, '{}'), "
                        "'$.nat_private_ip', ?) WHERE id = ?",
                        (chosen, vps_row['id'])
                    )
                    conn.commit()
            except Exception as e:
                logger.warning(f"[NAT] Could not persist nat_private_ip for {container_name}: {e}")
        return chosen


async def _flush_conntrack_for_ip(*ips: str):
    """Best-effort: drop lingering conntrack entries for these IPs so old
    NAT translations from a previous install/reinstall can't misroute a
    packet or two while the new rules settle in. No-op if conntrack isn't installed."""
    targets = [ip for ip in ips if ip]
    if not targets:
        return
    parts = []
    for ip in targets:
        parts.append(f"conntrack -D -d {ip} 2>/dev/null")
        parts.append(f"conntrack -D -s {ip} 2>/dev/null")
    cmd = "command -v conntrack >/dev/null 2>&1 && { " + "; ".join(parts) + "; }; true"
    try:
        await run_host_cmd(cmd)
    except Exception:
        pass


# ─────────────────────────────────────────────────────────────────────────────
# iptables helpers — now match on aws_private_ip (match_ip), not public_ip
# ─────────────────────────────────────────────────────────────────────────────

async def _setup_nat_iptables(match_ip: str, container_private_ip: str,
                               host_iface: str):
    """
    Sets up DNAT + SNAT so the container is reachable via `match_ip`, and
    outbound traffic leaves with `match_ip` as its source.

    In AWS mode `match_ip` = aws_private_ip (because AWS itself does the EIP
    -> private IP translation, so by the time the packet reaches the host,
    the destination is already the private IP).

    In direct/non-AWS routed-IP mode, `match_ip` = public_ip (directly).
    All rules are idempotent (check-before-add).
    """
    logger.info(
        f"Setting up iptables NAT: {match_ip} <-> {container_private_ip} "
        f"via {host_iface}"
    )
    # "-w 10": wait up to 10s for the xtables lock instead of failing instantly.
    # Without this, two installs/reinstalls touching iptables at the same
    # moment (very normal under real traffic) could silently fail to add or
    # remove a rule -- several of these commands swallow stderr with
    # "2>/dev/null; true", so a lock contention failure here used to be
    # invisible and looked exactly like "random" packet loss/duplication.
    cmds = [
        # IP forwarding
        "echo 1 > /proc/sys/net/ipv4/ip_forward",
        "sysctl -w net.ipv4.ip_forward=1",

        # Conntrack tuning (same reasoning as the AWS/Azure/Oracle secondary-IP
        # path in _HOST_SCRIPT): a NATed host shares one conntrack table and
        # UDP timeout across every tenant VPS. Too-small/default values make
        # TCP+UDP daemon/game ports look "randomly broken" under load or on
        # long-lived connections once the table fills or a UDP session idles
        # past the default 30s timeout.
        "modprobe nf_conntrack 2>/dev/null; true",
        "sysctl -w net.netfilter.nf_conntrack_max=1048576 2>/dev/null; true",
        "sysctl -w net.netfilter.nf_conntrack_tcp_timeout_established=86400 2>/dev/null; true",
        "sysctl -w net.netfilter.nf_conntrack_udp_timeout=60 2>/dev/null; true",
        "sysctl -w net.netfilter.nf_conntrack_udp_timeout_stream=300 2>/dev/null; true",
        (
            "mkdir -p /etc/sysctl.d && printf "
            "'net.netfilter.nf_conntrack_max=1048576\\n"
            "net.netfilter.nf_conntrack_tcp_timeout_established=86400\\n"
            "net.netfilter.nf_conntrack_udp_timeout=60\\n"
            "net.netfilter.nf_conntrack_udp_timeout_stream=300\\n' "
            "> /etc/sysctl.d/99-hvm-conntrack.conf 2>/dev/null; true"
        ),

        # TCP MSS clamp — stops forwarded TCP from hanging on networks with a
        # smaller path MTU than this host's own NIC (same fix already applied
        # in the AWS/Azure/Oracle host script).
        (
            "iptables -w 10 -t mangle -C FORWARD -p tcp --tcp-flags SYN,RST SYN "
            "-j TCPMSS --clamp-mss-to-pmtu 2>/dev/null || "
            "iptables -w 10 -t mangle -I FORWARD 1 -p tcp --tcp-flags SYN,RST SYN "
            "-j TCPMSS --clamp-mss-to-pmtu 2>/dev/null; true"
        ),

        # Drop stale DNAT rules for this match_ip (e.g. an older container still
        # mapped to the same IP) so the new mapping is the only one.
        (
            f"iptables -w 10 -t nat -S PREROUTING | grep -F -- '-d {match_ip}/32 ' | "
            f"grep -F -- '-j DNAT' | sed 's/^-A /-D /' | "
            f"while read -r r; do iptables -w 10 -t nat $r 2>/dev/null; done; true"
        ),

        # DNAT: incoming traffic to match_ip -> the container's internal IP
        (
            f"iptables -w 10 -t nat -C PREROUTING -d {match_ip} -j DNAT "
            f"--to-destination {container_private_ip} 2>/dev/null || "
            f"iptables -w 10 -t nat -A PREROUTING -d {match_ip} -j DNAT "
            f"--to-destination {container_private_ip}"
        ),

        # Drop stale SNAT rules for this container (it must have exactly one source IP)
        (
            f"iptables -w 10 -t nat -S POSTROUTING | grep -F -- '-s {container_private_ip}/32 ' | "
            f"grep -F -- '-j SNAT' | sed 's/^-A /-D /' | "
            f"while read -r r; do iptables -w 10 -t nat $r 2>/dev/null; done; true"
        ),

        # SNAT: outbound traffic from the container gets source -> match_ip
        (
            f"iptables -w 10 -t nat -C POSTROUTING -s {container_private_ip} "
            f"-o {host_iface} -j SNAT --to-source {match_ip} 2>/dev/null || "
            f"iptables -w 10 -t nat -I POSTROUTING 1 -s {container_private_ip} "
            f"-o {host_iface} -j SNAT --to-source {match_ip}"
        ),

        # Keep the real client IP: no masquerade for outside traffic entering the bridge
        (
            f"while iptables -w 10 -t nat -D POSTROUTING -o {CONTAINER_BRIDGE} ! -s {CONTAINER_NAT_RANGE}.0/24 -j ACCEPT 2>/dev/null; do :; done; "
            f"iptables -w 10 -t nat -I POSTROUTING 1 -o {CONTAINER_BRIDGE} ! -s {CONTAINER_NAT_RANGE}.0/24 -j ACCEPT"
        ),

        # FORWARD: new incoming connections (SSH, HTTP, etc.) -> this container
        (
            f"iptables -w 10 -C FORWARD -i {host_iface} -o {CONTAINER_BRIDGE} "
            f"-d {container_private_ip} -j ACCEPT 2>/dev/null || "
            f"iptables -w 10 -I FORWARD 1 -i {host_iface} -o {CONTAINER_BRIDGE} "
            f"-d {container_private_ip} -j ACCEPT"
        ),

        # FORWARD: bridge → host iface
        (
            f"iptables -w 10 -C FORWARD -i {CONTAINER_BRIDGE} -o {host_iface} "
            f"-j ACCEPT 2>/dev/null || "
            f"iptables -w 10 -A FORWARD -i {CONTAINER_BRIDGE} -o {host_iface} -j ACCEPT"
        ),

        # FORWARD: host iface -> bridge (established/related only)
        (
            f"iptables -w 10 -C FORWARD -i {host_iface} -o {CONTAINER_BRIDGE} "
            f"-m state --state RELATED,ESTABLISHED -j ACCEPT 2>/dev/null || "
            f"iptables -w 10 -A FORWARD -i {host_iface} -o {CONTAINER_BRIDGE} "
            f"-m state --state RELATED,ESTABLISHED -j ACCEPT"
        ),

        # Persist
        (
            "mkdir -p /etc/iptables && "
            "iptables-save > /etc/iptables/rules.v4 2>/dev/null || "
            "iptables-save > /etc/iptables.rules 2>/dev/null || true"
        ),
    ]
    async with _nat_iptables_lock():
        for cmd in cmds:
            stdout, stderr, rc = await run_host_cmd(cmd)
            if rc != 0 and stderr:
                logger.warning(f"iptables warning (rc={rc}): {stderr[:120]}")
            else:
                logger.info(f"iptables ok: {cmd[:70]}...")
        # Drop any lingering conntrack state for this pair (e.g. leftover from
        # a previous container that used this same IP) so traffic can't be
        # transiently matched against a stale translation while rules settle.
        await _flush_conntrack_for_ip(match_ip, container_private_ip)


async def _teardown_nat_iptables(match_ip: str, container_private_ip: str,
                                  host_iface: str):
    """Removes the iptables NAT rules set up for match_ip."""
    logger.info(f"Removing iptables NAT: {match_ip} <-> {container_private_ip}")
    cmds = [
        (
            f"iptables -w 10 -t nat -D PREROUTING -d {match_ip} -j DNAT "
            f"--to-destination {container_private_ip} 2>/dev/null || true"
        ),
        (
            f"iptables -w 10 -t nat -D POSTROUTING -s {container_private_ip} "
            f"-o {host_iface} -j SNAT --to-source {match_ip} 2>/dev/null || true"
        ),
        (
            f"iptables -w 10 -t nat -D POSTROUTING -s {container_private_ip} "
            f"-o {host_iface} -j MASQUERADE 2>/dev/null || true"
        ),
        (
            f"iptables -w 10 -D FORWARD -i {host_iface} -o {CONTAINER_BRIDGE} "
            f"-d {container_private_ip} -j ACCEPT 2>/dev/null || true"
        ),
        (
            "mkdir -p /etc/iptables && "
            "iptables-save > /etc/iptables/rules.v4 2>/dev/null || "
            "iptables-save > /etc/iptables.rules 2>/dev/null || true"
        ),
    ]
    async with _nat_iptables_lock():
        for cmd in cmds:
            await run_host_cmd(cmd)
        await _flush_conntrack_for_ip(match_ip, container_private_ip)


# ─────────────────────────────────────────────────────────────────────────────
# Persistence inside the container
# ─────────────────────────────────────────────────────────────────────────────

async def _persist_ip_config_nat(container_name: str, private_ip: str,
                                  public_ip: str, gateway: str, node_id: int):
    """
    Persists the network config inside the container (so it survives reboots).
    `private_ip` here is the container's internal bridge IP (10.89.0.x) — this
    is what real routing uses. `public_ip` is added only as a cosmetic alias,
    so that running `ip a` inside the container shows the user their public IP.
    """
    persist_cmds = [
        # ── Debian/Ubuntu (ifupdown) ──────────────────────────────────
        (
            f"mkdir -p /etc/network/interfaces.d && "
            f"cat > /etc/network/interfaces.d/eth0.cfg << 'IFACE_EOF'\n"
            f"auto eth0\n"
            f"iface eth0 inet static\n"
            f"    address {private_ip}\n"
            f"    netmask 255.255.255.0\n"
            f"    gateway {gateway}\n"
            f"\n"
            f"auto eth0:pub\n"
            f"iface eth0:pub inet static\n"
            f"    address {public_ip}\n"
            f"    netmask 255.255.255.255\n"
            f"IFACE_EOF"
        ),
        # ── RHEL/CentOS (network-scripts) ────────────────────────────
        (
            f"mkdir -p /etc/sysconfig/network-scripts && "
            f"printf 'DEVICE=eth0\\nBOOTPROTO=static\\n"
            f"IPADDR={private_ip}\\nNETMASK=255.255.255.0\\n"
            f"GATEWAY={gateway}\\nONBOOT=yes\\nDNS1=8.8.8.8\\n' "
            f"> /etc/sysconfig/network-scripts/ifcfg-eth0 && "
            f"printf 'DEVICE=eth0:pub\\nBOOTPROTO=static\\n"
            f"IPADDR={public_ip}\\nNETMASK=255.255.255.255\\nONBOOT=yes\\n' "
            f"> /etc/sysconfig/network-scripts/ifcfg-eth0:pub"
        ),
        # ── systemd-networkd (Ubuntu 20.04+, Debian 11+) ─────────────
        (
            f"mkdir -p /etc/systemd/network && "
            f"cat > /etc/systemd/network/10-eth0.network << 'NET_EOF'\n"
            f"[Match]\n"
            f"Name=eth0\n"
            f"\n"
            f"[Network]\n"
            f"Address={private_ip}/24\n"
            f"Address={public_ip}/32\n"
            f"Gateway={gateway}\n"
            f"DNS=8.8.8.8\n"
            f"DNS=1.1.1.1\n"
            f"NET_EOF\n"
            f"systemctl enable systemd-networkd 2>/dev/null || true"
        ),
        # ── rc.local universal fallback ───────────────────────────────
        (
            f"cat > /etc/rc.local << 'RC_EOF'\n"
            f"#!/bin/bash\n"
            f"# VPS panel — restore network config on boot\n"
            f"ip link set eth0 up 2>/dev/null || true\n"
            f"ip addr add {private_ip}/24 dev eth0 2>/dev/null || true\n"
            f"ip addr add {public_ip}/32 dev eth0 label eth0:pub 2>/dev/null || true\n"
            f"ip route del default 2>/dev/null || true\n"
            f"ip route add default via {gateway} dev eth0 2>/dev/null || true\n"
            f"echo 'nameserver 8.8.8.8' > /etc/resolv.conf\n"
            f"echo 'nameserver 1.1.1.1' >> /etc/resolv.conf\n"
            f"exit 0\n"
            f"RC_EOF\n"
            f"chmod +x /etc/rc.local && "
            f"systemctl enable rc-local 2>/dev/null || "
            f"systemctl enable rc.local 2>/dev/null || true"
        ),
    ]
    for cmd in persist_cmds:
        try:
            await execute_lxc(container_name,
                f"exec {container_name} -- bash -c \"{cmd}\"",
                node_id=node_id, operation_type="config")
        except Exception as pe:
            logger.warning(f"[AWS] Persist cmd failed (non-fatal): {pe}")

    # Wings & co. must see the PUBLIC IP, not the 10.x one: point the hostname at it,
    # and keep eth0:pub + that /etc/hosts line alive (before Docker/Wings, then every 30s).
    nat_script = ("#!/bin/bash\n"
                  "ip link set eth0 up 2>/dev/null\n"
                  f"ip -4 addr show dev eth0 | grep -qw {public_ip} || "
                  f"ip addr add {public_ip}/32 dev eth0 label eth0:pub 2>/dev/null\n"
                  "H=$(hostname 2>/dev/null || echo localhost)\n"
                  f"grep -qE \"^{public_ip}[[:space:]]+$H\\$\" /etc/hosts 2>/dev/null || "
                  "{ sed -i \"/[[:space:]]$H\\$/d\" /etc/hosts 2>/dev/null; "
                  f"printf '%s\\t%s\\n' {public_ip} \"$H\" >> /etc/hosts; }}\n"
                  "exit 0\n")
    try:
        await _install_pubip_units(container_name, node_id, nat_script)
        await execute_lxc(container_name,
            f"exec {container_name} -- bash /usr/local/bin/hvm-pubip.sh",
            node_id=node_id, operation_type="config")
    except Exception as pe:
        logger.warning(f"[NAT] public-IP watchdog install failed (non-fatal): {pe}")


# ─────────────────────────────────────────────────────────────────────────────
# AWS path — same method as the working "LXC Full Traffic Forwarding" script
# ─────────────────────────────────────────────────────────────────────────────

AWS_ROUTE_TABLE = 200
CREDENTIALS_DIR = "/root/vpspanel_credentials"

# Host side. Saved to disk and re-run by systemd, so it survives host reboots.
_HOST_SCRIPT = r"""#!/bin/bash
# Generated by the VPS panel. Safe to run more than once.
SEC_IP="__SEC_IP__"
PUB_IP="__PUB_IP__"
LXC_IP="__LXC_IP__"
TABLE="__TABLE__"

NIC=$(ip route show default | awk '/default/ {print $5}' | head -n 1)
GW=$(ip route show default | awk '/default/ {print $3}' | head -n 1)
if [ -z "$NIC" ] || [ -z "$GW" ]; then echo "No default route found" >&2; exit 1; fi

# Kernel forwarding and routing
sysctl -w net.ipv4.ip_forward=1 >/dev/null
sysctl -w net.ipv4.conf.all.forwarding=1 >/dev/null
sysctl -w net.ipv4.conf.all.rp_filter=0 >/dev/null
sysctl -w net.ipv4.conf.default.rp_filter=0 >/dev/null
sysctl -w "net.ipv4.conf.$NIC.rp_filter=0" >/dev/null

# Conntrack tuning — a NATed routed IP (AWS/Oracle/Azure secondary-IP method)
# puts every TCP+UDP flow for every tenant VPS through this host's single
# conntrack table. With the kernel default (usually 65536-262144 entries)
# a handful of VPS running daemons that keep many connections open (a
# panel/daemon on 8080+443, game/voice servers on UDP, etc.) can fill the
# table under load; once full, NEW connections on affected ports start
# getting silently dropped instead of forwarded — looking exactly like
# "this port stopped working" even though the DNAT/SNAT rules are correct.
# The default UDP timeouts are also short (30s unreplied / 180s assured),
# which drops long-lived UDP sessions (voice/game daemons) mid-session.
# Bump both; safe to re-apply, and persisted so it survives reboots.
modprobe nf_conntrack >/dev/null 2>&1 || true
CONNTRACK_MAX=1048576
if [ -w /proc/sys/net/netfilter/nf_conntrack_max ]; then
    sysctl -w net.netfilter.nf_conntrack_max=$CONNTRACK_MAX >/dev/null 2>&1 || true
    sysctl -w net.netfilter.nf_conntrack_tcp_timeout_established=86400 >/dev/null 2>&1 || true
    sysctl -w net.netfilter.nf_conntrack_udp_timeout=60 >/dev/null 2>&1 || true
    sysctl -w net.netfilter.nf_conntrack_udp_timeout_stream=300 >/dev/null 2>&1 || true
fi
mkdir -p /etc/sysctl.d
printf 'net.netfilter.nf_conntrack_max=%s\nnet.netfilter.nf_conntrack_tcp_timeout_established=86400\nnet.netfilter.nf_conntrack_udp_timeout=60\nnet.netfilter.nf_conntrack_udp_timeout_stream=300\n' "$CONNTRACK_MAX" > /etc/sysctl.d/99-hvm-conntrack.conf 2>/dev/null
CT_COUNT=$(cat /proc/sys/net/netfilter/nf_conntrack_count 2>/dev/null || echo 0)
CT_MAX=$(cat /proc/sys/net/netfilter/nf_conntrack_max 2>/dev/null || echo 0)
echo "[CONNTRACK] count=$CT_COUNT max=$CT_MAX"

# Attach the secondary private IP to the host
ip addr replace "$SEC_IP/32" dev "$NIC" || exit 1
if command -v arping >/dev/null 2>&1; then
    arping -U -c 3 -I "$NIC" "$SEC_IP" >/dev/null 2>&1 || true
fi

# Policy routing
while ip rule del from "$SEC_IP" lookup "$TABLE" 2>/dev/null; do :; done
while ip rule del from "$LXC_IP" lookup "$TABLE" 2>/dev/null; do :; done
ip rule add from "$SEC_IP" lookup "$TABLE" priority 100 || exit 1
ip rule add from "$LXC_IP" lookup "$TABLE" priority 101 || exit 1
ip route replace default via "$GW" dev "$NIC" table "$TABLE" || exit 1
ip route flush cache 2>/dev/null || true

# Put each rule at the top of its chain, without duplicates
top_rule() {
    local table="$1" chain="$2"
    shift 2
    while iptables -t "$table" -D "$chain" "$@" 2>/dev/null; do :; done
    iptables -t "$table" -I "$chain" 1 "$@" || exit 1
}
# Keep the REAL client IP for traffic coming from outside (no masquerade into the bridge)
while iptables -t nat -D POSTROUTING -o "__BRIDGE__" ! -s "__BRIDGE_NET__" -j ACCEPT 2>/dev/null; do :; done
iptables -t nat -I POSTROUTING 1 -o "__BRIDGE__" ! -s "__BRIDGE_NET__" -j ACCEPT 2>/dev/null || true
top_rule filter FORWARD -d "$LXC_IP" -j ACCEPT
top_rule filter FORWARD -s "$LXC_IP" -j ACCEPT
top_rule nat PREROUTING -d "$SEC_IP" -j DNAT --to-destination "$LXC_IP"
top_rule nat PREROUTING -d "$PUB_IP" -j DNAT --to-destination "$LXC_IP"
top_rule nat POSTROUTING -s "$LXC_IP" -o "$NIC" -j SNAT --to-source "$SEC_IP"

# Same NAT in nftables, in its OWN table that runs BEFORE LXD's masquerade rule.
# Without this LXD can masquerade the guest as the host's main IP first, and
# `curl ifconfig.me` inside the VPS would not show the AWS public IP.
TBL="hvm_aws_${SEC_IP//./_}"
if command -v nft >/dev/null 2>&1; then
    nft delete table ip "$TBL" 2>/dev/null
    nft -f - <<NFT
table ip $TBL {
    chain pre {
        type nat hook prerouting priority -150; policy accept;
        ip daddr $SEC_IP dnat to $LXC_IP
        ip daddr $PUB_IP dnat to $LXC_IP
    }
    chain post {
        type nat hook postrouting priority 90; policy accept;
        ip saddr $LXC_IP oifname "$NIC" snat to $SEC_IP
    }
}
NFT
fi
# forget connections that were already masqueraded with the wrong source IP
# TCP MSS clamp: stops big packets (apt/https) from hanging on "0% [Working]"
iptables -t mangle -C FORWARD -p tcp --tcp-flags SYN,RST SYN -j TCPMSS --clamp-mss-to-pmtu 2>/dev/null || \
    iptables -t mangle -I FORWARD 1 -p tcp --tcp-flags SYN,RST SYN -j TCPMSS --clamp-mss-to-pmtu 2>/dev/null || true
if command -v conntrack >/dev/null 2>&1; then
    conntrack -D -s "$LXC_IP" >/dev/null 2>&1 || true
fi

if command -v netfilter-persistent >/dev/null 2>&1; then
    netfilter-persistent save >/dev/null 2>&1 || true
fi
exit 0
"""

# Runs inside the container: install and enable SSH
_GUEST_SCRIPT = r"""#!/bin/bash
set -e
export DEBIAN_FRONTEND=noninteractive

printf 'nameserver 8.8.8.8\nnameserver 1.1.1.1\n' > /etc/resolv.conf || true
ip route replace default via __GATEWAY__ dev __NIC__ || true

# Cosmetic eth1 carrying the public IPv4. eth0 stays the container's real/
# internal interface (the one all the DNAT/SNAT traffic above actually rides
# on) — eth1 is just a dummy link holding the public address as an alias, so
# `ip a` inside an AWS-routed container shows eth0 + eth1 the same way a
# direct/non-AWS routed-IP container already does.
ip link add eth1 type dummy 2>/dev/null || true
ip link set eth1 up 2>/dev/null || true
ip addr flush dev eth1 2>/dev/null || true
ip addr add __PUB_IP__/32 dev eth1 2>/dev/null || true

# A lot of daemons (Pterodactyl Wings included) work out "my own IP" by
# resolving their own hostname rather than reading `ip route`/`hostname -I`
# — so even though eth1 carries the public IP, software using that method
# still finds the container's internal/bridge IP (eth0) first and reports
# THAT as its public-facing/client IP. Point the hostname at the public IP
# in /etc/hosts so hostname-based self-IP lookups resolve correctly too.
H=$(hostname 2>/dev/null || echo localhost)
sed -i "/[[:space:]]$H\$/d" /etc/hosts 2>/dev/null || true
printf '%s\t%s\n' "__PUB_IP__" "$H" >> /etc/hosts

if [ ! -x /usr/sbin/sshd ]; then
    if command -v apt-get >/dev/null 2>&1; then
        apt-get update -y >/dev/null
        apt-get install -y openssh-server curl >/dev/null
    elif command -v dnf >/dev/null 2>&1; then
        dnf install -y openssh-server curl >/dev/null
    elif command -v yum >/dev/null 2>&1; then
        yum install -y openssh-server curl >/dev/null
    else
        echo "No supported package manager to install openssh-server" >&2
        exit 1
    fi
fi

mkdir -p /run/sshd /etc/ssh/sshd_config.d
ssh-keygen -A >/dev/null 2>&1 || true
sed -i 's/^#*PermitRootLogin.*/PermitRootLogin yes/' /etc/ssh/sshd_config
sed -i 's/^#*PasswordAuthentication.*/PasswordAuthentication yes/' /etc/ssh/sshd_config
# Cloud images disable password login in this folder; 00- is read first and wins
printf 'PermitRootLogin yes\nPasswordAuthentication yes\n' > /etc/ssh/sshd_config.d/00-vpspanel.conf

echo '__CRED_B64__' | base64 -d | chpasswd

# Restore DNS, the default route, and the cosmetic eth1 on every container boot
cat > /usr/local/sbin/lxc-ssh-forward.sh << 'EOF'
#!/bin/bash
printf 'nameserver 8.8.8.8\nnameserver 1.1.1.1\n' > /etc/resolv.conf || true
ip route replace default via __GATEWAY__ dev __NIC__ || true
ip link add eth1 type dummy 2>/dev/null || true
ip link set eth1 up 2>/dev/null || true
ip addr replace __PUB_IP__/32 dev eth1 2>/dev/null || true
H=$(hostname 2>/dev/null || echo localhost)
sed -i "/[[:space:]]$H\$/d" /etc/hosts 2>/dev/null || true
printf '%s\t%s\n' "__PUB_IP__" "$H" >> /etc/hosts
EOF
chmod +x /usr/local/sbin/lxc-ssh-forward.sh

cat > /etc/systemd/system/lxc-ssh-forward.service << 'EOF'
[Unit]
Description=LXC Networking and SSH Forwarding Initializer
After=network.target
Wants=network.target
Before=network-online.target docker.service containerd.service wings.service

[Service]
Type=oneshot
RemainAfterExit=yes
ExecStart=/usr/local/sbin/lxc-ssh-forward.sh

[Install]
WantedBy=multi-user.target
EOF

# Watchdog: re-attach eth1 / public IP / default route if they ever vanish
cat > /etc/systemd/system/lxc-ssh-forward-refresh.service << 'EOF'
[Unit]
Description=Re-attach public IPv4 (eth1)

[Service]
Type=oneshot
ExecStart=/usr/local/sbin/lxc-ssh-forward.sh
EOF
cat > /etc/systemd/system/lxc-ssh-forward.timer << 'EOF'
[Unit]
Description=Public IPv4 watchdog

[Timer]
OnBootSec=20
OnUnitActiveSec=30
AccuracySec=5
Unit=lxc-ssh-forward-refresh.service

[Install]
WantedBy=timers.target
EOF

systemctl daemon-reload
systemctl enable lxc-ssh-forward.service >/dev/null 2>&1
systemctl enable --now lxc-ssh-forward.timer >/dev/null 2>&1 || true
systemctl unmask ssh >/dev/null 2>&1 || true
systemctl enable ssh >/dev/null 2>&1 || systemctl enable sshd >/dev/null 2>&1 || true
systemctl restart ssh 2>/dev/null || systemctl restart sshd 2>/dev/null || service ssh restart

for i in $(seq 1 15); do
    if timeout 2 bash -c '</dev/tcp/127.0.0.1/22' 2>/dev/null; then exit 0; fi
    sleep 1
done
echo "SSH is not listening on port 22 inside the container" >&2
exit 1
"""


def _fill(template: str, **values) -> str:
    for key, value in values.items():
        template = template.replace(f"__{key}__", str(value))
    return template


def _b64(text: str) -> str:
    return base64.b64encode(text.encode()).decode()


async def _must_run(cmd: str, what: str) -> str:
    """Run a host command and raise with the real error if it fails."""
    stdout, stderr, rc = await run_host_cmd(cmd)
    if rc != 0:
        raise RuntimeError(f"{what} failed (rc={rc}): {(stderr or stdout or '')[-500:]}")
    return stdout or ""


async def _restore_default_network(container_name: str):
    """
    Undo what the previous version wrote (static 10.89.0.x address) so the
    container gets its normal DHCP address from lxdbr0 again.
    """
    _, _, rc = await run_host_cmd(
        f"lxc exec {container_name} -- grep -qs 'VPS panel' /etc/rc.local < /dev/null"
    )
    if rc != 0:
        return  # nothing left over

    logger.info(f"[AWS] Removing old static network config from {container_name}")
    await _must_run(
        f"lxc exec {container_name} -- rm -f /etc/rc.local "
        f"/etc/systemd/network/10-eth0.network /etc/network/interfaces.d/eth0.cfg "
        f"/etc/sysconfig/network-scripts/ifcfg-eth0:pub < /dev/null",
        "Removing old network files",
    )
    # RHEL images: switch the overwritten ifcfg-eth0 back to DHCP
    await run_host_cmd(
        f"lxc exec {container_name} -- sh -c 'f=/etc/sysconfig/network-scripts/ifcfg-eth0; "
        f"[ -f $f ] && printf \"DEVICE=eth0\\nBOOTPROTO=dhcp\\nONBOOT=yes\\n\" > $f || true' "
        f"< /dev/null"
    )
    # Drop the instance-level NIC with the old static address
    await run_host_cmd(f"lxc config device remove {container_name} eth0 < /dev/null")
    _, _, has_nic = await run_host_cmd(
        f"lxc config show {container_name} --expanded < /dev/null | grep -qE '^  eth0:'"
    )
    if has_nic != 0:  # no profile provides eth0, so add a plain bridged NIC
        await _must_run(
            f"lxc config device add {container_name} eth0 nic nictype=bridged "
            f"parent={CONTAINER_BRIDGE} name=eth0 < /dev/null",
            "Adding bridge NIC",
        )
    await _must_run(f"lxc restart {container_name} --force < /dev/null", "Container restart")


async def _get_bridge_interface() -> ipaddress.IPv4Interface:
    out = await _must_run(
        f"ip -4 -o addr show dev {CONTAINER_BRIDGE}", f"Reading {CONTAINER_BRIDGE}"
    )
    parts = out.split()
    if "inet" not in parts:
        raise RuntimeError(f"{CONTAINER_BRIDGE} has no IPv4 address")
    return ipaddress.ip_interface(parts[parts.index("inet") + 1])


async def _get_container_ip(container_name: str, bridge: ipaddress.IPv4Interface,
                            timeout: int = 90):
    """Return (ip, nic_name) of the container's address on the bridge network."""
    for _ in range(max(1, timeout // 3)):
        stdout, _, rc = await run_host_cmd(
            f"lxc exec {container_name} -- ip -4 -o addr show scope global < /dev/null"
        )
        if rc == 0:
            for line in (stdout or "").splitlines():
                parts = line.split()
                if "inet" not in parts:
                    continue
                addr = ipaddress.ip_interface(parts[parts.index("inet") + 1]).ip
                if addr in bridge.network and addr != bridge.ip:
                    return str(addr), parts[1].split("@")[0]
        await asyncio.sleep(3)
    raise RuntimeError(
        f"{container_name} has no IP on {CONTAINER_BRIDGE}. "
        f"Check: lxc list {container_name}"
    )


async def _clear_aws_nat_rules(aws_private_ip: str, public_ip: str) -> set:
    """
    Delete every DNAT/SNAT rule for these IPs, whichever container IP it points
    to. Returns the container IPs that were in use.
    """
    targets = {aws_private_ip, public_ip}
    container_ips = set()
    for chain in ("PREROUTING", "POSTROUTING"):
        stdout, _, _ = await run_host_cmd(f"iptables -t nat -S {chain}")
        for line in (stdout or "").splitlines():
            parts = line.split()
            opts = dict(zip(parts, parts[1:]))
            is_dnat = ("--to-destination" in opts
                       and opts.get("-d", "").split("/")[0] in targets)
            is_snat = opts.get("--to-source") in targets
            if is_dnat:
                container_ips.add(opts["--to-destination"])
            if is_dnat or is_snat:
                await run_host_cmd("iptables -t nat " + line.replace("-A", "-D", 1))
    return container_ips


def _aws_lookup_sync(public_ip: str):
    """
    Ask the EC2 metadata service which private IP this Elastic IP is associated
    with. Returns (is_aws, private_ip or None).
    """
    base = "http://169.254.169.254/latest"
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call(path, headers, method="GET"):
        req = urllib.request.Request(base + path, headers=headers, method=method)
        with opener.open(req, timeout=3) as resp:
            return resp.read().decode().strip()

    try:
        token = call("/api/token",
                     {"X-aws-ec2-metadata-token-ttl-seconds": "60"}, "PUT")
        auth = {"X-aws-ec2-metadata-token": token}
        macs = call("/meta-data/network/interfaces/macs/", auth).split()
    except OSError:
        return False, None  # no metadata service: not an EC2 server

    for mac in macs:
        try:
            found = call(f"/meta-data/network/interfaces/macs/{mac.rstrip('/')}"
                         f"/ipv4-associations/{public_ip}", auth).split()
        except urllib.error.HTTPError as e:
            if e.code == 404:
                continue  # not associated with this network interface
            raise
        if found:
            return True, found[0]
    return True, None


_AWS_LOOKUP_CACHE = {}


async def _aws_lookup(public_ip: str):
    public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    node = _HOST_NODE.get()
    key = (node.get('id') if isinstance(node, dict) else None, public_ip)
    hit = _AWS_LOOKUP_CACHE.get(key)
    if hit and time.time() - hit[0] < 600:
        return hit[1]
    if node is not None:
        res = await asyncio.to_thread(_aws_lookup_remote, node, public_ip)
    else:
        loop = asyncio.get_running_loop()
        res = await loop.run_in_executor(None, _aws_lookup_sync, public_ip)
    _AWS_LOOKUP_CACHE[key] = (time.time(), res)
    return res


async def _saved_aws_private_ip(public_ip: str):
    """Private IP from the saved host script (works even after disassociation)."""
    public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    stdout, _, _ = await run_host_cmd(
        f"grep -lF 'PUB_IP=\"{public_ip}\"' "
        f"/usr/local/sbin/vpspanel-secondary-ip-*.sh 2>/dev/null"
    )
    match = re.search(r"vpspanel-secondary-ip-(\d+-\d+-\d+-\d+)\.sh", stdout or "")
    return match.group(1).replace("-", ".") if match else None


async def configure_routed_ip_aws(container_name: str, public_ip: str,
                                   aws_private_ip: str, node_id: int,
                                   is_vm: bool = False, root_password: str = None):
    """
    Forward ALL traffic: Elastic IP -> secondary private IP -> container, then
    enable root SSH inside the container.

    Returns a dict with the SSH login. If root_password is not given, a new
    random one is generated. It is also saved in CREDENTIALS_DIR on the host.
    """
    # These values go into shell commands, so validate them first
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]*", container_name):
        raise ValueError(f"Invalid container name: {container_name!r}")
    public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    aws_private_ip = str(ipaddress.IPv4Address(aws_private_ip.strip()))
    if root_password and ("\n" in root_password or "\r" in root_password):
        raise ValueError("root_password must be a single line")

    wait = wait_for_lxd_agent if is_vm else wait_for_container_ready
    if not await wait(container_name, node_id, timeout=180 if is_vm else 60):
        raise RuntimeError(f"{container_name} is not running or not ready")

    await _must_run(
        f"lxc config set {container_name} boot.autostart true < /dev/null",
        "Enabling autostart",
    )
    await _restore_default_network(container_name)
    if not await wait(container_name, node_id, timeout=180 if is_vm else 60):
        raise RuntimeError(f"{container_name} did not come back after restart")

    # Use the container's own bridge IP (the manual script asks you to type it)
    bridge = await _get_bridge_interface()
    container_ip, nic = await _get_container_ip(container_name, bridge)

    # Pin that address so it cannot change after a reboot
    pin = f"{container_name} eth0 ipv4.address={container_ip} < /dev/null"
    _, _, rc = await run_host_cmd(f"lxc config device set {pin}")
    if rc != 0:
        _, stderr, rc = await run_host_cmd(f"lxc config device override {pin}")
        if rc != 0:
            logger.warning(f"[AWS] Could not pin {container_ip}: {stderr}")
    await asyncio.sleep(3)
    container_ip, nic = await _get_container_ip(container_name, bridge)

    logger.info(f"[AWS] {container_name}: {public_ip} -> {aws_private_ip} -> {container_ip}")

    # Host: remove stale rules, write the script, run it, enable it at boot
    old_ips = await _clear_aws_nat_rules(aws_private_ip, public_ip)
    for old_ip in old_ips - {container_ip}:
        await _purge_container_rules(old_ip)   # all ports / duplicates of the stale container IP

    unit = f"vpspanel-secondary-ip-{aws_private_ip.replace('.', '-')}"
    script_path = f"/usr/local/sbin/{unit}.sh"
    host_script = _fill(_HOST_SCRIPT, SEC_IP=aws_private_ip, PUB_IP=public_ip,
                        LXC_IP=container_ip, TABLE=AWS_ROUTE_TABLE,
                        BRIDGE=CONTAINER_BRIDGE, BRIDGE_NET=f"{CONTAINER_NAT_RANGE}.0/24")
    await _must_run(
        f"echo {_b64(host_script)} | base64 -d > {script_path} && chmod 700 {script_path}",
        "Writing host script",
    )
    await _must_run(f"bash {script_path}", "Host forwarding setup")

    unit_text = (
        "[Unit]\n"
        f"Description=VPS panel - forward {aws_private_ip} to {container_name}\n"
        "After=network-online.target\n"
        "Wants=network-online.target\n\n"
        "[Service]\n"
        "Type=oneshot\n"
        f"ExecStart=/bin/bash {script_path}\n"
        "RemainAfterExit=yes\n\n"
        "[Install]\n"
        "WantedBy=multi-user.target\n"
    )
    await _must_run(
        f"echo {_b64(unit_text)} | base64 -d > /etc/systemd/system/{unit}.service && "
        f"systemctl daemon-reload && systemctl enable {unit}.service",
        "Enabling boot service",
    )

    # Container: SSH server, root login, password
    password = root_password or "".join(
        secrets.choice(string.ascii_letters + string.digits) for _ in range(16)
    )
    guest_script = _fill(_GUEST_SCRIPT, GATEWAY=bridge.ip, NIC=nic,
                         CRED_B64=_b64(f"root:{password}\n"), PUB_IP=public_ip)
    await _must_run(
        f"lxc exec {container_name} -- bash -c "
        f"\"echo {_b64(guest_script)} | base64 -d | bash\" < /dev/null",
        "SSH setup inside the container",
    )
    await _must_run(
        f"timeout 5 bash -c '</dev/tcp/{container_ip}/22'",
        f"Host cannot reach SSH on {container_ip}",
    )

    await _ensure_guest_internet(container_name, node_id)

    # Does the outside world see the Elastic/public IP? (self-check, repairs
    # once). Non-AWS clouds (Azure in particular) can take noticeably longer
    # than AWS to start honoring a freshly-attached secondary private IP /
    # public IP mapping in their SDN, so a correct config can still fail a
    # too-impatient first check; give it a bit more room before giving up.
    ok, seen = await _verify_public_egress(container_name, node_id, public_ip, tries=3)
    if not ok and seen:
        logger.warning(f"[AWS] {container_name} leaves as {seen}, expected {public_ip}; re-applying host rules")
        await run_host_cmd(f"bash {script_path}")
        ok, seen = await _verify_public_egress(container_name, node_id, public_ip, tries=4)
    logger.info(f"[AWS] egress check {container_name}: expected {public_ip}, saw {seen or 'unknown (no curl in guest)'} -> {'OK' if ok else 'NOT CONFIRMED'}")
    if not ok and seen:
        raise RuntimeError(
            f"Public IP {public_ip} is not active on this VPS: outbound leaves as {seen}. "
            f"In AWS, {public_ip} is not attached to private IP {aws_private_ip}. "
            f"Fix the Elastic IP / private IP pair in AWS (or enter the correct private IP) and try again.")

    cred_file = f"{CREDENTIALS_DIR}/{container_name}.txt"
    cred_text = f"ssh root@{public_ip}\npassword: {password}\n"
    await _must_run(
        f"umask 077 && mkdir -p {CREDENTIALS_DIR} && "
        f"echo {_b64(cred_text)} | base64 -d > {cred_file}",
        "Saving credentials",
    )
    await dedupe_iptables()   # no duplicate rules after (re)attach / reinstall
    logger.info(f"[AWS] Done. ssh root@{public_ip} (password saved in {cred_file})")
    return {"username": "root", "password": password, "public_ip": public_ip,
            "aws_private_ip": aws_private_ip, "container_ip": container_ip,
            "egress_ip": seen, "egress_ok": ok}


# ─────────────────────────────────────────────────────────────────────────────
# v11 routed-IP hygiene helpers (no leftover / duplicate rules on attach,
# detach, reinstall; port-lock that really matches in FORWARD)
# ─────────────────────────────────────────────────────────────────────────────

async def _container_ip_for_public(public_ip: str):
    """Container IP that a public/secondary IP is DNAT'd to (None if direct-routed).
    In FORWARD the packet's destination is this container IP, NOT the public IP."""
    try:
        public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    except Exception:
        return None
    try:
        stdout, _, _ = await run_host_cmd("iptables -t nat -S PREROUTING 2>/dev/null")
    except Exception:
        return None
    for line in (stdout or "").splitlines():
        parts = line.split()
        opts = dict(zip(parts, parts[1:]))
        if opts.get("-d", "").split("/")[0] == public_ip and "--to-destination" in opts:
            return opts["--to-destination"].split(":")[0]
    return None


async def _purge_container_rules(ct_ip: str):
    """Delete EVERY FORWARD rule (any ports/protocols, any duplicates) that has this
    container IP as source or destination, plus its policy-routing rules."""
    try:
        ct_ip = str(ipaddress.IPv4Address(str(ct_ip).strip()))
    except Exception:
        return
    pat = ct_ip.replace(".", r"\.")
    await run_host_cmd(
        f"iptables -S FORWARD 2>/dev/null | grep -E -- '(-s|-d) {pat}/32( |$)' | "
        f"sed 's/^-A/-D/' | while read -r r; do iptables $r 2>/dev/null; done; "
        f"for i in 1 2 3 4 5 6; do ip rule del from {ct_ip} 2>/dev/null || break; done; true", 30)


async def dedupe_iptables():
    """Collapse exact duplicate '-A' rules in filter/nat/mangle (keeps first one, keeps order).
    Only rewrites a table if it really contains duplicates. Best-effort, never raises."""
    try:
        await run_host_cmd(
            "T=$(mktemp -d); for t in filter nat mangle; do "
            "iptables-save -t $t > $T/$t.in 2>/dev/null || continue; "
            "awk '/^\\*/{delete seen} /^-A/{if(seen[$0]++)next} {print}' $T/$t.in > $T/$t.out; "
            "if ! cmp -s $T/$t.in $T/$t.out; then iptables-restore < $T/$t.out && echo \"[DEDUPE] cleaned $t\"; fi; "
            "done; rm -rf $T; "
            "command -v netfilter-persistent >/dev/null 2>&1 && netfilter-persistent save >/dev/null 2>&1; true", 60)
    except Exception as e:
        logger.debug(f"dedupe_iptables skipped: {e}")


async def lock_daemon_port_to_ips(public_ip: str, port: int, allowed_ips: list):
    """
    Restrict one TCP port of a routed/AWS public IP to a fixed list of source
    IPs, at the HOST, in the FORWARD chain.

    This has to be FORWARD, not INPUT: once a routed/AWS public IP is
    DNAT'd to a container, the packet's destination is the container's own
    address by the time the routing decision is made, so it never reaches
    the host's own INPUT chain at all -- only FORWARD sees it. A rule added
    to INPUT (e.g. by running `iptables -I INPUT ...` on the panel host
    itself) silently does nothing for this traffic.

    Typical use: a VPS's Pterodactyl Wings daemon API (commonly port 8080)
    gets constantly probed by internet scanners/bots once its public IP is
    reachable (Wings itself has no IP allowlist of its own), showing up as
    repeated 401s in `wings.log` for IPs that are not the admin. This locks
    that port down to only the admin's own IP(s) -- SFTP (2022) and any
    game-server ports stay untouched, only the one port+IP combination given
    here is restricted.

    Safe to re-run (clears any previous lock for this exact IP+port first,
    so re-running with a shorter or longer allow-list just replaces it).
    Persisted with netfilter-persistent so it survives a host reboot.
    """
    public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    port = int(port)
    allowed = sorted({str(ipaddress.IPv4Address(ip.strip()))
                      for ip in allowed_ips if ip and ip.strip()})
    if not allowed:
        raise ValueError("At least one allowed IP is required")

    await unlock_daemon_port(public_ip, port)  # clear any earlier lock on this IP+port first

    # AWS/NAT mode: FORWARD sees the CONTAINER IP (post-DNAT). Direct-routed: the public IP.
    target = await _container_ip_for_public(public_ip) or public_ip

    for ip in allowed:
        await run_host_cmd(
            f"iptables -C FORWARD -s {ip} -d {target} -p tcp --dport {port} -j ACCEPT 2>/dev/null || "
            f"iptables -I FORWARD 1 -s {ip} -d {target} -p tcp --dport {port} -j ACCEPT", 15)
    # DROP everyone else on this exact IP+port. The ACCEPTs above were
    # inserted at the TOP of FORWARD (-I); this DROP is appended at the
    # BOTTOM (-A) -- so whatever else is in FORWARD, the ACCEPTs are always
    # evaluated before this DROP, which is what makes the allow-list work.
    await run_host_cmd(
        f"iptables -C FORWARD -d {target} -p tcp --dport {port} -j DROP 2>/dev/null || "
        f"iptables -A FORWARD -d {target} -p tcp --dport {port} -j DROP", 15)
    await run_host_cmd(
        "command -v netfilter-persistent >/dev/null 2>&1 && netfilter-persistent save >/dev/null 2>&1; true", 30)
    logger.info(f"[PORT-LOCK] {public_ip}:{port} (FORWARD dst {target}) restricted to {', '.join(allowed)}")


async def unlock_daemon_port(public_ip: str, port: int = None):
    """
    Remove lock_daemon_port_to_ips() rules for this public IP. With `port`
    omitted, clears locks for ALL ports on this IP -- call this (with no
    port) whenever a routed IP is removed from a VPS, so a *future* tenant
    who is later assigned this same public IP never silently inherits the
    previous tenant's port-lock rules. Best-effort: never raises.
    """
    try:
        public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    except Exception:
        return
    targets = {public_ip}
    ct = await _container_ip_for_public(public_ip)
    if ct:
        targets.add(ct)
    for t in sorted(targets):
        if port:
            # only OUR lock rules (DROP + per-source ACCEPT); never the plain per-port ACCEPT
            sel = f" | grep -- '--dport {int(port)} ' | grep -E -- '-j DROP| -s '"
        else:
            sel = "" if t == public_ip else " | grep -E -- '-j DROP| -s '"
        await run_host_cmd(
            f"iptables -S FORWARD 2>/dev/null | grep -- '-d {t}/32 '{sel} | "
            f"sed 's/^-A/-D/' | while read -r r; do iptables $r 2>/dev/null; done; true", 20)
    await run_host_cmd(
        "command -v netfilter-persistent >/dev/null 2>&1 && netfilter-persistent save >/dev/null 2>&1; true", 30)


async def _kill_ip_connections(*ips):
    """Cut every open connection of an IP right now: drop its host route / proxy-ARP
    entry and flush its conntrack entries (otherwise established SSH/TCP sessions
    keep working for a long time after the rule is removed)."""
    for ip in {i for i in ips if i}:
        await run_host_cmd(
            f"ip route del {ip}/32 2>/dev/null; ip neigh del proxy {ip} dev {get_host_default_interface()} 2>/dev/null; "
            f"if command -v conntrack >/dev/null 2>&1; then "
            f"conntrack -D -s {ip} 2>/dev/null; conntrack -D -d {ip} 2>/dev/null; "
            f"conntrack -D --reply-src {ip} 2>/dev/null; conntrack -D --reply-dst {ip} 2>/dev/null; fi; "
            f"ip route flush cache 2>/dev/null; true", 30)


async def remove_routed_ip_aws(container_name: str, public_ip: str,
                                aws_private_ip: str, node_id: int):
    """Remove the forwarding for this IP. The container's network is left alone."""
    public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
    aws_private_ip = str(ipaddress.IPv4Address(aws_private_ip.strip()))
    logger.info(f"[AWS] Removing {public_ip} from {container_name}")
    await unlock_daemon_port(public_ip)  # drop any lock_daemon_port_to_ips() rules for it

    unit = f"vpspanel-secondary-ip-{aws_private_ip.replace('.', '-')}"
    await run_host_cmd(
        f"iptables -t nat -S 2>/dev/null | grep -E -- '{aws_private_ip}|{public_ip}' | "
        f"sed 's/^-A/-D/' | while read -r r; do iptables -t nat $r 2>/dev/null; done; true", 30)
    await _kill_ip_connections(public_ip, aws_private_ip)
    await run_host_cmd(
        f"nft delete table ip hvm_aws_{aws_private_ip.replace('.', '_')} 2>/dev/null; true", 15)
    await run_host_cmd(
        f"systemctl disable {unit}.service 2>/dev/null; "
        f"rm -f /etc/systemd/system/{unit}.service /usr/local/sbin/{unit}.sh; "
        f"systemctl daemon-reload"
    )

    ct_ips = set(await _clear_aws_nat_rules(aws_private_ip, public_ip))
    # NAT rules may already be gone (manual flush, reboot): fall back to the live container IP
    if not ct_ips:
        try:
            _br = await _get_bridge_interface()
            _cip, _ = await _get_container_ip(container_name, _br)
            if _cip:
                ct_ips.add(_cip)
        except Exception:
            pass
    for ip in ct_ips:
        await _purge_container_rules(ip)
        await run_host_cmd(f"ip rule del from {ip} lookup {AWS_ROUTE_TABLE} 2>/dev/null; true")

    # /32 only, so the host's primary address can never be removed here
    await run_host_cmd(
        f"ip rule del from {aws_private_ip} lookup {AWS_ROUTE_TABLE} 2>/dev/null; "
        f"ip addr del {aws_private_ip}/32 dev {get_host_default_interface()} 2>/dev/null; "
        f"command -v netfilter-persistent >/dev/null && netfilter-persistent save "
        f">/dev/null 2>&1; true"
    )
    await dedupe_iptables()


# ─────────────────────────────────────────────────────────────────────────────
# Public entry points (dispatch based on ip_type)
# ─────────────────────────────────────────────────────────────────────────────

async def _instance_is_vm(container_name: str, node_id: int) -> bool:
    """Ask LXD whether this instance is a virtual-machine (so callers never have
    to remember to pass is_vm=True)."""
    try:
        raw = await execute_lxc(container_name, f"query /1.0/instances/{container_name}",
                                node_id=node_id, operation_type="config", timeout=15)
        data = json.loads(raw) if isinstance(raw, str) and raw.strip() else {}
        return data.get('type') == 'virtual-machine'
    except Exception as e:
        logger.debug(f"_instance_is_vm({container_name}) lookup failed: {e}")
        return False


def _stable_mac(seed: str) -> str:
    """Deterministic LXD-style MAC (00:16:3e:xx:xx:xx) so the guest NIC can be
    found by MAC — VM NIC names (enp5s0...) are not the `name=` given to LXD."""
    h = hashlib.sha1(seed.encode()).digest()
    return "00:16:3e:%02x:%02x:%02x" % (h[0], h[1], h[2])


# Finds the guest interface that owns a MAC (works for VMs and containers)
def _iface_by_mac_sh(mac: str, fallback: str = "eth1") -> str:
    return ('IF=$(for i in /sys/class/net/*; do '
            f'[ "$(cat $i/address 2>/dev/null)" = "{mac}" ] && basename $i; done | head -1); '
            f'IF=${{IF:-{fallback}}}; ')


async def _wait_guest_nic(container_name: str, node_id: int, mac: str, timeout: int = 20) -> bool:
    end = time.time() + timeout
    while time.time() < end:
        try:
            out = await execute_lxc(
                container_name,
                f"exec {container_name} -- bash -c "
                f"{shlex.quote(f'grep -il {mac} /sys/class/net/*/address 2>/dev/null | head -1')}",
                node_id=node_id, operation_type="config", timeout=15)
            if isinstance(out, str) and out.strip():
                return True
        except Exception:
            pass
        await asyncio.sleep(2)
    return False


async def _persist_vm_public_ip(container_name: str, node_id: int, public_ip: str, mac: str):
    """Keep the public IP + default route inside the guest across reboots AND reinstalls.

    - hvm-pubip.service runs BEFORE docker/containerd/wings, so Pterodactyl Wings
      (and any Docker port binding to the public IP) never starts without it.
    - hvm-pubip.timer re-applies it every 30s if eth1 / the address / the route /
      the /etc/hosts line ever disappears (cloud-init, netplan, NetworkManager...).
    The script is idempotent and only touches things that are actually missing.
    """
    script = ("#!/bin/bash\n"
              "# HVM: keep the public IPv4 attached (idempotent, safe to run often)\n"
              + _iface_by_mac_sh(mac) +
              "\n"
              # wait (up to 30s) for the NIC to show up after a boot / hot-plug
              "for _ in $(seq 1 30); do [ -e /sys/class/net/$IF ] && break; sleep 1; "
              + _iface_by_mac_sh(mac).replace("IF=$(", "IF=$(", 1) + "done\n"
              "[ -e /sys/class/net/$IF ] || exit 0\n"
              "ip link set $IF up 2>/dev/null\n"
              f"ip -4 addr show dev $IF | grep -qw {public_ip} || ip addr replace {public_ip}/32 dev $IF\n"
              "ip route replace 169.254.0.1 dev $IF 2>/dev/null\n"
              "ip route show default | grep -q '169.254.0.1' || "
              "ip route replace default via 169.254.0.1 dev $IF onlink metric 10\n"
              # hostname -> public IP (Wings and others resolve their own IP this way)
              "H=$(hostname 2>/dev/null || echo localhost)\n"
              f"grep -qE \"^{public_ip}[[:space:]]+$H\\$\" /etc/hosts 2>/dev/null || "
              "{ sed -i \"/[[:space:]]$H\\$/d\" /etc/hosts 2>/dev/null; "
              f"printf '%s\\t%s\\n' {public_ip} \"$H\" >> /etc/hosts; }}\n"
              "exit 0\n")
    await _install_pubip_units(container_name, node_id, script)


# FIX: Docker/Wings runs INSIDE the LXC container's own (nested) network
# namespace. net.ipv4.ip_forward and the bridge-netfilter sysctls that
# `apply_lxc_config()` sets up on the HOST (see "echo 1 > ...ip_forward"
# around configure_routed_ip) never reach that inner namespace -- every
# namespace has its own copy of these knobs. Without ip_forward=1 *inside
# the guest*, Docker's own bridge (docker0) can't forward traffic to/from
# eth0/eth1 at all; without bridge-nf-call-iptables=1, Docker's iptables
# NAT rules for its own containers are silently skipped. Either one alone
# is enough to make Wings-managed containers unreachable, and on some
# Docker versions dockerd logs errors/refuses to come up cleanly without
# ip_forward -- which is exactly the "Wings looks dead / `wings version`
# shows nothing" symptom, and it hits BOTH the eth0 (NAT/behind-NAT) path
# and the eth1 (direct-routed) path equally, since both funnel through
# _install_pubip_units(). Setting it here, inside the same oneshot unit
# that already runs Before=...wings.service (and is re-applied by the 30s
# watchdog timer), fixes both paths in one place.
_DOCKER_NET_FIX = (
    "sysctl -w net.ipv4.ip_forward=1 >/dev/null 2>&1 || true\n"
    "sysctl -w net.bridge.bridge-nf-call-iptables=1 >/dev/null 2>&1 || true\n"
    "sysctl -w net.bridge.bridge-nf-call-ip6tables=1 >/dev/null 2>&1 || true\n"
    "mkdir -p /etc/sysctl.d 2>/dev/null\n"
    "printf 'net.ipv4.ip_forward=1\\nnet.bridge.bridge-nf-call-iptables=1\\n"
    "net.bridge.bridge-nf-call-ip6tables=1\\n' > /etc/sysctl.d/99-hvm-docker.conf 2>/dev/null\n"
)


async def _install_pubip_units(container_name: str, node_id: int, script: str):
    """Install hvm-pubip.sh + service (before Docker/Wings) + 30s watchdog timer."""
    if script.startswith("#!/bin/bash\n"):
        script = "#!/bin/bash\n" + _DOCKER_NET_FIX + script[len("#!/bin/bash\n"):]
    unit = ("[Unit]\nDescription=HVM public IPv4\n"
            "After=network.target\nWants=network.target\n"
            "Before=network-online.target docker.service containerd.service wings.service\n\n"
            "[Service]\nType=oneshot\n"
            "ExecStart=/usr/local/bin/hvm-pubip.sh\nRemainAfterExit=yes\n\n"
            "[Install]\nWantedBy=multi-user.target\n")
    refresh_unit = ("[Unit]\nDescription=HVM public IPv4 re-attach\n\n"
                    "[Service]\nType=oneshot\nExecStart=/usr/local/bin/hvm-pubip.sh\n")
    timer = ("[Unit]\nDescription=HVM public IPv4 watchdog\n\n"
             "[Timer]\nOnBootSec=20\nOnUnitActiveSec=30\nAccuracySec=5\n"
             "Unit=hvm-pubip-refresh.service\n\n"
             "[Install]\nWantedBy=timers.target\n")
    def put(path, text, mode):
        b64 = base64.b64encode(text.encode()).decode()
        return (f"exec {container_name} -- bash -c "
                f"{shlex.quote(f'echo {b64} | base64 -d > {path} && chmod {mode} {path}')}")
    await execute_lxc(container_name, put("/usr/local/bin/hvm-pubip.sh", script, "755"),
                      node_id=node_id, operation_type="config")
    await execute_lxc(container_name, put("/etc/systemd/system/hvm-pubip.service", unit, "644"),
                      node_id=node_id, operation_type="config")
    await execute_lxc(container_name, put("/etc/systemd/system/hvm-pubip-refresh.service", refresh_unit, "644"),
                      node_id=node_id, operation_type="config")
    await execute_lxc(container_name, put("/etc/systemd/system/hvm-pubip.timer", timer, "644"),
                      node_id=node_id, operation_type="config")
    await execute_lxc(container_name,
                      f"exec {container_name} -- bash -c "
                      f"{shlex.quote('systemctl daemon-reload && systemctl enable hvm-pubip.service && systemctl enable --now hvm-pubip.timer')}",
                      node_id=node_id, operation_type="config")


async def _ensure_public_ip_attached(container_name: str, node_id: int, public_ip: str,
                                     tries: int = 3) -> bool:
    """After install/reinstall: confirm the public IP really sits on a guest interface;
    if not, run the persistent re-attach script (and re-check)."""
    for _ in range(tries):
        try:
            out = await execute_lxc(
                container_name,
                f"exec {container_name} -- bash -c "
                f"{shlex.quote(f'(/usr/local/bin/hvm-pubip.sh || /usr/local/sbin/lxc-ssh-forward.sh) 2>/dev/null; ip -4 -o addr show | grep -w {public_ip} | head -1')}",
                node_id=node_id, operation_type="config", timeout=60)
            if isinstance(out, str) and public_ip in out:
                return True
        except Exception as e:
            logger.warning(f"[IP] attach check failed for {container_name}: {e}")
        await asyncio.sleep(4)
    return False


async def _verify_public_egress(container_name: str, node_id: int, expected_ip: str, tries: int = 3):
    """What does the outside world see for this VPS? (the `curl ifconfig.me` check).
    Returns (matches, seen_ip). seen_ip is '' when curl/wget is missing in the guest."""
    cmd = ("(curl -4 -fsS --max-time 8 https://ifconfig.me || "
           "curl -4 -fsS --max-time 8 https://api.ipify.org || "
           "wget -4 -qO- -T 8 https://ifconfig.me) 2>/dev/null")
    seen = ''
    for _ in range(tries):
        try:
            out = await execute_lxc(container_name,
                                    f"exec {container_name} -- sh -c {shlex.quote(cmd)}",
                                    node_id=node_id, operation_type="config", timeout=45)
            lines = (out or '').strip().splitlines() if isinstance(out, str) else []
            seen = lines[-1].strip() if lines else ''
        except Exception:
            seen = ''
        if seen == expected_ip:
            return True, seen
        if not seen:
            break                       # no curl/wget (or no internet yet): cannot tell
        await asyncio.sleep(4)
    return False, seen


_GUEST_NET_FIX = r"""
# --- HVM: make apt/curl work (IPv4-only, working DNS, sane MTU) ---
mkdir -p /etc/apt/apt.conf.d
printf 'Acquire::ForceIPv4 "true";\nAcquire::http::Timeout "20";\nAcquire::https::Timeout "20";\n' > /etc/apt/apt.conf.d/99hvm-ipv4 2>/dev/null
grep -qs '^precedence ::ffff:0:0/96' /etc/gai.conf || echo 'precedence ::ffff:0:0/96  100' >> /etc/gai.conf 2>/dev/null
printf 'net.ipv6.conf.all.disable_ipv6=1\nnet.ipv6.conf.default.disable_ipv6=1\n' > /etc/sysctl.d/99-hvm-noipv6.conf 2>/dev/null
sysctl -qp /etc/sysctl.d/99-hvm-noipv6.conf >/dev/null 2>&1 || true
for d in $(ls /sys/class/net 2>/dev/null | grep -v '^lo$'); do ip link set dev $d mtu 1400 2>/dev/null || true; done
if [ -d /etc/systemd/resolved.conf.d ] || command -v resolvectl >/dev/null 2>&1; then
    mkdir -p /etc/systemd/resolved.conf.d
    printf '[Resolve]\nDNS=8.8.8.8 1.1.1.1\nFallbackDNS=9.9.9.9 8.8.4.4\n' > /etc/systemd/resolved.conf.d/99-hvm.conf
    systemctl restart systemd-resolved >/dev/null 2>&1 || true
fi
if [ -L /etc/resolv.conf ] && ! getent hosts archive.ubuntu.com >/dev/null 2>&1; then
    rm -f /etc/resolv.conf
fi
if ! getent hosts archive.ubuntu.com >/dev/null 2>&1 && [ ! -L /etc/resolv.conf ]; then
    printf 'nameserver 8.8.8.8\nnameserver 1.1.1.1\n' > /etc/resolv.conf
fi
# keep the name servers permanently (DHCP / netplan / NetworkManager must not override them)
mkdir -p /etc/systemd/networkd.conf.d && printf '[DHCPv4]\nUseDNS=no\n[DHCPv6]\nUseDNS=no\n' > /etc/systemd/networkd.conf.d/99-hvm-dns.conf 2>/dev/null
mkdir -p /etc/NetworkManager/conf.d && printf '[main]\ndns=none\n' > /etc/NetworkManager/conf.d/99-hvm-dns.conf 2>/dev/null
[ -f /etc/dhcp/dhclient.conf ] && ! grep -qs 'hvm-dns' /etc/dhcp/dhclient.conf && printf '# hvm-dns\nsupersede domain-name-servers 8.8.8.8, 1.1.1.1;\n' >> /etc/dhcp/dhclient.conf
if [ ! -d /run/systemd/resolve ] || ! systemctl is-active --quiet systemd-resolved 2>/dev/null; then
    chattr -i /etc/resolv.conf 2>/dev/null
    [ -L /etc/resolv.conf ] && rm -f /etc/resolv.conf
    printf 'nameserver 8.8.8.8\nnameserver 1.1.1.1\n' > /etc/resolv.conf
    chattr +i /etc/resolv.conf 2>/dev/null || true
fi
P=$(ping -4 -c1 -W3 8.8.8.8 >/dev/null 2>&1 && echo ok || echo FAIL)
D=$(getent ahostsv4 archive.ubuntu.com >/dev/null 2>&1 && echo ok || echo FAIL)
H=$( (curl -4 -fsS -m 10 -o /dev/null http://deb.debian.org 2>/dev/null || wget -4 -q -T 10 -O /dev/null http://deb.debian.org 2>/dev/null) && echo ok || echo FAIL)
echo "[NET-CHECK] ping=$P dns=$D http=$H"
"""


async def _ensure_guest_internet(container_name: str, node_id: int):
    """Fix the usual reasons for `apt update` hanging at '0% [Working]' inside a VPS
    that got a routed IPv4, and log a [NET-CHECK] line with the result."""
    try:
        out = await execute_lxc(container_name,
                                f"exec {container_name} -- sh -c {shlex.quote(_GUEST_NET_FIX)}",
                                node_id=node_id, operation_type="config", timeout=90)
        logger.info(f"[NET-CHECK] {container_name}: {(out or '').strip()[-200:] if isinstance(out, str) else out}")
    except Exception as e:
        logger.warning(f"[NET-CHECK] {container_name} fix failed: {e}")



async def _finish_routed_guest(container_name: str, node_id: int, public_ip: str, mac: str):
    """Inside the guest: IPv4 on eth1 and make eth1 the DEFAULT route, so the VPS goes
    out with this IP (same for LXC, shared-kernel KVM and real VMs). Persists on reboot."""
    inner = (_iface_by_mac_sh(mac) +
             "ip link set $IF up; "
             f"ip addr replace {public_ip}/32 dev $IF; "
             "ip route replace 169.254.0.1 dev $IF; "
             "ip route replace default via 169.254.0.1 dev $IF onlink metric 10; "
             # Same hostname-based self-IP fix as the AWS/Azure/Oracle guest
             # script, for daemons that resolve their own hostname instead of
             # asking the kernel for a route (Pterodactyl Wings and others).
             "H=$(hostname 2>/dev/null || echo localhost); "
             f"sed -i \"/[[:space:]]$H\\$/d\" /etc/hosts 2>/dev/null || true; "
             f"printf '%s\\t%s\\n' {public_ip} \"$H\" >> /etc/hosts")
    await execute_lxc(container_name,
                      f"exec {container_name} -- bash -c {shlex.quote(inner)}",
                      node_id=node_id, operation_type="config")
    try:
        await _persist_vm_public_ip(container_name, node_id, public_ip, mac)
    except Exception as e:
        logger.warning(f"[IP] persist failed (IP works until reboot): {e}")
    await _ensure_guest_internet(container_name, node_id)


async def _configure_vm_public_ip(container_name: str, public_ip: str,
                                  node_id: int, host_iface: str):
    """Non-AWS public IPv4 for a KVM VM (routed NIC, configured inside the guest)."""
    mac = _stable_mac(f"{container_name}:{public_ip}")
    agent_ready = await wait_for_lxd_agent(container_name, node_id, timeout=180)
    if not agent_ready:
        raise RuntimeError(f"LXD agent did not become ready inside VM {container_name}.")

    for cmd in [
        f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/proxy_arp",
        f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/forwarding",
        "echo 1 > /proc/sys/net/ipv4/ip_forward",
        f"ip neigh replace proxy {public_ip} dev {host_iface} 2>/dev/null || true",
        f"ip route replace {public_ip}/32 dev {host_iface} 2>/dev/null || true",
    ]:
        await run_host_cmd(cmd)

    add = (f"config device add {container_name} pubip nic nictype=routed "
           f"parent={host_iface} ipv4.address={public_ip} name=eth1 hwaddr={mac}")
    if not await _device_has_ip(container_name, node_id, public_ip):
        try:
            await execute_lxc(container_name, add, node_id=node_id, operation_type="config")
        except Exception as e:
            if "already exists" not in str(e).lower():
                raise
            await execute_lxc(container_name, f"config device remove {container_name} pubip",
                              node_id=node_id, operation_type="config")
            await asyncio.sleep(2)
            await execute_lxc(container_name, add, node_id=node_id, operation_type="config")

    # NIC hot-plug is not available everywhere: restart the VM if it did not appear
    if not await _wait_guest_nic(container_name, node_id, mac, timeout=12):
        logger.info(f"[VM-IP] NIC {mac} not hot-plugged, restarting {container_name}")
        await execute_lxc(container_name, f"restart {container_name}",
                          node_id=node_id, operation_type="start")
        if not await wait_for_lxd_agent(container_name, node_id, timeout=180):
            raise RuntimeError(f"VM {container_name} did not come back after restart")
        if not await _wait_guest_nic(container_name, node_id, mac, timeout=30):
            raise RuntimeError(f"The public IP network card did not appear inside {container_name}")

    await _finish_routed_guest(container_name, node_id, public_ip, mac)
    ok, seen = await _verify_public_egress(container_name, node_id, public_ip, tries=2)
    logger.info(f"[VM] egress check {container_name}: expected {public_ip}, saw "
                f"{seen or 'unknown'} -> {'OK' if ok else 'NOT CONFIRMED'}")




def _running_in_container() -> bool:
    """True when this panel process itself runs inside an LXC/Docker/etc. container."""
    try:
        if os.path.exists('/run/.containerenv') or os.path.exists('/.dockerenv'):
            return True
        if os.path.exists('/run/systemd/container'):
            return bool((open('/run/systemd/container').read() or '').strip())
        env = open('/proc/1/environ', 'rb').read().split(b'\0')
        if any(e.startswith(b'container=') for e in env):
            return True
    except Exception:
        pass
    try:
        r = subprocess.run(['systemd-detect-virt', '-c'], capture_output=True, text=True, timeout=5)
        return r.returncode == 0 and (r.stdout or '').strip() not in ('', 'none')
    except Exception:
        return False


async def _device_has_ip(container_name: str, node_id: int, public_ip: str) -> bool:
    """True if the instance already has the routed 'pubip' NIC for exactly this IP."""
    try:
        out = await execute_lxc(container_name,
                                f"config device get {container_name} pubip ipv4.address",
                                node_id=node_id, operation_type="config", timeout=20)
        return isinstance(out, str) and out.strip() == public_ip
    except Exception:
        return False


async def preadd_public_nic(container_name: str, node_id: int, public_ip: str,
                            is_vm: bool = False, aws_private_ip: str = None) -> bool:
    """Direct-routed IPs only: add the public NIC while the instance is still STOPPED, so
    it boots with eth1 already there. No NIC hot-plug (which fails on i440FX / custom BIOS
    VMs and made Wings lose the IP) and no extra restart -> faster install/reinstall."""
    try:
        if aws_private_ip or is_behind_nat():
            return False
        public_ip = str(ipaddress.IPv4Address(public_ip.strip()))
        if public_ip == get_host_primary_ip():
            return False
        _on_aws, detected = await _aws_lookup(public_ip)
        if detected:
            return False
        host_iface = get_host_default_interface()
        mac = _stable_mac(f"{container_name}:{public_ip}")
        for cmd in (f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/proxy_arp",
                    f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/forwarding",
                    "echo 1 > /proc/sys/net/ipv4/ip_forward",
                    f"ip neigh replace proxy {public_ip} dev {host_iface} 2>/dev/null || true",
                    f"ip route replace {public_ip}/32 dev {host_iface} 2>/dev/null || true"):
            await run_host_cmd(cmd)
        if await _device_has_ip(container_name, node_id, public_ip):
            return True
        try:
            await execute_lxc(container_name, f"config device remove {container_name} pubip",
                              node_id=node_id, operation_type="config")
        except Exception:
            pass
        await execute_lxc(container_name,
                          f"config device add {container_name} pubip nic nictype=routed "
                          f"parent={host_iface} ipv4.address={public_ip} name=eth1 hwaddr={mac}",
                          node_id=node_id, operation_type="config")
        return True
    except Exception as e:
        logger.warning(f"[IP] pre-boot NIC add skipped for {container_name}: {e}")
        return False


async def configure_routed_ip(container_name: str, public_ip: str,
                               node_id: int, is_vm: bool = False,
                               aws_private_ip: str = None,
                               root_password: str = None):
    """
    Main entry point.

    If `aws_private_ip` is provided  → AWS secondary-private-IP + DNAT/SNAT method
    If `aws_private_ip` is not given → original is_behind_nat() / direct-routed logic

    Call from your Flask route like this:

        if ip_type == 'aws':
            await configure_routed_ip(
                container_name, ip_address, node_id,
                is_vm=vps.is_vm, aws_private_ip=private_ip,
            )
        else:
            await configure_routed_ip(
                container_name, ip_address, node_id, is_vm=vps.is_vm,
            )
    """
    _hn = _HOST_NODE.get()
    if (_hn is None or _hn.get('is_local')) and _running_in_container():
        logger.warning(
            "[IP] The panel runs inside a container (nested setup). Routed IPv4 only works if the "
            "outer server forwards the public IP traffic to this container and the container may use "
            "iptables/ip rule (security.nesting / privileged). If it does not work, set the rules on the "
            "outer server or add it as a Node.")
    host_iface = get_host_default_interface()
    if not is_vm:
        is_vm = await _instance_is_vm(container_name, node_id)

    logger.info(
        f"configure_routed_ip: container={container_name} public_ip={public_ip} "
        f"aws_private_ip={aws_private_ip} iface={host_iface} is_vm={is_vm}"
    )

    # The panel may not pass the private IP, so ask AWS for it. Skip this on
    # Azure/Oracle (and anywhere the panel already supplied the secondary
    # private IP): the AWS IMDSv2 endpoint simply isn't there on those hosts,
    # so every call used to spend up to ~30s (1 PUT + N GETs, 3s timeout
    # each, over SSH to the node) hitting it and failing before falling
    # through to the real logic below — pure added latency/log noise on
    # every IP attach/change on non-AWS cloud providers.
    on_aws, detected = (False, None) if aws_private_ip else await _aws_lookup(public_ip)
    if detected:
        if aws_private_ip and aws_private_ip.strip() != detected:
            logger.warning(f"[AWS] Panel sent {aws_private_ip}, but AWS reports "
                           f"{detected} for {public_ip}. Using the panel's value.")
        else:
            aws_private_ip = detected
            logger.info(f"[AWS] {public_ip} is associated with {detected}")
    elif on_aws and not aws_private_ip:
        # Not an Elastic IP of this server: treat it as a normal (direct) routed IPv4.
        logger.info(f"[IP] {public_ip} is not an AWS Elastic IP of this server -> direct routed mode")

    # Safety: forwarding the host's primary IP would cut off SSH and the panel
    if (aws_private_ip or public_ip).strip() == get_host_primary_ip():
        raise ValueError(
            f"{aws_private_ip or public_ip} is the host's primary IP. Use a "
            f"separate secondary private IP for each container."
        )

    # ── AWS mode: secondary private IP provided by the frontend ──────────────
    if aws_private_ip:
        try:
            return await configure_routed_ip_aws(
                container_name, public_ip, aws_private_ip, node_id,
                is_vm=is_vm, root_password=root_password,
            )
        except Exception as e:
            logger.error(
                f"AWS IP setup failed ({container_name}, "
                f"public={public_ip}, private={aws_private_ip}): {e}"
            )
            try:  # best-effort cleanup that keeps the original error
                await remove_routed_ip_aws(
                    container_name, public_ip, aws_private_ip, node_id)
            except Exception as ce:
                logger.warning(f"[AWS] Cleanup failed: {ce}")
            raise

    # ── Non-AWS (original logic unchanged) ───────────────────────────────────
    behind_nat = is_behind_nat()
    try:
        if behind_nat:
            # The host itself is behind some generic NAT / floating IP (not AWS,
            # another provider) — in this case public_ip itself acts as match_ip
            # because there is no secondary-private-IP translation here.
            container_private_ip = await _get_container_private_ip(container_name, node_id, public_ip)
            bridge_gateway = f"{_nat_range()}.1"

            if is_vm:
                agent_ready = await wait_for_lxd_agent(container_name, node_id, timeout=180)
                if not agent_ready:
                    raise RuntimeError(
                        f"LXD agent did not become ready inside VM {container_name}."
                    )
            else:
                await wait_for_container_ready(container_name, node_id, timeout=60)

            try:
                await execute_lxc(container_name,
                    f"config device remove {container_name} eth0",
                    node_id=node_id, operation_type="config")
            except Exception:
                pass

            nat_mac = _stable_mac(f"{container_name}:nat:{container_private_ip}")
            await execute_lxc(container_name,
                f"config device add {container_name} eth0 nic "
                f"nictype=bridged parent={CONTAINER_BRIDGE} "
                f"ipv4.address={container_private_ip} name=eth0 hwaddr={nat_mac}",
                node_id=node_id, operation_type="config")

            await _setup_nat_iptables(public_ip, container_private_ip, host_iface)
            await asyncio.sleep(6 if is_vm else 3)
            if is_vm:   # eth0 hot-replace needs the guest to see the new MAC
                await _wait_guest_nic(container_name, node_id, nat_mac, timeout=15)

            _if = _iface_by_mac_sh(nat_mac, "eth0")
            inner_cmds = [
                "ip link set $IF up 2>/dev/null || true",
                "ip addr flush dev $IF 2>/dev/null || true",
                f"ip addr add {container_private_ip}/24 dev $IF 2>/dev/null || true",
                f"ip addr add {public_ip}/32 dev $IF label $IF:pub 2>/dev/null || true",
                "ip route del default 2>/dev/null || true",
                f"ip route add default via {bridge_gateway} dev $IF 2>/dev/null || true",
                "echo 'nameserver 8.8.8.8' > /etc/resolv.conf",
                "echo 'nameserver 1.1.1.1' >> /etc/resolv.conf",
            ]
            for cmd in inner_cmds:
                try:
                    await execute_lxc(container_name,
                        f"exec {container_name} -- bash -c {shlex.quote(_if + cmd)}",
                        node_id=node_id, operation_type="config")
                except Exception as err:
                    logger.warning(f"[NAT] Inner cmd failed (non-fatal): {err}")

            await _persist_ip_config_nat(
                container_name, container_private_ip, public_ip, bridge_gateway, node_id
            )

        elif is_vm:
            await _configure_vm_public_ip(container_name, public_ip, node_id, host_iface)

        else:
            lxc_mac = _stable_mac(f"{container_name}:{public_ip}")
            pre_ok = await _device_has_ip(container_name, node_id, public_ip)
            if not pre_ok:
                try:
                    await execute_lxc(container_name,
                        f"config device add {container_name} pubip nic "
                        f"nictype=routed parent={host_iface} "
                        f"ipv4.address={public_ip} name=eth1 hwaddr={lxc_mac}",
                        node_id=node_id, operation_type="config")
                except Exception as e:
                    if "already exists" in str(e).lower():
                        try:
                            await execute_lxc(container_name,
                                f"config device remove {container_name} pubip",
                                node_id=node_id, operation_type="config")
                        except Exception:
                            pass
                        await execute_lxc(container_name,
                            f"config device add {container_name} pubip nic "
                            f"nictype=routed parent={host_iface} "
                            f"ipv4.address={public_ip} name=eth1 hwaddr={lxc_mac}",
                            node_id=node_id, operation_type="config")
                    else:
                        raise

            host_cmds = [
                f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/proxy_arp",
                f"echo 1 > /proc/sys/net/ipv4/conf/{host_iface}/forwarding",
                "echo 1 > /proc/sys/net/ipv4/ip_forward",
                f"ip neigh add proxy {public_ip} dev {host_iface} 2>/dev/null || true",
                f"ip route add {public_ip}/32 dev {host_iface} 2>/dev/null || true",
            ]
            for cmd in host_cmds:
                await run_host_cmd(cmd)

            # NIC added before first boot -> already present, no restart needed
            if not (pre_ok and await _wait_guest_nic(container_name, node_id, lxc_mac, timeout=10)):
                await execute_lxc(container_name,
                    f"restart {container_name}", node_id=node_id, operation_type="start")
                await wait_for_container_ready(container_name, node_id, timeout=60)

            # eth1 gets the IPv4 AND becomes the default route -> `curl ifconfig.me`
            # shows this IP (identical behaviour to VMs and AWS)
            await _finish_routed_guest(container_name, node_id, public_ip, lxc_mac)
            ok, seen = await _verify_public_egress(container_name, node_id, public_ip, tries=2)
            logger.info(f"[LXC] egress check {container_name}: expected {public_ip}, saw "
                        f"{seen or 'unknown'} -> {'OK' if ok else 'NOT CONFIRMED'}")

    except Exception as e:
        logger.error(f"Failed to configure IP {public_ip} for {container_name}: {e}")
        for device in ["pubip", "eth0"]:
            try:
                await execute_lxc(container_name,
                    f"config device remove {container_name} {device}",
                    node_id=node_id, operation_type="config")
            except Exception:
                pass
        if behind_nat:
            container_private_ip = await _get_container_private_ip(container_name, node_id, public_ip)
            await _teardown_nat_iptables(public_ip, container_private_ip, host_iface)
        else:
            await run_host_cmd(
                f"ip neigh del proxy {public_ip} dev {host_iface} 2>/dev/null; "
                f"ip route del {public_ip}/32 dev {host_iface} 2>/dev/null"
            )
        raise


async def remove_routed_ip(container_name: str, public_ip: str, node_id: int,
                            aws_private_ip: str = None):
    """Removes the IP configuration from a container/VM (handles both AWS and non-AWS)."""
    if not aws_private_ip:
        aws_private_ip = await _saved_aws_private_ip(public_ip)
    if aws_private_ip:
        await remove_routed_ip_aws(container_name, public_ip, aws_private_ip, node_id)
        return

    host_iface = get_host_default_interface()
    behind_nat = is_behind_nat()
    logger.info(f"Removing IP {public_ip} from {container_name} (behind_nat={behind_nat})")
    await unlock_daemon_port(public_ip)        # drop any lock_daemon_port_to_ips() rules for it
    await _kill_ip_connections(public_ip)      # cut the IP immediately
    if await _instance_is_vm(container_name, node_id):
        # drop the persistent public-IP service inside the VM (best effort)
        try:
            await execute_lxc(container_name,
                f"exec {container_name} -- bash -c "
                f"{shlex.quote('systemctl disable --now hvm-pubip.service 2>/dev/null; rm -f /usr/local/bin/hvm-pubip.sh /etc/systemd/system/hvm-pubip.service; ip route del 169.254.0.1 2>/dev/null; true')}",
                node_id=node_id, operation_type="config", timeout=20)
        except Exception as e:
            logger.debug(f"[VM-IP] guest cleanup skipped: {e}")

    try:
        for device in ["pubip", "eth0"]:
            try:
                await execute_lxc(container_name,
                    f"config device remove {container_name} {device}",
                    node_id=node_id, operation_type="config")
            except Exception as e:
                if ("not found" not in str(e).lower() and
                        "doesn't exist" not in str(e).lower()):
                    logger.warning(f"Could not remove device {device}: {e}")

        if behind_nat:
            container_private_ip = await _get_container_private_ip(container_name, node_id, public_ip)
            await _teardown_nat_iptables(public_ip, container_private_ip, host_iface)
            await _flush_conntrack_for_ip(public_ip, container_private_ip)
        else:
            for cmd in [
                f"ip neigh del proxy {public_ip} dev {host_iface} 2>/dev/null || true",
                f"ip route del {public_ip}/32 dev {host_iface} 2>/dev/null || true",
            ]:
                await run_host_cmd(cmd)

        await _kill_ip_connections(public_ip)
        logger.info(f"Successfully removed IP {public_ip} from {container_name}")
    except Exception as e:
        logger.error(f"Failed to remove IP {public_ip} from {container_name}: {e}")
        raise


async def update_routed_ip(container_name: str, old_public_ip: str,
                            new_public_ip: str, node_id: int,
                            is_vm: bool = False,
                            old_aws_private_ip: str = None,
                            new_aws_private_ip: str = None):
    """Updates the IP of a container/VM (removes the old one and assigns the new one)."""
    logger.info(
        f"Updating IP for {container_name}: {old_public_ip} -> {new_public_ip}"
    )
    if not is_vm:
        is_vm = await _instance_is_vm(container_name, node_id)
    try:
        if old_public_ip:
            await remove_routed_ip(
                container_name, old_public_ip, node_id,
                aws_private_ip=old_aws_private_ip,
            )
            await asyncio.sleep(2)
        if new_public_ip:
            await configure_routed_ip(
                container_name, new_public_ip, node_id, is_vm=is_vm,
                aws_private_ip=new_aws_private_ip,
            )
        logger.info(f"Successfully updated IP for {container_name}")
    except Exception as e:
        logger.error(f"Failed to update IP for {container_name}: {e}")
        raise


# IPv4 changes must run on the node that hosts the VPS (see bind_host_node)
configure_routed_ip_aws = bind_host_node(3)(configure_routed_ip_aws)
remove_routed_ip_aws = bind_host_node(3)(remove_routed_ip_aws)
configure_routed_ip = bind_host_node(2)(configure_routed_ip)
remove_routed_ip = bind_host_node(2)(remove_routed_ip)
update_routed_ip = bind_host_node(3)(update_routed_ip)

async def configure_bandwidth_quota(container_name: str, quota_gb: int, node_id: int):
    """Configure bandwidth quota monitoring for LXC container"""
    try:
        logger.info(f"Setting up bandwidth quota monitoring for {container_name}: {quota_gb}GB")

        if quota_gb > 0:
            # Create bandwidth monitoring script inside container
            monitoring_script = f'''#!/bin/bash
# Bandwidth quota monitoring script for {container_name}
QUOTA_BYTES=$((({quota_gb} * 1024 * 1024 * 1024)))
INTERFACE="eth0"
STATS_FILE="/tmp/bandwidth_usage"

# Get current network statistics
RX_BYTES=$(cat /sys/class/net/$INTERFACE/statistics/rx_bytes 2>/dev/null || echo 0)
TX_BYTES=$(cat /sys/class/net/$INTERFACE/statistics/tx_bytes 2>/dev/null || echo 0)
TOTAL_BYTES=$((RX_BYTES + TX_BYTES))

# Store current usage
echo "$TOTAL_BYTES" > $STATS_FILE
echo "Bandwidth usage: $((TOTAL_BYTES / 1024 / 1024))MB / {quota_gb}GB"

# Check if quota exceeded
if [ $TOTAL_BYTES -gt $QUOTA_BYTES ]; then
    echo "QUOTA_EXCEEDED" > /tmp/bandwidth_status
    echo "Bandwidth quota exceeded: $((TOTAL_BYTES / 1024 / 1024 / 1024))GB / {quota_gb}GB"
else
    echo "QUOTA_OK" > /tmp/bandwidth_status
fi
'''

            # Install monitoring script in container
            script_cmd = f"exec {container_name} -- bash -c 'cat > /usr/local/bin/check_bandwidth.sh << \"EOF\"\n{monitoring_script}\nEOF'"
            await execute_lxc(container_name, script_cmd, node_id=node_id, operation_type="config")

            # Make script executable
            await execute_lxc(container_name, f"exec {container_name} -- chmod +x /usr/local/bin/check_bandwidth.sh", node_id=node_id, operation_type="config")

            # Set up cron job to check bandwidth every 5 minutes
            cron_cmd = f"exec {container_name} -- bash -c '(crontab -l 2>/dev/null | grep -v check_bandwidth.sh; echo \"*/5 * * * * /usr/local/bin/check_bandwidth.sh\") | crontab -'"
            await execute_lxc(container_name, cron_cmd, node_id=node_id, operation_type="config")

            logger.info(f"Bandwidth quota monitoring set up for {container_name} with {quota_gb}GB limit")
        else:
            # Remove bandwidth monitoring
            await execute_lxc(container_name, f"exec {container_name} -- rm -f /usr/local/bin/check_bandwidth.sh", node_id=node_id, operation_type="config")
            await execute_lxc(container_name, f"exec {container_name} -- bash -c 'crontab -l 2>/dev/null | grep -v check_bandwidth.sh | crontab -'", node_id=node_id, operation_type="config")
            logger.info(f"Removed bandwidth quota monitoring for {container_name}")

    except Exception as e:
        logger.error(f"Failed to configure bandwidth quota for {container_name}: {e}")
        raise

async def get_bandwidth_usage(container_name: str, node_id: int) -> dict:
    """Get current bandwidth usage for a container"""
    try:
        # Get network interface statistics
        rx_cmd = f"exec {container_name} -- cat /sys/class/net/eth0/statistics/rx_bytes"
        tx_cmd = f"exec {container_name} -- cat /sys/class/net/eth0/statistics/tx_bytes"

        rx_bytes = int(await execute_lxc(container_name, rx_cmd, node_id=node_id, operation_type="general"))
        tx_bytes = int(await execute_lxc(container_name, tx_cmd, node_id=node_id, operation_type="general"))

        total_bytes = rx_bytes + tx_bytes
        total_gb = total_bytes / (1024 * 1024 * 1024)

        # Check quota status
        try:
            status_cmd = f"exec {container_name} -- cat /tmp/bandwidth_status"
            status = await execute_lxc(container_name, status_cmd, node_id=node_id, operation_type="general")
            quota_exceeded = "QUOTA_EXCEEDED" in status
        except:
            quota_exceeded = False

        return {
            'rx_bytes': rx_bytes,
            'tx_bytes': tx_bytes,
            'total_bytes': total_bytes,
            'total_gb': round(total_gb, 3),
            'quota_exceeded': quota_exceeded
        }

    except Exception as e:
        logger.error(f"Failed to get bandwidth usage for {container_name}: {e}")
        return {
            'rx_bytes': 0,
            'tx_bytes': 0,
            'total_bytes': 0,
            'total_gb': 0.0,
            'quota_exceeded': False
        }

async def reset_bandwidth_usage(container_name: str, node_id: int):
    """Reset bandwidth usage counter for a container"""
    try:
        # Reset network interface statistics (requires container restart)
        await execute_lxc(container_name, f"restart {container_name}", node_id=node_id, operation_type="start")
        logger.info(f"Reset bandwidth usage for {container_name}")
    except Exception as e:
        logger.error(f"Failed to reset bandwidth usage for {container_name}: {e}")
        raise

def format_bandwidth_quota(gb: int) -> str:
    """Format bandwidth quota for display"""
    if gb == 0:
        return "Unlimited"
    elif gb >= 1000:
        return f"{gb / 1000:.1f} TB"
    else:
        return f"{gb} GB"

def get_priority_label(priority: int) -> str:
    """Get priority label for display"""
    priority_labels = {
        1: "Very Low",
        2: "Low",
        3: "Below Normal",
        4: "Below Normal",
        5: "Normal",
        6: "Above Normal",
        7: "Above Normal",
        8: "High",
        9: "High",
        10: "Very High"
    }
    return priority_labels.get(priority, "Normal")

# Legacy function for backward compatibility - now uses routed IP
async def configure_container_ip(container_name: str, ip_address: str, node_id: int):
    """Legacy function - now uses routed IP configuration"""
    await configure_routed_ip(container_name, ip_address, node_id)

async def apply_internal_permissions(container_name: str, node_id: int):
    try:
        await asyncio.sleep(5)

        try:
            os_check = await execute_lxc(container_name, f"exec {container_name} -- cat /etc/os-release", node_id=node_id)
            if 'alpine' in os_check.lower():
                is_alpine = True
            else:
                is_alpine = False
        except:
            is_alpine = False

        if is_alpine:
            commands = [
                "mkdir -p /etc/sysctl.d/",
                "echo 'net.ipv4.ip_unprivileged_port_start=0' > /etc/sysctl.d/99-custom.conf",
                "echo 'net.ipv4.ping_group_range=0 2147483647' >> /etc/sysctl.d/99-custom.conf",
                "echo 'fs.inotify.max_user_watches=524288' >> /etc/sysctl.d/99-custom.conf",
                "echo 'kernel.unprivileged_userns_clone=1' >> /etc/sysctl.d/99-custom.conf",
                "sysctl -p /etc/sysctl.d/99-custom.conf || true",
                "apk update",
                "apk add curl wget net-tools htop"
            ]
        else:
            commands = [
                "mkdir -p /etc/sysctl.d/",
                "echo 'net.ipv4.ip_unprivileged_port_start=0' > /etc/sysctl.d/99-custom.conf",
                "echo 'net.ipv4.ping_group_range=0 2147483647' >> /etc/sysctl.d/99-custom.conf",
                "echo 'fs.inotify.max_user_watches=524288' >> /etc/sysctl.d/99-custom.conf",
                "echo 'kernel.unprivileged_userns_clone=1' >> /etc/sysctl.d/99-custom.conf",
                "sysctl -p /etc/sysctl.d/99-custom.conf || true",
                "apt-get update -y || true",
                "apt-get install -y curl wget net-tools htop || true"
            ]

        for cmd in commands:
            try:
                await execute_lxc(container_name, f"exec {container_name} -- sh -c \"{cmd}\"", node_id=node_id)
            except Exception as cmd_error:
                logger.warning(f"Command failed in {container_name}: {cmd} - {cmd_error}")

        logger.info(f"Internal permissions applied to {container_name}")
    except Exception as e:
        logger.error(f"Failed to apply internal permissions to {container_name}: {e}")

async def live_migrate_vps(vps_id: int, source_node_id: int, target_node_id: int, container_name: str):
    """
    Move a VPS to another node WITH ALL ITS DATA.

      1. stop the instance on the source node
      2. `lxc export` it (full root filesystem + config + snapshots)
      3. copy the backup file to the target node and verify its SHA-256
      4. `lxc import` it on the target node, re-apply IP / port forwards
      5. start it on the target and check it really runs
      6. only then switch the database and delete the source instance

    If anything fails before step 6 the source instance is left untouched
    (and started again if it was running), so no data is ever lost.
    """
    c = container_name
    source_node = get_node(source_node_id)
    target_node = get_node(target_node_id)
    vps = get_vps_by_id(vps_id)
    stamp = datetime.now().strftime('%Y%m%d%H%M%S')
    backup_name = f"hvm-migrate-{vps_id}-{stamp}.tar.gz"
    src_path = f"{MIGRATION_TRANSFER_DIR}/{backup_name}"
    target_created = False
    switched = False
    was_running = False
    prev_status = (vps or {}).get('status') or 'stopped'

    try:
        if not source_node or not target_node:
            raise Exception("Source or target node not found")
        if not vps:
            raise Exception("VPS not found")
        if is_proxmox_node(source_node) or is_proxmox_node(target_node):
            raise Exception("Migration between LXD and Proxmox nodes is not supported")

        logger.info(f"[migrate] VPS {vps_id} ({c}): node {source_node_id} -> {target_node_id}")
        with get_db() as conn:
            conn.execute("UPDATE vps SET status = 'transferring', metadata = json_remove("
                         "COALESCE(metadata, '{}'), '$.migration_error') WHERE id = ?", (vps_id,))
            conn.commit()

        update_migration_progress(vps_id, 3, "Checking both nodes...")
        await asyncio.to_thread(node_shell, source_node, f"mkdir -p {MIGRATION_TRANSFER_DIR}", 30, True)
        await asyncio.to_thread(node_shell, target_node, f"mkdir -p {MIGRATION_TRANSFER_DIR}", 30, True)
        for n in (source_node, target_node):
            if not n.get('is_local'):
                await asyncio.to_thread(require_transfer_agent, n)
        # never overwrite an instance that already exists on the target
        _, _, rc = await asyncio.to_thread(
            node_shell, target_node, f"lxc info {shlex.quote(c)} >/dev/null 2>&1", 30, False)
        if rc == 0:
            raise Exception(f"An instance named '{c}' already exists on {target_node['name']}. "
                            f"Remove it there first (it may be left over from an older failed migration).")

        update_migration_progress(vps_id, 8, "Checking container status...")
        try:
            was_running = (await get_container_status(c, source_node_id)).lower() == 'running'
        except Exception:
            was_running = False

        if was_running:
            update_migration_progress(vps_id, 12, "Stopping VPS on source node (keeps data consistent)...")
            try:
                await execute_lxc(c, f"stop {c} --timeout 60", node_id=source_node_id,
                                  operation_type="transfer", timeout=120)
            except Exception as e:
                logger.warning(f"[migrate] graceful stop failed, forcing: {e}")
                await execute_lxc(c, f"stop {c} --force", node_id=source_node_id,
                                  operation_type="transfer", timeout=120)

        update_migration_progress(vps_id, 18, "Exporting VPS data (disk, config, snapshots)...")
        await execute_lxc(c, f"export {c} {src_path} --compression gzip", node_id=source_node_id,
                          operation_type="transfer", timeout=MIGRATION_TIMEOUT)

        src_size, src_sha = await asyncio.to_thread(node_file_info, source_node, src_path)
        logger.info(f"[migrate] backup {src_path}: {src_size} bytes sha256={src_sha}")

        update_migration_progress(vps_id, 35, f"Copying {format_bytes_short(src_size)} to {target_node['name']}...")

        def _progress(done, total):
            pct = 35 + int(25 * done / total) if total else 35
            update_migration_progress(vps_id, min(pct, 60),
                                      f"Copying data... {format_bytes_short(done)} / {format_bytes_short(total)}")

        dst_path = await asyncio.to_thread(transfer_file_between_nodes, source_node, target_node,
                                           src_path, backup_name, _progress)

        update_migration_progress(vps_id, 61, "Verifying copied data (SHA-256)...")
        dst_size, dst_sha = await asyncio.to_thread(node_file_info, target_node, dst_path)
        if dst_size != src_size or dst_sha != src_sha:
            raise Exception(f"Copied file is corrupt (size {dst_size}/{src_size}, checksum mismatch). "
                            f"Nothing was changed; please try again.")

        update_migration_progress(vps_id, 65, "Importing VPS on target node...")
        await execute_lxc(c, f"import {dst_path} --storage {DEFAULT_STORAGE_POOL}",
                          node_id=target_node_id, operation_type="transfer", timeout=MIGRATION_TIMEOUT)
        target_created = True

        update_migration_progress(vps_id, 72, "Cleaning up host-specific network devices...")
        await _strip_host_devices(c, target_node_id)

        ram_mb = int(str(vps['ram']).replace('GB', '').strip()) * 1024
        for cmd in (f"config set {c} limits.memory {ram_mb}MB",
                    f"config set {c} limits.cpu {int(vps['cpu'])}"):
            try:
                await execute_lxc(c, cmd, node_id=target_node_id, operation_type="config")
            except Exception as e:
                logger.warning(f"[migrate] {cmd}: {e}")

        update_migration_progress(vps_id, 76, "Starting VPS on target node...")
        await execute_lxc(c, f"start {c}", node_id=target_node_id, operation_type="transfer", timeout=180)
        await asyncio.sleep(5)
        st = (await get_container_status(c, target_node_id)).lower()
        if st != 'running':
            raise Exception(f"VPS did not start on the target node (status: {st})")

        if vps.get('ip_address'):
            update_migration_progress(vps_id, 80, f"Moving public IP {vps['ip_address']}...")
            try:
                await remove_routed_ip(c, vps['ip_address'], source_node_id)
            except Exception as e:
                logger.warning(f"[migrate] IP cleanup on source: {e}")
            try:
                await configure_routed_ip(c, vps['ip_address'], target_node_id,
                                          is_vm=_vps_is_vm(vps))
            except Exception as e:
                logger.warning(f"[migrate] IP setup on target had issues: {e}")

        update_migration_progress(vps_id, 85, "Switching VPS to the new node...")
        with get_db() as conn:
            conn.execute('UPDATE vps SET node_id = ?, status = ?, updated_at = ? WHERE id = ?',
                         (target_node_id, 'running', datetime.now().isoformat(), vps_id))
            conn.commit()
        switched = True

        update_migration_progress(vps_id, 88, "Recreating port forwards...")
        try:
            await recreate_port_forwards(c)
        except Exception as e:
            logger.warning(f"[migrate] port forwards: {e}")
        try:
            await apply_internal_permissions(c, target_node_id)
        except Exception as e:
            logger.warning(f"[migrate] permissions: {e}")
        if vps.get('bandwidth_quota_gb', 0) > 0:
            try:
                await configure_bandwidth_quota(c, vps['bandwidth_quota_gb'], target_node_id)
            except Exception as e:
                logger.warning(f"[migrate] bandwidth quota: {e}")

        if not was_running:
            try:
                await execute_lxc(c, f"stop {c}", node_id=target_node_id, operation_type="transfer", timeout=120)
                with get_db() as conn:
                    conn.execute("UPDATE vps SET status = 'stopped' WHERE id = ?", (vps_id,))
                    conn.commit()
            except Exception as e:
                logger.warning(f"[migrate] could not stop VPS again on target: {e}")

        update_migration_progress(vps_id, 93, "Removing old copy from source node...")
        try:
            await execute_lxc(c, f"delete {c} --force", node_id=source_node_id,
                              operation_type="transfer", timeout=300)
        except Exception as e:
            logger.warning(f"[migrate] could not delete source instance (delete it by hand): {e}")

        with get_db() as conn:
            for nid in (source_node_id, target_node_id):
                conn.execute('UPDATE nodes SET used_vps = (SELECT COUNT(*) FROM vps WHERE node_id = ?) WHERE id = ?',
                             (nid, nid))
            conn.execute("UPDATE vps SET metadata = json_set(json_set(json_set(json_set(COALESCE(metadata, '{}'), "
                         "'$.last_migration', ?), '$.migration_completed', ?), '$.migrated_from_node', ?), "
                         "'$.migrated_to_node', ?) WHERE id = ?",
                         (datetime.now().isoformat(), datetime.now().isoformat(),
                          source_node_id, target_node_id, vps_id))
            conn.commit()

        update_migration_progress(vps_id, 100, "Migration completed - all data was moved!")
        create_notification(vps['user_id'], 'success', 'VPS Migrated',
                            f'Your VPS {c} was moved to {target_node["name"]} with all its data.')
        logger.info(f"[migrate] VPS {vps_id} done")

    except Exception as e:
        logger.error(f"[migrate] VPS {vps_id} failed: {e}", exc_info=True)
        if not switched:
            # Roll back: the source instance was never touched, only stopped
            if target_created:
                try:
                    await execute_lxc(c, f"delete {c} --force", node_id=target_node_id,
                                      operation_type="transfer", timeout=300)
                except Exception as ce:
                    logger.warning(f"[migrate] cleanup on target failed: {ce}")
            if was_running:
                try:
                    await execute_lxc(c, f"start {c}", node_id=source_node_id,
                                      operation_type="start", timeout=120)
                except Exception as se:
                    logger.warning(f"[migrate] could not restart VPS on source: {se}")
            final_status = 'running' if was_running else (prev_status if prev_status not in BUSY_STATUSES else 'stopped')
            msg = f"Migration failed, VPS kept on {source_node['name'] if source_node else 'source node'}: {e}"
        else:
            final_status = 'running'
            msg = f"VPS moved, but a final step failed: {e}"
        update_migration_progress(vps_id, -1, msg[:400])
        with get_db() as conn:
            conn.execute("UPDATE vps SET status = ?, metadata = json_set(json_set(COALESCE(metadata, '{}'), "
                         "'$.migration_error', ?), '$.migration_failed_at', ?) WHERE id = ?",
                         (final_status, str(e)[:500], datetime.now().isoformat(), vps_id))
            conn.commit()
        if vps:
            create_notification(vps['user_id'], 'danger', 'VPS Migration Failed', msg[:250])
        raise
    finally:
        # temp backup files are not needed any more
        for n in (source_node, target_node):
            if n:
                try:
                    await asyncio.to_thread(node_shell, n, f"rm -f {MIGRATION_TRANSFER_DIR}/{backup_name}", 60, False)
                except Exception:
                    pass

def update_migration_progress(vps_id: int, progress: int, message: str):
    """Update VPS migration progress in database"""
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET
                          metadata = json_set(
                              json_set(COALESCE(metadata, '{}'), '$.migration_progress', ?),
                              '$.migration_message', ?
                          )
                          WHERE id = ?''', (progress, message, vps_id))
            conn.commit()
        logger.info(f"VPS {vps_id} migration progress: {progress}% - {message}")
    except Exception as e:
        logger.error(f"Failed to update migration progress for VPS {vps_id}: {e}")

async def configure_ssh_and_root_password(container_name: str, node_id: int, password: str = None):
    """Install/enable sshd and set the root password, then VERIFY it, so the password
    shown in the panel really logs in (copy-paste works right after install)."""
    if not password:
        password = generate_strong_vps_password()

    async def run(cmd, timeout=120):
        return await execute_lxc(container_name, f"exec {container_name} -- {cmd}",
                                 node_id=node_id, operation_type="config", timeout=timeout)

    def sh(cmd):                      # run through sh -c with safe quoting
        return f"sh -c {shlex.quote(cmd)}"

    # A VM needs its agent first; a container only needs to be up
    try:
        if await _instance_is_vm(container_name, node_id):
            if not await wait_for_lxd_agent(container_name, node_id, timeout=240):
                raise RuntimeError("VM agent is not ready, cannot set the root password")
        else:
            await wait_for_container_ready(container_name, node_id, timeout=60)
    except RuntimeError:
        raise
    except Exception as e:
        logger.warning(f"[pwd] readiness check for {container_name}: {e}")

    # 1. password first (the most important part), retried, then verified
    b64 = base64.b64encode(f"root:{password}\n".encode()).decode()
    last = None
    for attempt in range(1, 6):
        try:
            await run(sh(f"echo {b64} | base64 -d | chpasswd"))
            state = await run(sh("passwd -S root 2>/dev/null || true"))
            if isinstance(state, str) and re.search(r"\broot\s+(L|NP)\b", state):
                raise RuntimeError(f"root account still locked/empty: {state.strip()}")
            last = None
            break
        except Exception as e:
            last = e
            logger.warning(f"[pwd] attempt {attempt} failed for {container_name}: {e}")
            await asyncio.sleep(4)
    if last:
        logger.error(f"Failed to set root password for {container_name}: {last}")
        raise last
    logger.info(f"Root password set + verified for {container_name} (length {len(password)})")

    # 2. SSH server for every distro family (Debian/Ubuntu, Rocky/Alma/CentOS/Fedora, Alpine, Arch, SUSE)
    install = (
        "[ -x /usr/sbin/sshd ] || command -v sshd >/dev/null 2>&1 || { "
        "if command -v apt-get >/dev/null 2>&1; then apt-get update -qq; "
        "DEBIAN_FRONTEND=noninteractive apt-get install -y openssh-server; "
        "elif command -v dnf >/dev/null 2>&1; then dnf install -y openssh-server; "
        "elif command -v yum >/dev/null 2>&1; then yum install -y openssh-server; "
        "elif command -v apk >/dev/null 2>&1; then apk add --no-cache openssh; "
        "elif command -v pacman >/dev/null 2>&1; then pacman -Sy --noconfirm openssh; "
        "elif command -v zypper >/dev/null 2>&1; then zypper -n install openssh; "
        "else echo 'no package manager' >&2; exit 1; fi; }")
    try:
        await run(sh(install), 300)
    except Exception as e:
        logger.warning(f"Could not install SSH server in {container_name}: {e}")

    ssh_config = ("PasswordAuthentication yes\nPermitRootLogin yes\nPubkeyAuthentication yes\n"
                  "KbdInteractiveAuthentication no\nUsePAM yes\n"
                  "Subsystem sftp internal-sftp\n")
    cfg_b64 = base64.b64encode(ssh_config.encode()).decode()
    start = (
        "ssh-keygen -A >/dev/null 2>&1; "
        "if command -v systemctl >/dev/null 2>&1 && [ -d /run/systemd/system ]; then "
        "systemctl unmask ssh sshd >/dev/null 2>&1; "
        "systemctl enable ssh >/dev/null 2>&1 || systemctl enable sshd >/dev/null 2>&1; "
        "systemctl restart ssh >/dev/null 2>&1 || systemctl restart sshd; "
        "elif command -v rc-service >/dev/null 2>&1; then "
        "rc-update add sshd default >/dev/null 2>&1; rc-service sshd restart; "
        "else service ssh restart 2>/dev/null || service sshd restart 2>/dev/null "
        "|| /etc/init.d/sshd restart 2>/dev/null || /usr/sbin/sshd; fi")
    try:
        # cloud-init ships a drop-in that disables password login: remove it
        await run(sh(f"mkdir -p /etc/ssh/sshd_config.d /run/sshd /var/empty; "
                     f"rm -f /etc/ssh/sshd_config.d/50-cloud-init.conf; "
                     f"echo {cfg_b64} | base64 -d > /etc/ssh/sshd_config"))
        await run(sh(start), 60)
        logger.info(f"SSH configured for {container_name}")
    except Exception as e:
        logger.warning(f"Could not configure SSH in {container_name}: {e}")

    return password


import subprocess
import logging
import time
import re
import yaml

logger = logging.getLogger(__name__)


# ══════════════════════════════════════════════════════════════════════════════
# ── QEMU CPU name mapping — display name → QEMU CPU string ───────────────────
# ══════════════════════════════════════════════════════════════════════════════
# ── CPU model resolver — any display name → a real QEMU CPU model ────────────
# ══════════════════════════════════════════════════════════════════════════════
# QEMU only knows a fixed list of CPU models (EPYC, EPYC-Rome, Skylake-Server...)
# A name like "AMD EPYC 9654" or "AMD Ryzen 7 5800X" is NOT a QEMU model, so using
# it directly makes the VM fail to start. We map the *family/generation* to the
# closest QEMU model and show the typed name as the CPU brand string.
QEMU_CPU_MAP = {
    'AMD EPYC 7742':            'EPYC-Rome',
    'AMD EPYC 7502':            'EPYC-Rome',
    'AMD Ryzen 9 7950X':        'EPYC-Genoa',
    'AMD Ryzen 9 5950X':        'EPYC-Milan',
    'AMD Ryzen 9 3950X':        'EPYC-Rome',
    'AMD Ryzen 7 5800X':        'EPYC-Milan',
    'AMD Ryzen 5 5600X':        'EPYC-Milan',
    'Intel Xeon Platinum 8380': 'Icelake-Server',
    'Intel Xeon Gold 6338':     'Icelake-Server',
    'Intel Core i9-13900K':     'Skylake-Client',
    'Intel Core i9-12900K':     'Skylake-Client',
    'Intel Core i7-13700K':     'Skylake-Client',
    'Intel Core i5-13600K':     'Skylake-Client',
}

QEMU_CPU_BRAND = {
    'AMD EPYC 7742':            'AMD EPYC 7742 64-Core Processor',
    'AMD EPYC 7502':            'AMD EPYC 7502 32-Core Processor',
    'AMD Ryzen 9 7950X':        'AMD Ryzen 9 7950X 16-Core Processor',
    'AMD Ryzen 9 5950X':        'AMD Ryzen 9 5950X 16-Core Processor',
    'AMD Ryzen 9 3950X':        'AMD Ryzen 9 3950X 16-Core Processor',
    'AMD Ryzen 7 5800X':        'AMD Ryzen 7 5800X 8-Core Processor',
    'AMD Ryzen 5 5600X':        'AMD Ryzen 5 5600X 6-Core Processor',
}


def resolve_qemu_cpu(cpu_model: str):
    """
    Returns (qemu_cpu_name, brand_string, family) for any CPU name the user typed.
    family is 'amd' | 'intel' | 'other'. qemu_cpu_name is always a model QEMU knows
    ('host' when the name cannot be recognised).
    """
    name = re.sub(r'\s+', ' ', (cpu_model or '').strip())
    if not name:
        return 'host', None, 'other'
    if name in QEMU_CPU_MAP:
        return QEMU_CPU_MAP[name], QEMU_CPU_BRAND.get(name, name), (
            'amd' if name.startswith('AMD') else 'intel')

    low = name.lower()
    brand = name

    def digits(pattern):
        m = re.search(pattern, low)
        return m.group(1) if m else ''

    # ── AMD EPYC: the LAST digit of the 4-digit part number is the generation
    if 'epyc' in low:
        num = digits(r'epyc\s*(?:embedded\s*)?(\d{4})')
        gen = num[-1] if num else ''
        qemu = {'1': 'EPYC', '2': 'EPYC-Rome', '3': 'EPYC-Milan',
                '4': 'EPYC-Genoa', '5': 'EPYC-Genoa'}.get(gen, 'EPYC-Rome')
        if 'processor' not in low and 'core' not in low:
            brand = name + ' Processor'
        return qemu, brand, 'amd'

    # ── AMD Ryzen / Threadripper: FIRST digit of the series
    if 'ryzen' in low or 'threadripper' in low:
        num = digits(r'(\d{4})')
        first = num[:1]
        qemu = {'1': 'EPYC', '2': 'EPYC', '3': 'EPYC-Rome', '4': 'EPYC-Rome',
                '5': 'EPYC-Milan', '6': 'EPYC-Milan',
                '7': 'EPYC-Genoa', '8': 'EPYC-Genoa', '9': 'EPYC-Genoa'}.get(first, 'EPYC-Milan')
        return qemu, brand, 'amd'

    if low.startswith('amd') or 'athlon' in low or 'opteron' in low:
        return 'EPYC-Rome', brand, 'amd'

    # ── Intel Xeon Scalable: SECOND digit = generation (8380 → 3 → Ice Lake)
    if 'xeon' in low:
        num = digits(r'(\d{4})')
        gen = num[1:2] if len(num) == 4 else ''
        qemu = {'1': 'Skylake-Server', '2': 'Cascadelake-Server',
                '3': 'Icelake-Server', '4': 'SapphireRapids',
                '5': 'SapphireRapids'}.get(gen, 'Skylake-Server')
        return qemu, brand, 'intel'

    # ── Intel Core (desktop/laptop): no AVX-512 → client model is safest
    if 'intel' in low or 'core' in low or re.search(r'\bi[3579]-\d', low):
        return 'Skylake-Client', brand, 'intel'

    return 'host', brand, 'other'


def _qemu_arg_clean(value: str) -> str:
    """Make a value safe for a QEMU key=value list (no commas, quotes, newlines)."""
    value = re.sub(r'[\r\n\t]+', ' ', str(value or ''))
    value = value.replace('"', '').replace("'", '').replace('\\', '')
    value = value.replace(',', ' ')
    return re.sub(r'\s+', ' ', value).strip()


def _sanitize_qemu_str(s: str) -> str:
    """Space-free variant used when the quoted form is rejected."""
    if not s:
        return s
    return _qemu_arg_clean(s).replace(' ', '_')


def split_hw_identity(board_name: Optional[str], vendor: Optional[str] = None) -> dict:
    """
    Split ONE name into vendor / product / board so the guest never shows the same
    text twice (e.g. `hostnamectl` → Hardware Vendor and Hardware Model).

      "CloudHost Pro Server v2"          → vendor CloudHost, product "Pro Server v2"
      board_name="Pro 2", vendor="Acme"  → vendor Acme,      product "Pro 2"
      "ZyrexHost"                        → vendor ZyrexHost,  product "Virtual Server"
    """
    board = _qemu_arg_clean(board_name or '')[:64]
    vend = _qemu_arg_clean(vendor or '')[:48]

    if not board and not vend:
        return {'vendor': '', 'product': '', 'board': ''}

    if vend:
        product = board
        if board.lower().startswith(vend.lower() + ' '):
            product = board[len(vend):].strip()
        elif board.lower() == vend.lower():
            product = ''
        board = board or vend
    else:
        parts = board.split(' ')
        vend = parts[0]
        product = ' '.join(parts[1:]).strip()

    return {'vendor': vend, 'product': product or board or vend, 'board': board or vend}


MACHINE_LABELS = {
    'q35':    'Standard PC (Q35 + ICH9, 2009)',
    'i440fx': 'Standard PC (i440FX + PIIX, 1996)',
}


def build_vm_profile(cpu_model, machine_type, kvm_enabled, board_name, vendor=None,
                     quoted: bool = True, use_cpu: bool = True, real_i440: bool = True,
                     smbios: str = 'full', irq_off: bool = False) -> dict:
    """
    Build raw.qemu / raw.qemu.conf for a VM.  The three switches are the fallback
    ladder used by start_vm_with_profile():
      quoted     = brand/SMBIOS written with spaces inside quotes (False → underscores)
      use_cpu    = apply the requested CPU model (False → keep LXD's own `-cpu host`)
      real_i440  = ask QEMU for a real i440FX machine (False → Q35, i440FX name only
                   shown in SMBIOS — LXD builds Q35 PCIe-root-port layouts)
    Returns {'raw_qemu': str, 'raw_qemu_conf': str|None, 'notes': [..]}
    """
    notes = []
    machine = (machine_type or '').lower()
    if machine not in ('q35', 'i440fx'):
        machine = ''
    ident = split_hw_identity(board_name, vendor)
    cpu_name, brand, _family = resolve_qemu_cpu(cpu_model) if cpu_model else ('host', None, 'other')

    def smb(v):
        v = _qemu_arg_clean(v)
        return v if quoted else v.replace(' ', '_')

    def smb_label(v):
        # QEMU escapes a literal comma as ",," (the real machine labels contain one)
        return smb(v.replace(',', '\x00')).replace('\x00', ',,')

    def arg(a):
        # LXD splits raw.qemu like a shell: wrap each argument that has spaces
        return f'"{a}"' if (quoted and ' ' in a) else a

    i440_real = machine == 'i440fx' and real_i440
    vendor_v = smb(ident['vendor']) or smb('QEMU')
    if ident['product']:
        product_v = smb(ident['product'])
    else:
        product_v = smb_label(MACHINE_LABELS['i440fx' if machine == 'i440fx' else 'q35'])
    board_v = smb(ident['board'] or ident['product']) if (ident['board'] or ident['product']) else smb('Standard PC')

    # smbios: 'full' = types 0-3 | 'no2' = without type 2 (LXD already passes its own
    # type=2) | 'none' = no SMBIOS arguments at all
    args = []
    if smbios != 'none':
        if ident['vendor']:
            args.append(arg(f"type=0,vendor={vendor_v}"))
        args.append(arg(f"type=1,manufacturer={vendor_v},product={product_v},version=1.0,family=VPS"))
        if smbios == 'full':
            args.append(arg(f"type=2,manufacturer={vendor_v},product={board_v},version=1.0"))
        args.append(arg(f"type=3,manufacturer={vendor_v},version=1.0"))
    raw = ' '.join(f'-smbios {a}' for a in args)

    # ── Machine / accelerator via raw.qemu.conf (merged into LXD's qemu.conf) ─
    machine_keys = []
    if i440_real:
        machine_keys.append('type = "pc"')
    elif machine == 'i440fx':
        notes.append('this LXD cannot run a real i440FX machine, so the VM uses Q35 '
                     '(the guest still reports an i440FX name)')
    if not kvm_enabled:
        machine_keys.append('accel = "tcg"')
        if irq_off:
            machine_keys.append('kernel_irqchip = "off"')   # KVM-only option LXD may set
    conf = '[machine]\n' + '\n'.join(machine_keys) + '\n' if machine_keys else None

    # ── CPU model ────────────────────────────────────────────────────────────
    base = model_id = None
    if cpu_model and use_cpu:
        base = cpu_name
        model_id = _qemu_arg_clean(cpu_model or brand or '')[:48]   # exactly what the admin typed
        notes.append(f"CPU {cpu_model} → QEMU model {base}")
    elif cpu_model:
        notes.append(f"CPU {cpu_model} could not be applied on this host; using the host CPU")
    if not kvm_enabled and (base in (None, 'host')):
        base = 'qemu64'                 # `host` cannot be used without KVM
    if kvm_enabled and base:
        # Keep KVM speed: run the host CPU and present the chosen model name/brand
        # (e.g. AMD EPYC 7742) to the guest. A different real model would not start on
        # a host whose CPU does not match it.
        base = 'host'
    if base:
        if model_id:
            raw += ' -cpu ' + (f'"{base},model-id={model_id}"' if quoted
                               else f"{base},model-id={model_id.replace(' ', '_')}")
        else:
            raw += f' -cpu {base}'
    raw = raw.strip()

    return {'raw_qemu': raw, 'raw_qemu_conf': conf, 'notes': notes}


async def _vm_state(container_name: str, node_id: int) -> str:
    try:
        out = await execute_lxc(container_name, f"list {container_name} -c s --format csv",
                                node_id=node_id, operation_type="config", timeout=20)
        return (out if isinstance(out, str) else '').strip().upper()
    except Exception:
        return 'UNKNOWN'


async def _lxc_cfg_set(container_name, node_id, key, value):
    if value is None or value == '':
        try:
            await execute_lxc(container_name, f"config unset {container_name} {key}",
                              node_id=node_id, operation_type="config")
        except Exception:
            pass
    else:
        # key=value form: a value that starts with "-" (like "-smbios ...") would
        # otherwise be read by lxc as a command-line flag
        await execute_lxc(container_name,
                          f"config set {container_name} {shlex.quote(key + '=' + value)}",
                          node_id=node_id, operation_type="config")


async def _vm_start_log(container_name: str, node_id: int) -> str:
    """The REAL reason a VM would not start: QEMU's own error from `lxc info --show-log`."""
    try:
        out = await execute_lxc(container_name, f"info {container_name} --show-log",
                                node_id=node_id, operation_type="config", timeout=20)
    except Exception as e:
        return str(e)
    lines = [l.strip() for l in (out if isinstance(out, str) else '').splitlines() if l.strip()]
    hit = [l for l in lines if 'qemu' in l.lower() or 'error' in l.lower() or 'invalid' in l.lower()
           or 'unsupported' in l.lower() or 'kvm' in l.lower()]
    return ' | '.join((hit or lines)[-6:])[:600]


async def start_vm_with_profile(container_name: str, node_id: int, bios_config: Optional[dict]):
    """
    Start a (stopped) VM with the requested hardware profile.

    Adaptive ladder: when QEMU refuses to start, QEMU's real error is read from the
    instance log and the piece that most likely caused it is dropped first (SMBIOS
    type 2 -> all SMBIOS -> TCG irqchip -> CPU model -> real i440FX), one thing at a
    time, so as much as possible of the profile is kept. The VM always ends up running.
    Returns (attempts_needed | -1, notes). None = no profile requested.
    """
    if not bios_config or not bios_config.get('enabled'):
        await execute_lxc(container_name, f"start {container_name}",
                          node_id=node_id, operation_type="start")
        return None, []

    cpu_model = (bios_config.get('cpu_model') or '').strip() or None
    machine = bios_config.get('machine_type')
    kvm_enabled = bios_config.get('kvm_enabled', True)
    kvm_enabled = kvm_enabled not in (False, 0, '0', 'false', 'False')
    board = bios_config.get('board_name')
    vendor = bios_config.get('vendor')
    wants_smbios = bool(board or vendor)

    state = {'quoted': True, 'use_cpu': bool(cpu_model), 'real': machine == 'i440fx',
             'sm': 'full' if wants_smbios else 'none', 'irq': False, 'tcg': not kvm_enabled}

    def act_quote(s_):  return {**s_, 'quoted': False} if s_['quoted'] else None
    def act_sm(s_):
        nxt = {'full': 'no2', 'no2': 'none'}.get(s_['sm'])
        return {**s_, 'sm': nxt} if nxt else None
    def act_irq(s_):    return {**s_, 'irq': True} if (s_['tcg'] and not s_['irq']) else None
    def act_tcg(s_):    return {**s_, 'tcg': False, 'irq': False} if s_['tcg'] else None
    def act_cpu(s_):    return {**s_, 'use_cpu': False} if s_['use_cpu'] else None
    def act_real(s_):   return {**s_, 'real': False} if s_['real'] else None
    actions = {'quote': act_quote, 'sm': act_sm, 'irq': act_irq, 'tcg': act_tcg, 'cpu': act_cpu, 'real': act_real}

    def order_for(text):
        t = (text or '').lower()
        first = []
        if 'smbios' in t or 'type=' in t or 'dmi' in t:
            first.append('sm')
        if 'irqchip' in t or 'accel' in t or 'tcg' in t or 'kvm' in t:
            first += ['irq', 'tcg']
        if 'cpu' in t or 'model' in t or 'feature' in t:
            first.append('cpu')
        if 'pcie' in t or 'bus' in t or 'machine' in t or 'i440' in t:
            first.append('real')
        if 'quot' in t or 'unknown option' in t or 'unknown shorthand' in t:
            first.append('quote')
        default = ['quote', 'sm', 'irq', 'tcg', 'cpu', 'real']
        return first + [d for d in default if d not in first]

    tried, last_err, reasons = set(), None, []
    for attempt in range(14):
        prof = build_vm_profile(cpu_model, machine, (not state['tcg']), board, vendor,
                                state['quoted'], state['use_cpu'], state['real'],
                                state['sm'], state['irq'])
        key = (prof['raw_qemu'], prof['raw_qemu_conf'])
        if key not in tried:
            tried.add(key)
            try:
                await _lxc_cfg_set(container_name, node_id, 'raw.qemu', prof['raw_qemu'])
                await _lxc_cfg_set(container_name, node_id, 'raw.qemu.conf', prof['raw_qemu_conf'])
                await execute_lxc(container_name, f"start {container_name}",
                                  node_id=node_id, operation_type="start")
                logger.info(f"[BIOS][kvm_vm] {container_name} started on attempt {attempt} {state}: "
                            f"{prof['raw_qemu']} | conf={prof['raw_qemu_conf']!r}")
                notes = list(prof['notes'])
                if wants_smbios and state['sm'] != 'full':
                    notes.append('board name: QEMU rejected the SMBIOS "Base Board" entry, '
                                 + ('system name/vendor applied only' if state['sm'] == 'no2'
                                    else 'board name could not be applied'))
                if cpu_model and not state['use_cpu']:
                    notes.append('CPU model could not be applied')
                if not kvm_enabled and not state['tcg']:
                    notes.append('KVM acceleration could not be turned off on this host (VM runs with KVM)')
                if reasons:
                    notes.append('QEMU said: ' + reasons[0][:200])
                return attempt, notes
            except Exception as e:
                last_err = e
                detail = await _vm_start_log(container_name, node_id)
                why = detail if (detail and 'qemu' in detail.lower()) else f"{detail} {str(e)[-200:]}".strip()
                reasons.append(why)
                logger.warning(f"[BIOS][kvm_vm] start failed (attempt {attempt}, {state}). "
                               f"QEMU log: {why} | cmd error: {str(e)[-300:]}")
                try:
                    await execute_lxc(container_name, f"stop {container_name} --force",
                                      node_id=node_id, operation_type="start")
                except Exception:
                    pass
        # choose the next thing to drop (QEMU's own message decides what goes first)
        nxt = None
        for name in order_for(reasons[-1] if reasons else ''):
            cand = actions[name](state)
            if cand:
                nxt = cand
                break
        if not nxt:
            break
        state = nxt

    # nothing worked -> start completely clean so the VPS still comes up
    await _lxc_cfg_set(container_name, node_id, 'raw.qemu', None)
    await _lxc_cfg_set(container_name, node_id, 'raw.qemu.conf', None)
    await execute_lxc(container_name, f"start {container_name}",
                      node_id=node_id, operation_type="start")
    why = reasons[0] if reasons else str(last_err)
    logger.error(f"[BIOS][kvm_vm] {container_name}: hardware profile dropped. QEMU said: {why}")
    return -1, [f"hardware profile could not be applied (QEMU said: {why[:300]})"]


async def _apply_kvm_vm(container_name, node_id, cpu_model, machine_type,
                        kvm_enabled, board_name, vendor=None) -> bool:
    """Re-apply the hardware profile to an EXISTING VM (stop → set → start)."""
    was_running = (await _vm_state(container_name, node_id)) == 'RUNNING'
    if was_running:
        await execute_lxc(container_name, f"stop {container_name} --force",
                          node_id=node_id, operation_type="start")
    level, _ = await start_vm_with_profile(container_name, node_id, {
        'enabled': True, 'cpu_model': cpu_model, 'machine_type': machine_type,
        'kvm_enabled': kvm_enabled, 'board_name': board_name, 'vendor': vendor})
    if not was_running:
        try:
            await execute_lxc(container_name, f"stop {container_name} --force",
                              node_id=node_id, operation_type="start")
        except Exception:
            pass
    return level is not None and level >= 0


# ══════════════════════════════════════════════════════════════════════════════
# ── LXC: DMI spoof via in-container systemd service ──────────────────────────
# ══════════════════════════════════════════════════════════════════════════════
async def _apply_lxc(
    container_name: str,
    node_id: int,
    board_name: str,
    vendor: Optional[str] = None,
):
    """
    LXC container এ DMI spoof করার একমাত্র reliable method:
    in-container script via systemd service.

    raw.lxc bind mount approach বাদ দেওয়া হয়েছে কারণ:
    - AWS Nitro এ /sys/class/dmi/id/ host hypervisor control করে
    - bind mount silently fail হয় কিন্তু error দেয় না

    এখন শুধু script inject — একবার, সঠিকভাবে।
    """
    if not board_name:
        logger.info(f"[BIOS][lxc] No board_name — skipping DMI override")
        return

    # clear any old raw.lxc (can crash forkstart) — on the node that hosts the VPS
    try:
        # NOT "unset": that wiped the apparmor/cgroup settings Docker (Wings) needs.
        await execute_lxc(container_name, f"config set {container_name} raw.lxc '{_LXC_RAW_CONFIG}'",
                          node_id=node_id, operation_type="config")
    except Exception:
        pass

    await _apply_lxc_script_fallback(container_name, board_name, vendor, node_id)


async def _apply_lxc_script_fallback(container_name: str, board_name: str,
                                     vendor: Optional[str] = None,
                                     node_id: Optional[int] = None):
    """
    Injects DMI spoof script + systemd service inside the container.
    Runs immediately after injection.  Vendor and model are written as DIFFERENT
    values (see split_hw_identity) so the name never appears twice, and the script
    can be run any number of times without stacking mounts.
    """
    ident = split_hw_identity(board_name, vendor)
    sh = lambda v: str(v).replace("'", "").replace('"', "").replace("$", "").replace("`", "").replace("\\", "")

    script = f"""#!/bin/bash
# DMI Override — injected by HVM hardware profile (idempotent)
VENDOR='{sh(ident['vendor'])}'
PRODUCT='{sh(ident['product'])}'
BOARD='{sh(ident['board'])}'
BASE="/sys/class/dmi/id"
TMP="/run/dmi-override"
mkdir -p "$TMP"
apply() {{
    node="$1"; value="$2"
    tgt="$BASE/$node"; src="$TMP/$node"
    [ -e "$tgt" ] || {{ echo "[DMI] $node skip"; return; }}
    # drop any previous bind so mounts never stack
    while mountpoint -q "$tgt" 2>/dev/null; do umount "$tgt" 2>/dev/null || break; done
    printf '%s\\n' "$value" > "$src"
    mount --bind "$src" "$tgt" 2>/dev/null && echo "[DMI] $node ok" || echo "[DMI] $node skip"
}}
apply sys_vendor "$VENDOR"
apply board_vendor "$VENDOR"
apply bios_vendor "$VENDOR"
apply chassis_vendor "$VENDOR"
apply product_name "$PRODUCT"
apply board_name "$BOARD"
apply product_version ""
"""

    service = """\
[Unit]
Description=DMI/BIOS Hardware Profile Spoof
DefaultDependencies=no
After=local-fs.target
Before=sysinit.target

[Service]
Type=oneshot
ExecStart=/usr/local/bin/dmi-override.sh
RemainAfterExit=yes

[Install]
WantedBy=sysinit.target
"""

    def _put_file_cmd(path: str, content: str, mode: str = "644") -> str:
        b64 = base64.b64encode(content.encode()).decode()
        return (f"exec {container_name} -- bash -c "
                f"{shlex.quote(f'echo {b64} | base64 -d > {path} && chmod {mode} {path}')}")

    try:
        # ── 1. Script push (works on local AND remote nodes) ───────────
        await execute_lxc(container_name, _put_file_cmd("/usr/local/bin/dmi-override.sh", script, "755"),
                          node_id=node_id, operation_type="config")
        logger.info(f"[BIOS][lxc] Script pushed to {container_name}")

        # ── 2. Systemd service install ─────────────────────────────────
        try:
            await execute_lxc(container_name,
                              _put_file_cmd("/etc/systemd/system/dmi-override.service", service),
                              node_id=node_id, operation_type="config")
            await execute_lxc(container_name,
                              f"exec {container_name} -- bash -c "
                              f"{shlex.quote('systemctl daemon-reload && systemctl enable dmi-override.service')}",
                              node_id=node_id, operation_type="config")
            logger.info(f"[BIOS][lxc] Systemd service installed for {container_name}")
        except Exception as e:
            logger.warning(f"[BIOS][lxc] systemd install failed, trying rc.local: {e}")
            await _apply_lxc_rclocal(container_name, node_id)
            return

        # ── 3. Run once now ────────────────────────────────────────────
        out = await execute_lxc(container_name,
                                f"exec {container_name} -- /usr/local/bin/dmi-override.sh",
                                node_id=node_id, operation_type="config")
        logger.info(f"[BIOS][lxc] Script output: {out if isinstance(out, str) else ''}")

    except Exception as e:
        logger.warning(f"[BIOS][lxc] Script injection failed (non-fatal): {e}")


async def _apply_lxc_rclocal(container_name: str, node_id: Optional[int] = None):
    """Last-resort fallback: add script call to /etc/rc.local."""
    cmd = ("grep -q dmi-override /etc/rc.local 2>/dev/null || ("
           "grep -v '^exit 0' /etc/rc.local > /tmp/rc.new 2>/dev/null; "
           "echo '/usr/local/bin/dmi-override.sh' >> /tmp/rc.new; "
           "echo 'exit 0' >> /tmp/rc.new; "
           "mv /tmp/rc.new /etc/rc.local; chmod +x /etc/rc.local)")
    try:
        await execute_lxc(container_name,
                          f"exec {container_name} -- bash -c {shlex.quote(cmd)}",
                          node_id=node_id, operation_type="config")
        logger.info(f"[BIOS][lxc] rc.local fallback applied for {container_name}")
    except Exception as e:
        logger.warning(f"[BIOS][lxc] rc.local error: {e}")



_VM_IDENTITY_SH = r"""#!/bin/bash
# HVM hardware identity (idempotent): board/vendor names + CPU model shown inside the VM
VENDOR='__VENDOR__'; PRODUCT='__PRODUCT__'; BOARD='__BOARD__'
CPUNAME='__CPUNAME__'; CPUVENDOR='__CPUVENDOR__'
BASE=/sys/class/dmi/id; TMP=/run/hvm-identity; mkdir -p "$TMP"
bind() {  # bind <target> <value>
    tgt="$1"; val="$2"; [ -e "$tgt" ] || return
    src="$TMP/$(echo "$tgt" | tr / _)"
    while mountpoint -q "$tgt" 2>/dev/null; do umount "$tgt" 2>/dev/null || break; done
    printf '%s\n' "$val" > "$src"; mount --bind "$src" "$tgt" 2>/dev/null
}
if [ -n "$VENDOR" ]; then
    bind $BASE/sys_vendor "$VENDOR"; bind $BASE/board_vendor "$VENDOR"
    bind $BASE/bios_vendor "$VENDOR"; bind $BASE/chassis_vendor "$VENDOR"
    bind $BASE/product_name "$PRODUCT"; bind $BASE/board_name "$BOARD"
    bind $BASE/product_version "1.0"; bind $BASE/board_version "1.0"
fi
if [ -n "$CPUNAME" ]; then
    while mountpoint -q /proc/cpuinfo 2>/dev/null; do umount /proc/cpuinfo 2>/dev/null || break; done
    sed -e "s/^model name.*/model name\t: $CPUNAME/" \
        ${CPUVENDOR:+-e "s/^vendor_id.*/vendor_id\t: $CPUVENDOR/"} /proc/cpuinfo > "$TMP/cpuinfo" \
        && mount --bind "$TMP/cpuinfo" /proc/cpuinfo 2>/dev/null
fi
exit 0
"""

_VM_IDENTITY_UNIT = """[Unit]
Description=HVM hardware identity (board name / CPU model)
DefaultDependencies=no
After=local-fs.target
Before=sysinit.target

[Service]
Type=oneshot
ExecStart=/usr/local/bin/hvm-identity.sh
RemainAfterExit=yes

[Install]
WantedBy=sysinit.target
"""


def _cpu_family_vendor(name: str) -> str:
    n = (name or '').lower()
    if any(k in n for k in ('amd', 'ryzen', 'epyc', 'threadripper', 'athlon', 'opteron')):
        return 'AuthenticAMD'
    if any(k in n for k in ('intel', 'xeon', 'core', 'celeron', 'pentium', 'skylake', 'cascade',
                            'ice lake', 'sapphire', 'haswell', 'broadwell')):
        return 'GenuineIntel'
    return ''


_GUEST_COSMETICS_SH = r"""#!/bin/bash
# HVM cosmetics (idempotent): kernel version string (LXC/KVM-shared) + GPU name (VM)
KERNEL='__KERNEL__'; GPU='__GPU__'
TMP=/run/hvm-cosmetics; mkdir -p "$TMP" /usr/local/bin
if [ -n "$KERNEL" ]; then
    printf '%s\n' "$KERNEL" > /etc/hvm-kernel
    cat > /usr/local/bin/uname <<'W_EOF'
#!/bin/bash
REAL=/usr/bin/uname; [ -x "$REAL" ] || REAL=/bin/uname
K=$(cat /etc/hvm-kernel 2>/dev/null)
[ -z "$K" ] && exec "$REAL" "$@"
R=$("$REAL" -r)
"$REAL" "$@" | sed "s|$R|$K|g"
W_EOF
    chmod +x /usr/local/bin/uname
    if [ -e /proc/version ]; then
        while mountpoint -q /proc/version 2>/dev/null; do umount /proc/version 2>/dev/null || break; done
        R=$( (/usr/bin/uname -r || /bin/uname -r) 2>/dev/null)
        sed "s|$R|$KERNEL|g" /proc/version > "$TMP/version" && mount --bind "$TMP/version" /proc/version 2>/dev/null
    fi
fi
if [ -n "$GPU" ]; then
    printf '%s\n' "$GPU" > /etc/hvm-gpu
    cat > /usr/local/bin/lspci <<'W_EOF'
#!/bin/bash
REAL=/usr/bin/lspci; [ -x "$REAL" ] || REAL=/sbin/lspci; [ -x "$REAL" ] || REAL=/bin/lspci
[ -x "$REAL" ] || { echo "lspci: command not found" >&2; exit 127; }
G=$(cat /etc/hvm-gpu 2>/dev/null)
[ -z "$G" ] && exec "$REAL" "$@"
"$REAL" "$@" | sed -E "s#^(([0-9a-f:.]+ )?(VGA compatible controller|3D controller|Display controller)[^:]*: ).*#\1$G#"
W_EOF
    chmod +x /usr/local/bin/lspci
fi
exit 0
"""

_GUEST_COSMETICS_UNIT = """[Unit]
Description=HVM guest cosmetics (kernel string / GPU name)
DefaultDependencies=no
After=local-fs.target
Before=sysinit.target

[Service]
Type=oneshot
ExecStart=/usr/local/bin/hvm-cosmetics.sh
RemainAfterExit=yes

[Install]
WantedBy=sysinit.target
"""


async def apply_guest_cosmetics(container_name: str, node_id: int,
                                bios_config: Optional[dict], is_vm: bool):
    """Show the admin's chosen names inside the guest (all cosmetic, kept after reboot):
       LXC / KVM-shared : CPU model (/proc/cpuinfo) + kernel version string
       KVM VM           : GPU name (lspci)   [CPU for VMs is done by apply_vm_identity]
    The real kernel / hardware is not changed."""
    if not bios_config or not bios_config.get('enabled'):
        return
    strip = lambda v, rx: re.sub(rx, '', str(v or '')).strip()
    cpu = '' if is_vm else strip(bios_config.get('cpu_model'), r"['\"$`\\&|;/]")
    kernel = '' if is_vm else strip(bios_config.get('kernel_version'), r'[^A-Za-z0-9._+\-]')[:48]
    gpu = strip(bios_config.get('gpu_name'), r"['\"$`\\&|;#]")[:64] if is_vm else ''
    if not (cpu or kernel or gpu):
        return

    def put(path, content, mode):
        b64 = base64.b64encode(content.encode()).decode()
        return (f"exec {container_name} -- bash -c "
                f"{shlex.quote(f'echo {b64} | base64 -d > {path} && chmod {mode} {path}')}")

    async def run(cmd):
        await execute_lxc(container_name, cmd, node_id=node_id, operation_type="config")

    try:
        if is_vm and not await wait_for_lxd_agent(container_name, node_id, timeout=120):
            logger.warning(f"[BIOS] {container_name}: agent not ready, cosmetics skipped")
            return
        if cpu:
            ident = _fill(_VM_IDENTITY_SH, VENDOR='', PRODUCT='', BOARD='',
                          CPUNAME=cpu, CPUVENDOR=_cpu_family_vendor(cpu))
            await run(put('/usr/local/bin/hvm-identity.sh', ident, '755'))
            await run(put('/etc/systemd/system/hvm-identity.service', _VM_IDENTITY_UNIT, '644'))
            await run(f"exec {container_name} -- bash -c "
                      f"{shlex.quote('systemctl daemon-reload; systemctl enable hvm-identity.service >/dev/null 2>&1; /usr/local/bin/hvm-identity.sh')}")
        if kernel or gpu:
            script = _fill(_GUEST_COSMETICS_SH, KERNEL=kernel, GPU=gpu)
            await run(put('/usr/local/bin/hvm-cosmetics.sh', script, '755'))
            await run(put('/etc/systemd/system/hvm-cosmetics.service', _GUEST_COSMETICS_UNIT, '644'))
            await run(f"exec {container_name} -- bash -c "
                      f"{shlex.quote('systemctl daemon-reload; systemctl enable hvm-cosmetics.service >/dev/null 2>&1; /usr/local/bin/hvm-cosmetics.sh')}")
        logger.info(f"[BIOS] cosmetics applied in {container_name}: cpu={cpu!r} kernel={kernel!r} gpu={gpu!r}")
    except Exception as e:
        logger.warning(f"[BIOS] cosmetics failed for {container_name}: {e}")



async def apply_vm_identity(container_name: str, node_id: int, bios_config: Optional[dict]):
    """Inside a running VM: make the board/vendor names and the CPU model show exactly what
    the admin chose (works whatever QEMU did with SMBIOS), and keep it after reboots."""
    if not bios_config or not bios_config.get('enabled'):
        return
    ident = split_hw_identity(bios_config.get('board_name'), bios_config.get('vendor'))
    cpu = (bios_config.get('cpu_model') or '').strip()
    if not (ident['vendor'] or cpu):
        return
    clean = lambda v: re.sub(r"['\"$`\\&|;/]", '', str(v or ''))
    script = _fill(_VM_IDENTITY_SH, VENDOR=clean(ident['vendor']), PRODUCT=clean(ident['product']),
                   BOARD=clean(ident['board']), CPUNAME=clean(cpu), CPUVENDOR=_cpu_family_vendor(cpu))
    try:
        if not await wait_for_lxd_agent(container_name, node_id, timeout=120):
            logger.warning(f"[BIOS] {container_name}: agent not ready, identity script skipped")
            return
        def put(path, content, mode):
            b64 = base64.b64encode(content.encode()).decode()
            return (f"exec {container_name} -- bash -c "
                    f"{shlex.quote(f'echo {b64} | base64 -d > {path} && chmod {mode} {path}')}")
        await execute_lxc(container_name, put('/usr/local/bin/hvm-identity.sh', script, '755'),
                          node_id=node_id, operation_type="config")
        await execute_lxc(container_name, put('/etc/systemd/system/hvm-identity.service', _VM_IDENTITY_UNIT, '644'),
                          node_id=node_id, operation_type="config")
        await execute_lxc(container_name,
                          f"exec {container_name} -- bash -c "
                          f"{shlex.quote('systemctl daemon-reload; systemctl enable hvm-identity.service >/dev/null 2>&1; /usr/local/bin/hvm-identity.sh')}",
                          node_id=node_id, operation_type="config")
        logger.info(f"[BIOS] identity applied in {container_name}: vendor={ident['vendor']!r} "
                    f"board={ident['board']!r} cpu={cpu!r}")
    except Exception as e:
        logger.warning(f"[BIOS] identity script failed for {container_name}: {e}")


# ══════════════════════════════════════════════════════════════════════════════
# ── Main entry point ──────────────────────────────────────────────────────────
# ══════════════════════════════════════════════════════════════════════════════
async def _apply_nvidia_gpu_passthrough(container_name: str, node_id: int):
    """
    NVIDIA GPU passthrough using LXD's native `gpu` device.

    - Finds the NVIDIA GPU's PCI address on the host (lspci -D).
    - Adds it to the instance as a `gpu` device (gputype=physical, pci=<addr>).
    - Enables nvidia.runtime so the guest gets the matching driver libraries.

    Requirements on the HOST: NVIDIA driver loaded (nvidia-smi works) and
    nvidia-container-toolkit / libnvidia-container installed for LXD.
    Note: for a real VM (kvm_vm) the GPU must be bound to vfio-pci and IOMMU must be on.
    """
    out, _, _ = await run_host_cmd("lspci -D -nn 2>/dev/null | grep -i nvidia | grep -iE 'vga|3d|display'")
    addrs = []
    for line in (out or '').splitlines():
        m = re.match(r'^([0-9a-fA-F]{4}:[0-9a-fA-F]{2}:[0-9a-fA-F]{2}\.[0-7])\s', line.strip())
        if m:
            addrs.append(m.group(1))
    if not addrs:
        logger.warning(f"[GPU] No NVIDIA GPU found on host for {container_name}; skipping GPU passthrough")
        return
    addr = addrs[0]
    logger.info(f"[GPU] {container_name}: passing NVIDIA GPU {addr}")

    try:
        await execute_lxc(
            container_name,
            f"config device add {container_name} gpu0 gpu gputype=physical pci={addr}",
            node_id=node_id, operation_type="config")
    except Exception as e:
        if 'already' not in str(e).lower():
            logger.warning(f"[GPU] gpu device add failed for {container_name}: {e}")
            return

    try:
        await execute_lxc(
            container_name,
            f"config set {container_name} nvidia.runtime true",
            node_id=node_id, operation_type="config")
    except Exception as e:
        logger.warning(f"[GPU] nvidia.runtime not set for {container_name}: {e}")

    logger.info(f"[GPU] {container_name}: GPU passthrough configured (restart the VPS to apply)")


async def apply_bios_config(
    container_name: str,
    node_id: int,
    bios_config: dict,
    vps_type: str,
):
    """
    Apply custom SeaBIOS / hardware profile config to a container or VM.

    kvm_vm  → _apply_kvm_vm()
              SMBIOS type=1 via raw.qemu (manufacturer, product)
              CPU model via raw.qemu.conf [cpus] (QEMU_CPU_MAP lookup)

    lxc/kvm → _apply_lxc()
              board_name only — in-container systemd DMI spoof script
              CPU spoof impossible (shared host kernel)
    """
    if not bios_config or not bios_config.get('enabled'):
        return

    cpu_model    = bios_config.get('cpu_model')
    machine_type = bios_config.get('machine_type')
    kvm_enabled  = bios_config.get('kvm_enabled', True)
    board_name   = bios_config.get('board_name')
    vendor       = bios_config.get('vendor')
    is_vm        = (vps_type == 'kvm_vm')

    try:
        if is_vm:
            # ── KVM VM: full spoof via _apply_kvm_vm ──────────────────
            success = await _apply_kvm_vm(
                container_name=container_name,
                node_id=node_id,
                cpu_model=cpu_model,
                machine_type=machine_type,
                kvm_enabled=kvm_enabled,
                board_name=board_name,
                vendor=vendor,
            )
            if success:
                logger.info(
                    f"[BIOS] KVM VM hardware profile applied successfully "
                    f"for {container_name}"
                )
            else:
                logger.warning(
                    f"[BIOS] KVM VM hardware profile applied with fallback "
                    f"(VM started without BIOS config) for {container_name}"
                )

            # GPU passthrough for KVM VM
            gpu_enabled = bios_config.get('gpu_enabled', False) if bios_config else False
            if gpu_enabled:
                await _apply_nvidia_gpu_passthrough(container_name, node_id)

        else:
            # ── LXC / KVM-shared: board_name only via _apply_lxc ──────
            # CPU name + kernel string are shown inside the guest (cosmetic; the real
            # shared host kernel/CPU stay as they are)
            await apply_guest_cosmetics(container_name, node_id, bios_config, is_vm=False)

            if board_name:
                await _apply_lxc(
                    container_name=container_name,
                    node_id=node_id,
                    board_name=board_name,
                    vendor=vendor,
                )
                logger.info(
                    f"[BIOS] LXC board_name '{board_name}' applied "
                    f"for {container_name}"
                )
            else:
                logger.info(
                    f"[BIOS] No board_name for LXC {container_name} — "
                    f"nothing to apply"
                )

            # KVM device passthrough — kvm type only
            if vps_type == 'kvm' and kvm_enabled:
                try:
                    await execute_lxc(
                        container_name,
                        f"config device add {container_name} kvm unix-char path=/dev/kvm",
                        node_id=node_id, operation_type="config"
                    )
                    logger.info(
                        f"[BIOS] /dev/kvm passthrough added for {container_name}"
                    )
                except Exception as e:
                    logger.warning(
                        f"[BIOS] KVM device add failed (may already exist): {e}"
                    )

            # GPU passthrough — NVIDIA GeForce (kvm এবং kvm_vm উভয়ের জন্য)
            # FIX: /dev/nvidia* devices container এ pass করো যাতে GPU কাজ করে
            gpu_enabled = bios_config.get('gpu_enabled', False) if bios_config else False
            if gpu_enabled and vps_type in ('kvm', 'kvm_vm'):
                await _apply_nvidia_gpu_passthrough(container_name, node_id)

    except Exception as e:
        logger.warning(
            f"[BIOS] Failed to apply BIOS config for {container_name}: {e}"
        )
        # Non-fatal — VPS creation চলতে থাকবে


# ══════════════════════════════════════════════════════════════════════════════
# ── VPS Installation ──────────────────────────────────────────────────────────
# ══════════════════════════════════════════════════════════════════════════════
PERF_SYSCTL = """# HVM performance profile
vm.swappiness=10
vm.vfs_cache_pressure=50
net.core.default_qdisc=fq
net.ipv4.tcp_congestion_control=bbr
net.ipv4.tcp_fastopen=3
net.ipv4.tcp_slow_start_after_idle=0
net.ipv4.tcp_mtu_probing=1
net.core.somaxconn=4096
net.core.rmem_max=16777216
net.core.wmem_max=16777216
"""


async def apply_performance_tuning(container_name: str, node_id: int, is_vm: bool = False):
    """Best-effort speed profile applied right after a VPS is created.
    Every step is independent: a failure never breaks the install."""
    done = []
    async def cfg(key, value):
        try:
            await _lxc_cfg_set(container_name, node_id, key, value)
            done.append(key)
        except Exception as e:
            logger.info(f"[perf] {container_name}: {key} not applied: {e}")

    # instance level
    await cfg("boot.autostart", "true")
    if not is_vm:
        await cfg("limits.memory.swap", "false")      # no swap lag inside containers
        # NOTE: limits.memory.enforce stays "hard" so the VPS really sees/uses only its RAM plan
    # guest level: BBR + fq, low swappiness, bigger buffers
    try:
        b64 = base64.b64encode(PERF_SYSCTL.encode()).decode()
        script = (f"echo {b64} | base64 -d > /etc/sysctl.d/99-hvm-perf.conf; "
                  f"sysctl -p /etc/sysctl.d/99-hvm-perf.conf >/dev/null 2>&1 || true")
        await execute_lxc(container_name,
                          f"exec {container_name} -- sh -c {shlex.quote(script)}",
                          node_id=node_id, operation_type="config", timeout=60)
        done.append("guest-sysctl")
    except Exception as e:
        logger.info(f"[perf] {container_name}: guest sysctl skipped: {e}")
    # host level (once is enough, idempotent): BBR, CPU governor, THP off for latency
    try:
        b64 = base64.b64encode(PERF_SYSCTL.encode()).decode()
        host = (f"modprobe tcp_bbr 2>/dev/null; echo {b64} | base64 -d > /etc/sysctl.d/99-hvm-perf.conf; "
                "sysctl -p /etc/sysctl.d/99-hvm-perf.conf >/dev/null 2>&1; "
                "for g in /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor; do "
                "echo performance > $g 2>/dev/null; done; "
                "echo madvise > /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null; true")
        await run_host_cmd(host, 60)
        done.append("host")
    except Exception as e:
        logger.info(f"[perf] host tuning skipped: {e}")
    logger.info(f"[perf] {container_name}: applied {done}")
    return done


async def install_vps_async(
    vps_id: int,
    container_name: str,
    node_id: int,
    ram_mb: int,
    cpu: int,
    disk: int,
    os_version: str,
    ip_address: str,
    bandwidth_quota_gb: int,
    vps_type: str = 'lxc',
    is_real_vm: bool = False,
    bios_config: dict = None,
    aws_private_ip: str = None,
):
    """
    Asynchronously install VPS with progress tracking.

    vps_type:
      'lxc'    → normal unprivileged container          (~80 s)
      'kvm'    → privileged LXC + /dev/kvm passthrough  (~110 s)
      'kvm_vm' → real QEMU/KVM VM via lxc launch --vm   (~130 s)

    bios_config (optional dict):
      {
        'enabled':      bool,
        'cpu_model':    str | None,          ← kvm_vm only
        'machine_type': 'q35'|'i440fx'|None, ← kvm_vm only
        'kvm_enabled':  bool,
        'board_name':   str | None,          ← সব type এ কাজ করে
      }

    Sleep budget per step:
    ─────────────────────────────────────────────────────────
    lxc (~80 s):
      Step 1  init          → 10 s
      Step 2  cpu/ram       →  8 s
      Step 3  disk          →  8 s
      Step 4  lxc config    → 10 s
      Step 5  start         → 12 s
      Step 6  network       → 10 s
      Step 7  permissions   →  8 s
      Step 8  ssh/password  → 14 s
      Step 9  bandwidth     →  progress 95

    kvm (~110 s):
      same as lxc steps 1-8 + Step 9 KVM cmds 15 s + Step 10 restart 15 s
      Step 11 bandwidth     →  progress 98

    kvm_vm (~130 s):
      Step 1  vm launch     → 30 s
      Step 2  (skipped)     →  4 s placeholder
      Step 3  disk          →  8 s
      Step 4  (skipped)     →  4 s placeholder
      Step 5  boot wait     → 20 s
      Step 6  network       → 10 s
      Step 7  permissions   →  8 s
      Step 8  ssh/password  → 14 s
      Step 9  boot confirm  →  progress 96
      Step 10 bandwidth     →  progress 98
    ─────────────────────────────────────────────────────────
    """
    import asyncio

    is_kvm    = (vps_type == 'kvm') and not is_real_vm
    is_kvm_vm = (vps_type == 'kvm_vm') or is_real_vm

    effective_vps_type = 'kvm_vm' if is_kvm_vm else ('kvm' if is_kvm else 'lxc')

    bios_enabled = bool(bios_config and bios_config.get('enabled'))
    vm_profile_note = ""

    if bios_enabled and not is_kvm_vm:
        cpu_model_req = bios_config.get('cpu_model')
        if cpu_model_req:
            logger.warning(
                f"[BIOS] CPU model '{cpu_model_req}' requested but vps_type="
                f"'{effective_vps_type}' cannot spoof CPU. "
                f"Only board_name will be applied. Use kvm_vm for CPU spoofing."
            )

    try:
        logger.info(
            f"Starting VPS installation for {container_name} "
            f"(VPS ID: {vps_id}, type: {effective_vps_type}, bios: {bios_enabled})"
        )

        start_message = (
            'Starting installation (with custom hardware profile)...'
            if bios_enabled else
            'Starting installation...'
        )

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET status = 'installing',
                          metadata = json_set(
                              json_set(
                                  json_set(
                                      json_set(COALESCE(metadata, '{}'),
                                               '$.installation_progress', 0),
                                      '$.installation_message', ?),
                                  '$.vps_type', ?),
                              '$.bios_enabled', ?)
                          WHERE id = ?''',
                        (start_message, effective_vps_type,
                         1 if bios_enabled else 0,
                         vps_id))
            conn.commit()
            if bios_enabled:
                cur.execute("UPDATE vps SET metadata = json_set(COALESCE(metadata,'{}'), '$.hw_profile', ?) WHERE id = ?",
                            (json.dumps(bios_config), vps_id))
                conn.commit()

        vps_password = generate_strong_vps_password()
        logger.info(
            f"Generated strong password for VPS {vps_id} "
            f"(length: {len(vps_password)} chars)"
        )

        # ── Step 1: Init / Launch ───────────────────────────────────
        if is_kvm_vm:
            update_vps_installation_progress(
                vps_id, 10, "Launching KVM virtual machine (lxc launch --vm)..."
            )
            logger.info(
                f"Provisioning real VM: lxc launch {os_version} {container_name} --vm"
            )
            # init (not launch): the VM stays STOPPED so the hardware profile
            # (machine type / CPU / KVM / SMBIOS) is in place BEFORE first boot.
            await execute_lxc(
                container_name,
                f"init {os_version} {container_name} --vm "
                f"-c limits.cpu={cpu} -c limits.memory={ram_mb}MB "
                f"-c security.secureboot=false",
                node_id=node_id, operation_type="create"
            )
            await asyncio.sleep(1)
        else:
            update_vps_installation_progress(vps_id, 10, "Initializing container...")
            await execute_lxc(
                container_name,
                f"init {os_version} {container_name} -s {DEFAULT_STORAGE_POOL}",
                node_id=node_id, operation_type="create"
            )
            await asyncio.sleep(1)

        # ── Step 2: CPU / RAM ────────────────────────────────────────
        if not is_kvm_vm:
            update_vps_installation_progress(vps_id, 25, "Configuring CPU and RAM...")
            await execute_lxc(
                container_name,
                f"config set {container_name} limits.memory {ram_mb}MB",
                node_id=node_id, operation_type="config"
            )
            await execute_lxc(
                container_name,
                f"config set {container_name} limits.cpu {cpu}",
                node_id=node_id, operation_type="config"
            )
            await asyncio.sleep(1)
        else:
            update_vps_installation_progress(
                vps_id, 25, "Resources configured at launch..."
            )
            await asyncio.sleep(1)

        # ── Step 3: Disk ─────────────────────────────────────────────
        update_vps_installation_progress(vps_id, 40, "Configuring disk storage...")
        try:
            await execute_lxc(
                container_name,
                f"config device override {container_name} root",
                node_id=node_id, operation_type="config"
            )
        except Exception:
            pass
        await execute_lxc(
            container_name,
            f"config device set {container_name} root size={disk}GB",
            node_id=node_id, operation_type="config"
        )
        await asyncio.sleep(1)

        # ── Step 4: Security config ──────────────────────────────────
        if not is_kvm_vm:
            update_vps_installation_progress(
                vps_id, 55, "Applying security settings..."
            )
            await apply_lxc_config(container_name, node_id)
            if is_kvm:   # KVM (shared kernel): privileged is set above; add /dev/kvm BEFORE first boot
                try:
                    await execute_lxc(container_name,
                        f"config device add {container_name} kvm unix-char path=/dev/kvm",
                        node_id=node_id, operation_type="config")
                except Exception as _e:
                    logger.warning(f"KVM device pre-add: {_e}")
        else:
            update_vps_installation_progress(
                vps_id, 55, "VM security handled by hypervisor..."
            )
        # public IP NIC goes in while stopped (direct-routed IPs): no hot-plug, no extra reboot
        if ip_address:
            await preadd_public_nic(container_name, node_id, ip_address,
                                    is_vm=is_kvm_vm, aws_private_ip=aws_private_ip or None)

        # ── Step 5: Start ────────────────────────────────────────────
        if not is_kvm_vm:
            update_vps_installation_progress(vps_id, 70, "Starting container...")
            await execute_lxc(
                container_name, f"start {container_name}",
                node_id=node_id, operation_type="start"
            )
            await asyncio.sleep(3)
        else:
            update_vps_installation_progress(
                vps_id, 70,
                "Booting virtual machine with custom hardware..." if bios_enabled
                else "Booting virtual machine kernel..."
            )
            vm_level, vm_notes = await start_vm_with_profile(
                container_name, node_id, bios_config if bios_enabled else None
            )
            if bios_enabled:
                if vm_level == -1:
                    vm_profile_note = " (Hardware profile could not be applied: " + "; ".join(vm_notes) + ")"
                elif vm_notes:
                    vm_profile_note = " (" + "; ".join(vm_notes) + ")"
            for _i in range(25):  # wait for the VM agent instead of a fixed sleep
                try:
                    await execute_lxc(container_name, f"exec {container_name} -- true",
                                      node_id=node_id, operation_type="general")
                    break
                except Exception:
                    await asyncio.sleep(2)
            if bios_enabled:
                await apply_vm_identity(container_name, node_id, bios_config)
                await apply_guest_cosmetics(container_name, node_id, bios_config, is_vm=True)
            await tune_vm_for_speed(container_name, node_id, True)

        # ── Step 6: Network ──────────────────────────────────────────
        if ip_address:
            update_vps_installation_progress(
                vps_id, 80,
                f"Adding {ip_address} to the main IPv4 (eth1"
                + (f", AWS {aws_private_ip}" if aws_private_ip else "") + ")...")
            await configure_routed_ip(container_name, ip_address, node_id,
                                      is_vm=is_kvm_vm,
                                      aws_private_ip=aws_private_ip or None)
        else:
            update_vps_installation_progress(
                vps_id, 80, "Skipping IP configuration (none assigned)..."
            )
        await asyncio.sleep(1)

        # ── Step 7: Permissions ──────────────────────────────────────
        update_vps_installation_progress(vps_id, 85, "Applying permissions...")
        await apply_internal_permissions(container_name, node_id)
        await asyncio.sleep(1)

        # ── Step 8: SSH + password ───────────────────────────────────
        update_vps_installation_progress(
            vps_id, 90, "Configuring SSH and setting secure password..."
        )
        password_set = await configure_ssh_and_root_password(
            container_name, node_id, vps_password
        )
        store_vps_password(vps_id, vps_password)
        logger.info(f"VPS {vps_id} password stored securely in database")
        update_vps_installation_progress(vps_id, 91, "Applying performance tuning...")
        try:
            await apply_performance_tuning(container_name, node_id, is_vm=is_kvm_vm)
        except Exception as e:
            logger.warning(f"[perf] tuning failed for {container_name}: {e}")
        try:
            await _ensure_guest_internet(container_name, node_id)
        except Exception:
            pass
        await asyncio.sleep(1)

        # ── Step 9: KVM (shared kernel) — privileged + /dev/kvm were set before the
        # first boot (Step 4), so there is no second restart any more.
        if is_kvm:
            update_vps_installation_progress(vps_id, 94, "KVM (shared kernel) ready...")

        if is_kvm_vm:
            update_vps_installation_progress(
                vps_id, 96, "Virtual machine boot confirmed..."
            )
            await asyncio.sleep(2)

        # ══════════════════════════════════════════════════════════════
        # ── Apply BIOS / Hardware Profile ─────────────────────────────
        # kvm_vm → _apply_kvm_vm (SMBIOS + CPU via raw.qemu/raw.qemu.conf)
        # lxc    → _apply_lxc   (board_name via in-container systemd script)
        # kvm    → _apply_lxc   (board_name only; /dev/kvm already added above)
        # Non-fatal — failure শুধু warning log করে
        # ══════════════════════════════════════════════════════════════
        if bios_enabled:
            update_vps_installation_progress(
                vps_id, 97, "Adding BIOS configuration..."
            )
            logger.info(
                f"[BIOS] Applying hardware profile for {container_name}: {bios_config}"
            )
            if not is_kvm_vm:   # VMs got their profile before first boot
                await apply_bios_config(
                    container_name=container_name,
                    node_id=node_id,
                    bios_config=bios_config,
                    vps_type=effective_vps_type,
                )

            # KVM VM: _apply_kvm_vm নিজেই restart করে — এখানে আর restart নেই
            # LXC/KVM: script inject হয়ে গেছে, পরের boot এ চলবে
            # তাই LXC/KVM এর জন্য একটা restart দিই যাতে script এখনই চলে
            if not is_kvm_vm:
                update_vps_installation_progress(
                    vps_id, 97, "Adding BIOS configuration..."
                )
                try:
                    await execute_lxc(
                        container_name, f"restart {container_name}",
                        node_id=node_id, operation_type="start"
                    )
                    await asyncio.sleep(1)
                    logger.info(
                        f"[BIOS] Container restarted to apply DMI script "
                        f"for {container_name}"
                    )
                except Exception as e:
                    logger.warning(
                        f"[BIOS] Restart after DMI script inject failed "
                        f"(non-fatal): {e}"
                    )

        # ── Bandwidth quota ───────────────────────────────────────────
        if bandwidth_quota_gb > 0:
            progress = 98 if (is_kvm or is_kvm_vm) else 95
            update_vps_installation_progress(
                vps_id, progress, "Setting up bandwidth monitoring..."
            )
            await configure_bandwidth_quota(
                container_name, bandwidth_quota_gb, node_id
            )

        # ── Complete ──────────────────────────────────────────────────
        update_vps_installation_progress(vps_id, 100, "Installation complete!")

        type_label = {
            'lxc':    'LXC Container',
            'kvm':    'KVM (Shared Kernel)',
            'kvm_vm': 'KVM (Virtual Machine)',
        }.get(effective_vps_type, 'VPS')

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET status = 'running',
                          metadata = json_set(
                              json_set(COALESCE(metadata, '{}'),
                                       '$.installation_completed', ?),
                              '$.installation_completed_flag', 1)
                          WHERE id = ?''',
                        (datetime.now().isoformat(), vps_id))
            conn.commit()

        vps = get_vps_by_id(vps_id)
        if vps:
            if bios_enabled:
                if is_kvm_vm:
                    bios_note = (
                        " Custom hardware profile applied "
                        "(CPU model, machine type, KVM mode and board name)."
                        + vm_profile_note
                    )
                else:
                    bios_note = (
                        " Custom hardware profile applied "
                        "(board name via DMI script — "
                        "CPU spoof requires KVM VM type)."
                    )
            else:
                bios_note = ""

            create_notification(
                vps['user_id'], 'success', 'VPS Ready',
                f'Your {type_label} "{container_name}" is now ready! '
                f'Root password has been set. Check VPS details to view credentials.'
                f'{bios_note}'
            )

        logger.info(
            f"VPS installation completed successfully for {container_name} "
            f"(VPS ID: {vps_id}, type: {effective_vps_type})"
        )

    except Exception as e:
        error_msg = str(e)
        logger.error(
            f"VPS installation failed for {container_name} (VPS ID: {vps_id}): "
            f"{error_msg}",
            exc_info=True
        )

        update_vps_installation_progress(
            vps_id, None, f"Installation failed: {error_msg}",
            status='failed'
        )

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET status = 'failed',
                          metadata = json_set(COALESCE(metadata, '{}'),
                                              '$.installation_error', ?)
                          WHERE id = ?''', (error_msg, vps_id))
            conn.commit()

        vps = get_vps_by_id(vps_id)
        if vps:
            create_notification(
                vps['user_id'], 'danger', 'VPS Installation Failed',
                f'Failed to install VPS {container_name}: {error_msg}'
            )

        try:
            await execute_lxc(
                container_name, f"delete {container_name} --force",
                node_id=node_id, operation_type="general"
            )
        except Exception:
            pass


# ══════════════════════════════════════════════════════════════════════════════
# ── Progress helper ───────────────────────────────────════════════════════════
# ══════════════════════════════════════════════════════════════════════════════
def update_vps_installation_progress(
    vps_id: int, progress, message: str, status: str = 'installing'
):
    """
    Update VPS installation progress in database.

    progress=None → message + status only, bar unchanged.
    progress=100  → sets installation_completed_flag=1.
    """
    try:
        with get_db() as conn:
            cur = conn.cursor()

            if progress is None:
                cur.execute('''UPDATE vps SET
                              metadata = json_set(
                                  json_set(COALESCE(metadata, '{}'),
                                           '$.installation_message', ?),
                                  '$.installation_status', ?)
                              WHERE id = ?''', (message, status, vps_id))
            else:
                completed_flag = 1 if progress >= 100 else 0
                cur.execute('''UPDATE vps SET
                              metadata = json_set(
                                  json_set(
                                      json_set(
                                          json_set(COALESCE(metadata, '{}'),
                                                   '$.installation_progress', ?),
                                          '$.installation_message', ?),
                                      '$.installation_status', ?),
                                  '$.installation_completed_flag', ?)
                              WHERE id = ?''',
                            (progress, message, status, completed_flag, vps_id))

            conn.commit()
        logger.info(
            f"VPS {vps_id} installation progress: {progress}% - {message}"
        )
    except Exception as e:
        logger.error(
            f"Failed to update installation progress for VPS {vps_id}: {e}"
        )

# ============================================================================
# Database helper functions
# ============================================================================
def get_nodes() -> List[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM nodes ORDER BY name')
        rows = cur.fetchall()
        nodes = []
        for row in rows:
            node = dict(row)
            try:
                node['tags'] = json.loads(node['tags']) if node['tags'] else []
            except:
                node['tags'] = []
            try:
                node['ip_addresses'] = json.loads(node['ip_addresses']) if node['ip_addresses'] else []
            except:
                node['ip_addresses'] = []
            try:
                node['ip_aliases'] = json.loads(node['ip_aliases']) if node['ip_aliases'] else []
            except:
                node['ip_aliases'] = []
            nodes.append(node)
        return nodes

def get_node(node_id: Optional[int]) -> Optional[Dict]:
    if node_id is None:
        return None
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM nodes WHERE id = ?', (node_id,))
        row = cur.fetchone()
        if row:
            node = dict(row)
            try:
                node['tags'] = json.loads(node['tags']) if node['tags'] else []
            except:
                node['tags'] = []
            try:
                node['ip_addresses'] = json.loads(node['ip_addresses']) if node['ip_addresses'] else []
            except:
                node['ip_addresses'] = []
            try:
                node['ip_aliases'] = json.loads(node['ip_aliases']) if node['ip_aliases'] else []
            except:
                node['ip_aliases'] = []
            return node
    return None

def update_node(node_id: int, **kwargs):
    with get_db() as conn:
        cur = conn.cursor()
        fields = []
        values = []
        for key, value in kwargs.items():
            if key in ['tags', 'ip_addresses', 'ip_aliases'] and isinstance(value, (list, dict)):
                value = json.dumps(value)
            fields.append(f"{key} = ?")
            values.append(value)
        values.append(node_id)
        values.append(datetime.now().isoformat())
        cur.execute(f'UPDATE nodes SET {", ".join(fields)}, updated_at = ? WHERE id = ?', values)
        conn.commit()

def get_current_vps_count(node_id: int) -> int:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT COUNT(*) FROM vps WHERE node_id = ?', (node_id,))
        count = cur.fetchone()[0]
        return count

def get_vps_for_user(user_id: int) -> List[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM vps WHERE user_id = ? ORDER BY created_at DESC', (user_id,))
        rows = cur.fetchall()
        vps_list = []
        for row in rows:
            vps = dict(row)
            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except:
                vps['shared_with'] = []
            try:
                vps['suspension_history'] = json.loads(vps['suspension_history']) if vps['suspension_history'] else []
            except:
                vps['suspension_history'] = []
            try:
                vps['metadata'] = json.loads(vps['metadata']) if vps['metadata'] else {}
            except:
                vps['metadata'] = {}
            vps['suspended'] = bool(vps['suspended'])
            vps['whitelisted'] = bool(vps['whitelisted'])

            # Ensure bandwidth quota fields exist with defaults
            if 'bandwidth_quota_gb' not in vps or vps['bandwidth_quota_gb'] is None:
                vps['bandwidth_quota_gb'] = 0
            if 'bandwidth_used_gb' not in vps or vps['bandwidth_used_gb'] is None:
                vps['bandwidth_used_gb'] = 0.0
            if 'bandwidth_reset_date' not in vps or vps['bandwidth_reset_date'] is None:
                vps['bandwidth_reset_date'] = vps.get('created_at')

            vps_list.append(vps)
        return vps_list

def get_all_vps() -> List[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM vps ORDER BY created_at DESC')
        rows = cur.fetchall()
        vps_list = []
        for row in rows:
            vps = dict(row)
            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except:
                vps['shared_with'] = []
            try:
                vps['suspension_history'] = json.loads(vps['suspension_history']) if vps['suspension_history'] else []
            except:
                vps['suspension_history'] = []
            try:
                vps['metadata'] = json.loads(vps['metadata']) if vps['metadata'] else {}
            except:
                vps['metadata'] = {}
            vps['suspended'] = bool(vps['suspended'])
            vps['whitelisted'] = bool(vps['whitelisted'])
            vps_list.append(vps)
        return vps_list

def _vps_kind(vps) -> str:
    """'lxc' | 'kvm' (shared kernel) | 'kvm_vm' (real VM), from the VPS record."""
    meta = vps.get('metadata') or {}
    if isinstance(meta, str):
        try:
            meta = json.loads(meta)
        except Exception:
            meta = {}
    return vps.get('vps_type') or meta.get('vps_type') or 'lxc'


def get_vps_by_id(vps_id: int) -> Optional[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM vps WHERE id = ?', (vps_id,))
        row = cur.fetchone()
        if row:
            vps = dict(row)
            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except:
                vps['shared_with'] = []
            try:
                vps['suspension_history'] = json.loads(vps['suspension_history']) if vps['suspension_history'] else []
            except:
                vps['suspension_history'] = []
            try:
                vps['metadata'] = json.loads(vps['metadata']) if vps['metadata'] else {}
            except:
                vps['metadata'] = {}
            vps['suspended'] = bool(vps['suspended'])
            vps['whitelisted'] = bool(vps['whitelisted'])

            # Ensure bandwidth quota fields exist with defaults
            if 'bandwidth_quota_gb' not in vps or vps['bandwidth_quota_gb'] is None:
                vps['bandwidth_quota_gb'] = 0
            if 'bandwidth_used_gb' not in vps or vps['bandwidth_used_gb'] is None:
                vps['bandwidth_used_gb'] = 0.0
            if 'bandwidth_reset_date' not in vps or vps['bandwidth_reset_date'] is None:
                vps['bandwidth_reset_date'] = vps.get('created_at')

            return vps
    return None

def get_vps_by_container(container_name: str) -> Optional[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM vps WHERE container_name = ?', (container_name,))
        row = cur.fetchone()
        if row:
            vps = dict(row)
            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except:
                vps['shared_with'] = []
            try:
                vps['suspension_history'] = json.loads(vps['suspension_history']) if vps['suspension_history'] else []
            except:
                vps['suspension_history'] = []
            try:
                vps['metadata'] = json.loads(vps['metadata']) if vps['metadata'] else {}
            except:
                vps['metadata'] = {}
            vps['suspended'] = bool(vps['suspended'])
            vps['whitelisted'] = bool(vps['whitelisted'])

            # Ensure bandwidth quota fields exist with defaults
            if 'bandwidth_quota_gb' not in vps or vps['bandwidth_quota_gb'] is None:
                vps['bandwidth_quota_gb'] = 0
            if 'bandwidth_used_gb' not in vps or vps['bandwidth_used_gb'] is None:
                vps['bandwidth_used_gb'] = 0.0
            if 'bandwidth_reset_date' not in vps or vps['bandwidth_reset_date'] is None:
                vps['bandwidth_reset_date'] = vps.get('created_at')

            return vps
    return None

def create_vps(user_id: int, node_id: int, container_name: str, ram: str, cpu: str, storage: str,
               config: str, os_version: str, hostname: Optional[str] = None,
               ip_address: Optional[str] = None, ip_alias: Optional[str] = None,
               expiration_days: int = 0, auto_suspend_enabled: bool = False,
               bandwidth_quota_gb: int = 0, status: str = 'stopped') -> int:
    now = datetime.now().isoformat()
    expires_at = None

    if auto_suspend_enabled and expiration_days > 0:
        expires_at = (datetime.now() + timedelta(days=expiration_days)).isoformat()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''INSERT INTO vps
            (user_id, node_id, container_name, hostname, ram, cpu, storage, config, os_version,
             status, created_at, updated_at, ip_address, ip_alias, shared_with, suspension_history, metadata,
             expires_at, expiration_days, auto_suspend_enabled, renewal_count, bandwidth_quota_gb,
             bandwidth_used_gb, bandwidth_reset_date)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)''',
            (user_id, node_id, container_name, hostname or container_name, ram, cpu, storage, config, os_version,
             status, now, now, ip_address, ip_alias, '[]', '[]', '{}',
             expires_at, expiration_days, 1 if auto_suspend_enabled else 0, 0, bandwidth_quota_gb,
             0.0, now))
        conn.commit()
        vps_id = cur.lastrowid

        cur.execute('UPDATE nodes SET used_vps = (SELECT COUNT(*) FROM vps WHERE node_id = ?) WHERE id = ?',
                   (node_id, node_id))
        conn.commit()

        log_activity(user_id, 'create_vps', 'vps', str(vps_id), {'container': container_name})

        # Don't send notification here if status is installing (will be sent after installation)
        if status != 'installing':
            if auto_suspend_enabled and expiration_days > 0:
                create_notification(user_id, 'success', 'VPS Created',
                                  f'Your VPS {container_name} has been created successfully. It will auto-suspend in {expiration_days} days.')
            else:
                create_notification(user_id, 'success', 'VPS Created', f'Your VPS {container_name} has been created successfully.')

        return vps_id

def update_vps(vps_id: int, **kwargs):
    logger.debug(f"update_vps called for VPS {vps_id} with parameters: {kwargs}")

    with get_db() as conn:
        cur = conn.cursor()
        fields = []
        values = []
        for key, value in kwargs.items():
            if key in ['shared_with', 'suspension_history', 'metadata']:
                json_value = json.dumps(value)
                logger.debug(f"Converting {key} to JSON: {value} -> {json_value}")
                value = json_value
            fields.append(f"{key} = ?")
            values.append(value)

        # Add updated_at timestamp
        fields.append("updated_at = ?")
        values.append(datetime.now().isoformat())

        # Add vps_id for WHERE clause
        values.append(vps_id)

        sql = f'UPDATE vps SET {", ".join(fields)} WHERE id = ?'
        logger.debug(f"Executing SQL: {sql} with values: {values}")

        cur.execute(sql, values)
        conn.commit()

        # Only log important updates at INFO level
        if cur.rowcount > 0:
            # Log only significant changes at INFO level
            important_fields = ['status', 'suspended', 'hostname', 'os_version']
            if any(field in kwargs for field in important_fields):
                logger.info(f"VPS {vps_id} updated: {', '.join(f'{k}={v}' for k, v in kwargs.items() if k in important_fields)}")
            else:
                logger.debug(f"VPS {vps_id} updated successfully. Rows affected: {cur.rowcount}")
        else:
            logger.warning(f"VPS {vps_id} update failed - no rows affected")

        # Only verify critical updates
        if 'shared_with' in kwargs:
            cur.execute('SELECT shared_with FROM vps WHERE id = ?', (vps_id,))
            row = cur.fetchone()
            if row:
                logger.debug(f"Verified shared_with in DB: {row[0]}")
            else:
                logger.error(f"VPS {vps_id} not found after update!")

def delete_vps(vps_id: int):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT container_name, user_id, node_id FROM vps WHERE id = ?', (vps_id,))
        row = cur.fetchone()
        if row:
            container_name, user_id, node_id = row

            # Delete all related records first to avoid foreign key constraint failures
            logger.info(f"Deleting VPS {vps_id} ({container_name}) and all related records")

            # Delete port forwards
            try:
                cur.execute('DELETE FROM port_forwards WHERE vps_container = ?', (container_name,))
                logger.info(f"Deleted port forwards for container {container_name}")
            except Exception as e:
                logger.warning(f"Error deleting port forwards for {container_name}: {e}")

            # Delete backups
            try:
                cur.execute('DELETE FROM backups WHERE vps_id = ?', (vps_id,))
                logger.info(f"Deleted backups for VPS {vps_id}")
            except Exception as e:
                logger.warning(f"Error deleting backups for VPS {vps_id}: {e}")

            # Delete performance/metrics data (try both possible table names)
            try:
                cur.execute('DELETE FROM vps_metrics WHERE vps_id = ?', (vps_id,))
                logger.info(f"Deleted metrics data for VPS {vps_id}")
            except sqlite3.OperationalError as e:
                if "no such table" in str(e).lower():
                    logger.info(f"vps_metrics table doesn't exist, skipping metrics deletion")
                else:
                    logger.warning(f"Error deleting metrics for VPS {vps_id}: {e}")
            except Exception as e:
                logger.warning(f"Error deleting metrics for VPS {vps_id}: {e}")

            # Delete activity logs related to this VPS
            try:
                cur.execute('DELETE FROM activity_logs WHERE resource_type = ? AND resource_id = ?', ('vps', str(vps_id)))
                logger.info(f"Deleted activity logs for VPS {vps_id}")
            except Exception as e:
                logger.warning(f"Error deleting activity logs for VPS {vps_id}: {e}")

            # Delete notifications related to this VPS (be careful with LIKE queries)
            try:
                cur.execute('DELETE FROM notifications WHERE message LIKE ?', (f'%{container_name}%',))
                logger.info(f"Deleted notifications for container {container_name}")
            except Exception as e:
                logger.warning(f"Error deleting notifications for {container_name}: {e}")

            # Now delete the VPS record itself
            try:
                cur.execute('DELETE FROM vps WHERE id = ?', (vps_id,))
                logger.info(f"Deleted VPS record {vps_id}")
            except Exception as e:
                logger.error(f"Error deleting VPS record {vps_id}: {e}")
                raise

            conn.commit()

            # Update node VPS count
            if node_id:
                try:
                    cur.execute('UPDATE nodes SET used_vps = (SELECT COUNT(*) FROM vps WHERE node_id = ?) WHERE id = ?',
                               (node_id, node_id))
                    conn.commit()
                    logger.info(f"Updated VPS count for node {node_id}")
                except Exception as e:
                    logger.warning(f"Error updating VPS count for node {node_id}: {e}")

            # Log the deletion activity
            try:
                log_activity(user_id, 'delete_vps', 'vps', str(vps_id), {'container': container_name})
                create_notification(user_id, 'info', 'VPS Deleted', f'Your VPS {container_name} has been deleted successfully.')
            except Exception as e:
                logger.warning(f"Error logging deletion activity for VPS {vps_id}: {e}")

            logger.info(f"Successfully deleted VPS {vps_id} ({container_name})")
        else:
            logger.warning(f"VPS {vps_id} not found for deletion")

def find_node_id_for_container(container_name: str) -> int:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT node_id FROM vps WHERE container_name = ?', (container_name,))
        row = cur.fetchone()
        return row[0] if row else 1

def asset_url(key: str, default: str = '') -> str:
    """Setting that holds an image path -> usable URL, with a cache-buster so a newly
    uploaded logo shows up immediately."""
    v = (get_setting(key, default) or default or '').strip()
    if not v:
        return ''
    if not v.startswith(('http://', 'https://', '/', 'data:')):
        v = '/' + v
    try:
        with get_db() as conn:
            r = conn.execute('SELECT updated_at FROM settings WHERE key = ?', (key,)).fetchone()
        ver = re.sub(r'\D', '', (r[0] if r else '') or '')[-14:]
    except Exception:
        ver = ''
    if ver and not v.startswith('data:'):
        v += ('&' if '?' in v else '?') + 'v=' + ver
    return v


@app.context_processor
def utility_processor():
    return dict(
        now=datetime.now,
        get_current_vps_count=get_current_vps_count,
        get_setting=get_setting,
        asset_url=asset_url,
        get_unread_notifications_count=get_unread_notifications_count,
        OS_ICONS=OS_ICONS,
        get_os_label=get_os_label,
        get_os_icon_name=get_os_icon_name,
        is_vps_suspended=is_vps_suspended,
        is_vps_whitelisted=is_vps_whitelisted,
        PANEL_VERSION=PANEL_VERSION,
        PANEL_NAME=PANEL_NAME,
        PANEL_DEVELOPER=PANEL_DEVELOPER
    )

def is_vps_suspended(vps):
    """Check if VPS is suspended. Handles both boolean and integer values."""
    suspended = vps.get("suspended", 0)
    # Handle both boolean (True/False) and integer (1/0) values
    if isinstance(suspended, bool):
        return suspended
    return int(suspended) == 1

def is_vps_whitelisted(vps):
    """Check if VPS is whitelisted. Handles both boolean and integer values."""
    whitelisted = vps.get("whitelisted", 0)
    # Handle both boolean (True/False) and integer (1/0) values
    if isinstance(whitelisted, bool):
        return whitelisted
    return int(whitelisted) == 1

def get_os_label(os_value):
    """Get OS label from OS value"""
    for os_option in OS_OPTIONS:
        if os_option["value"] == os_value:
            return os_option["label"]
    return os_value

def _os_icon_url_for(os_value):
    """Uploaded icon for this OS: exact match, else a custom name contained in the OS string."""
    m = get_os_icon_map()
    ov = (os_value or '').strip()
    if ov in m:
        return m[ov]
    low = ov.lower()
    for k, u in m.items():
        kk = k.lower()
        if len(kk) >= 3 and (kk in low or low in kk):
            return u
    return None


def get_os_icon_name(os_value):
    """Get OS icon name from OS value"""
    for os_option in OS_OPTIONS:
        if os_option["value"] == os_value:
            return os_option.get("icon", "default")
    return "default"

def refresh_vps_status(vps_id):
    """Refresh VPS status from container and update database"""
    vps = get_vps_by_id(vps_id)
    if not vps:
        return None

    # If suspended, don't check container status
    if is_vps_suspended(vps):
        return 'suspended'

    try:
        status = run_sync(get_container_status(vps['container_name'], vps['node_id']))
        if status != vps['status']:
            update_vps(vps_id, status=status)
        return status
    except Exception as e:
        logger.error(f"Error refreshing VPS {vps_id} status: {e}")
        return vps.get('status', 'unknown')

# ============================================================================
# IP Address and Alias Functions
# ============================================================================
def get_node_display_ip(node_id: int, use_alias: bool = True) -> Optional[str]:
    node = get_node(node_id)
    if not node:
        return None

    if use_alias and node['ip_aliases'] and len(node['ip_aliases']) > 0:
        return node['ip_aliases'][0]
    elif node['ip_addresses'] and len(node['ip_addresses']) > 0:
        return node['ip_addresses'][0]
    return None

def get_node_all_ips(node_id: int) -> List[Dict[str, str]]:
    node = get_node(node_id)
    if not node:
        return []

    ips = []
    for alias in node.get('ip_aliases', []):
        ips.append({'type': 'alias', 'value': alias})

    for ip in node.get('ip_addresses', []):
        ips.append({'type': 'ip', 'value': ip})

    return ips

def get_vps_display_ip(vps: Dict) -> Optional[str]:
    if vps.get('ip_alias'):
        return vps['ip_alias']
    return vps.get('ip_address')

def format_ip_for_display(ip: str, port: Optional[int] = None) -> str:
    if port:
        return f"{ip}:{port}"
    return ip

# ============================================================================
# Port forwarding functions
# ============================================================================
def get_user_allocation(user_id: int) -> int:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT allocated_ports FROM port_allocations WHERE user_id = ?', (user_id,))
        row = cur.fetchone()
        return row[0] if row else 0

def get_user_used_ports(user_id: int) -> int:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT COUNT(*) FROM port_forwards WHERE user_id = ?', (user_id,))
        row = cur.fetchone()
        return row[0] if row else 0

def allocate_ports(user_id: int, amount: int):
    now = datetime.now().isoformat()
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''INSERT OR REPLACE INTO port_allocations (user_id, allocated_ports, used_ports, updated_at)
                       VALUES (?, COALESCE((SELECT allocated_ports FROM port_allocations WHERE user_id = ?), 0) + ?,
                               COALESCE((SELECT used_ports FROM port_allocations WHERE user_id = ?), 0), ?)''',
                    (user_id, user_id, amount, user_id, now))
        conn.commit()

def deallocate_ports(user_id: int, amount: int):
    now = datetime.now().isoformat()
    with get_db() as conn:
        cur = conn.cursor()
        # SQLite doesn't have GREATEST, use MAX instead
        cur.execute('''UPDATE port_allocations
                       SET allocated_ports = MAX(0, allocated_ports - ?),
                           updated_at = ?
                       WHERE user_id = ?''',
                    (amount, now, user_id))
        conn.commit()

def _host_port_free(port: int) -> bool:
    import socket
    for st in (socket.SOCK_STREAM, socket.SOCK_DGRAM):
        sock = socket.socket(socket.AF_INET, st)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.bind(('', port))
        except OSError:
            return False
        finally:
            sock.close()
    return True


def get_available_host_port(node_id: int) -> Optional[int]:
    import socket
    import random
    import subprocess

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT host_port FROM port_forwards')
        used_ports = set(row[0] for row in cur.fetchall())

    # Also check iptables DNAT rules for VM ports
    try:
        result = subprocess.run(
            ['iptables', '-t', 'nat', '-L', 'PREROUTING', '-n', '--line-numbers'],
            capture_output=True, text=True
        )
        for line in result.stdout.splitlines():
            if 'DNAT' in line and 'dpt:' in line:
                try:
                    dpt = line.split('dpt:')[1].split()[0]
                    p = int(dpt)
                    if 20000 <= p <= 50000:
                        used_ports.add(p)
                except:
                    pass
    except:
        pass

    def is_port_free(port: int) -> bool:
        for sock_type in (socket.SOCK_STREAM, socket.SOCK_DGRAM):
            try:
                sock = socket.socket(socket.AF_INET, sock_type)
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                sock.bind(('', port))
                sock.close()
            except OSError:
                try:
                    sock.close()
                except:
                    pass
                return False
        return True

    port_range = list(range(20000, 50000))
    random.shuffle(port_range)

    for port in port_range:
        if port in used_ports:
            continue
        if is_port_free(port):
            logger.info(f"Assigned host port {port}")
            return port

    logger.error("Could not find available host port")
    return None



def _ipt(*args) -> int:
    import subprocess
    return subprocess.run(['iptables', *args], capture_output=True).returncode


def _ipt_ensure(*rule, table=None, chain='PREROUTING', insert=False):
    """Add an iptables rule once (never duplicates)."""
    base = (['-t', table] if table else [])
    if _ipt(*base, '-C', chain, *rule) != 0:
        _ipt(*base, '-I' if insert else '-A', chain, *rule)


def ensure_client_ip_kept():
    """Traffic that comes from OUTSIDE and is forwarded to a guest on the LXD bridge must keep
    its real source IP (Wings / game servers log it, bans and allow-lists use it).

    A generic `-j MASQUERADE` in nat/POSTROUTING (left by older setups) rewrites it to the
    bridge address (10.x.x.1). This rule sits first in POSTROUTING and stops NAT for packets
    leaving through the bridge whose source is NOT on the bridge itself. Guest-to-guest
    "hairpin" traffic (source on the bridge) still falls through to masquerade, so it keeps
    working. Safe to call any number of times."""
    try:
        rule = ['-o', CONTAINER_BRIDGE, '!', '-s', f'{CONTAINER_NAT_RANGE}.0/24', '-j', 'ACCEPT']
        while _ipt('-t', 'nat', '-D', 'POSTROUTING', *rule) == 0:
            pass
        _ipt('-t', 'nat', '-I', 'POSTROUTING', '1', *rule)
    except Exception as e:
        logger.warning(f"[NAT] could not protect client IP: {e}")


async def _vm_internal_ip(container: str, node_id: int, public_ip: str = None) -> Optional[str]:
    """The VM's address on the LXD bridge (NOT its public IPv4)."""
    try:
        out = await execute_lxc(container, f"list {container} --format csv -c 4",
                                node_id=node_id, operation_type="general")
    except Exception:
        return None
    pub = (public_ip or '').split('(')[0].strip().split('/')[0].strip()
    cands = []
    for part in (out or '').replace('"', '').replace('\n', ',').split(','):
        ip = part.split('(')[0].strip()
        try:
            a = ipaddress.IPv4Address(ip)
        except ValueError:
            continue
        if ip == pub or a.is_link_local or a.is_loopback:
            continue
        cands.append(ip)
    pref = [i for i in cands if i.startswith(CONTAINER_NAT_RANGE + '.')]
    return (pref or cands or [None])[0]


def _vm_forward_apply(host_port: int, vm_ip: str, vps_port: int, protocol: str):
    """DNAT host_port -> VM bridge IP:vps_port (+ FORWARD accept). Idempotent."""
    import subprocess
    subprocess.run(['sysctl', '-w', 'net.ipv4.ip_forward=1'], capture_output=True)
    ensure_client_ip_kept()
    for proto in ('tcp', 'udp'):
        if proto not in (protocol or ''):
            continue
        _ipt_ensure('-p', proto, '--dport', str(host_port), '-j', 'DNAT',
                    '--to-destination', f'{vm_ip}:{vps_port}', table='nat', chain='PREROUTING')
        _ipt_ensure('-d', vm_ip, '-p', proto, '--dport', str(vps_port), '-j', 'ACCEPT', chain='FORWARD', insert=True)
    _ipt_ensure('-s', vm_ip, '-j', 'ACCEPT', chain='FORWARD', insert=True)


def _vm_forward_remove(host_port: int):
    """Delete every DNAT rule for this host port, whatever it points to."""
    import subprocess
    out = subprocess.run(['iptables', '-t', 'nat', '-S', 'PREROUTING'], capture_output=True, text=True).stdout
    for line in out.splitlines():
        if f'--dport {host_port} ' in line + ' ' and 'DNAT' in line:
            subprocess.run(['iptables', '-t', 'nat'] + line.replace('-A', '-D', 1).split(), capture_output=True)


def _persist_iptables():
    import subprocess, shutil
    if shutil.which('netfilter-persistent'):
        subprocess.run(['netfilter-persistent', 'save'], capture_output=True)


_DNS_LOCK_SH = r"""
printf 'nameserver 8.8.8.8\nnameserver 1.1.1.1\n' > /tmp/.hvm_ns
mkdir -p /etc/systemd/networkd.conf.d && printf '[DHCPv4]\nUseDNS=no\n[DHCPv6]\nUseDNS=no\n' > /etc/systemd/networkd.conf.d/99-hvm-dns.conf 2>/dev/null
mkdir -p /etc/NetworkManager/conf.d && printf '[main]\ndns=none\n' > /etc/NetworkManager/conf.d/99-hvm-dns.conf 2>/dev/null
if [ -d /etc/systemd/resolved.conf.d ] || command -v resolvectl >/dev/null 2>&1; then
    mkdir -p /etc/systemd/resolved.conf.d
    printf '[Resolve]\nDNS=8.8.8.8 1.1.1.1\nFallbackDNS=9.9.9.9 8.8.4.4\n' > /etc/systemd/resolved.conf.d/99-hvm.conf
    systemctl restart systemd-resolved >/dev/null 2>&1 || true
fi
if ! systemctl is-active --quiet systemd-resolved 2>/dev/null; then
    chattr -i /etc/resolv.conf 2>/dev/null
    [ -L /etc/resolv.conf ] && rm -f /etc/resolv.conf
    cp /tmp/.hvm_ns /etc/resolv.conf
    chattr +i /etc/resolv.conf 2>/dev/null || true
fi
echo done
"""


def apply_dns_all_vps():
    """At panel start: put 8.8.8.8 / 1.1.1.1 into every VPS and keep it there."""
    try:
        with get_db() as conn:
            rows = [dict(r) for r in conn.execute(
                "SELECT id, container_name, node_id, status, pve_vmid, pve_type FROM vps").fetchall()]
    except Exception as e:
        logger.warning(f"[DNS] list failed: {e}")
        return
    # the servers themselves (EC2 / bare metal): DHCP must not overwrite their DNS either
    try:
        for _n in get_nodes():
            if is_proxmox_node(_n):
                continue
            try:
                node_shell(_n, _DNS_LOCK_SH, 40, False)
            except Exception as e:
                logger.debug(f"[DNS] host {_n.get('name')}: {e}")
    except Exception as e:
        logger.debug(f"[DNS] hosts: {e}")
    ok = 0
    for v in rows:
        try:
            node = get_node(v['node_id'])
            if not node:
                continue
            if is_proxmox_node(node):
                if not v.get('pve_vmid'):
                    continue
                api = ProxmoxAPI.for_node(node, timeout=15)
                vmid, kind, pn = _pve_vps_ref(v['container_name'], node)
                api.put(f"/nodes/{pn}/{kind}/{vmid}/config", nameserver="8.8.8.8 1.1.1.1")
                ok += 1
            elif (v.get('status') or '') == 'running':
                try:   # undo the old 'soft' RAM limit so the VPS sees only its own RAM
                    run_sync(execute_lxc(v['container_name'], f"config unset {v['container_name']} limits.memory.enforce", node_id=v['node_id'], operation_type="config", timeout=20))
                except Exception:
                    pass
                run_sync(execute_lxc(v['container_name'],
                         f"exec {v['container_name']} -- sh -c {shlex.quote(_DNS_LOCK_SH)}",
                         node_id=v['node_id'], operation_type="config", timeout=40))
                ok += 1
        except Exception as e:
            logger.debug(f"[DNS] {v.get('container_name')}: {e}")
    logger.info(f"[DNS] name servers applied to {ok}/{len(rows)} VPS")


def restore_vm_port_forwards():
    """After a host reboot the iptables rules are gone: rebuild VM forwards from the database."""
    ensure_client_ip_kept()
    _persist_iptables()
    try:
        with get_db() as conn:
            rows = [dict(r) for r in conn.execute(
                'SELECT vps_container, vps_port, host_port, protocol FROM port_forwards').fetchall()]
        for r in rows:
            v = get_vps_by_container(r['vps_container'])
            if not v:
                continue
            meta = v.get('metadata') or {}
            if isinstance(meta, str):
                try: meta = json.loads(meta)
                except Exception: meta = {}
            if (v.get('vps_type') or meta.get('vps_type')) != 'kvm_vm':
                continue
            ip = run_sync(_vm_internal_ip(r['vps_container'], v.get('node_id'), v.get('ip_address')))
            if ip:
                _vm_forward_remove(r['host_port'])   # drop old rules that pointed at the wrong address
                _vm_forward_apply(r['host_port'], ip, r['vps_port'], r['protocol'])
        logger.info("[PORTS] VM port forwards restored")
    except Exception as e:
        logger.warning(f"[PORTS] restore failed: {e}")


async def create_port_forward(user_id: int, container: str, vps_port: int, node_id: int,
                              protocol: str = 'tcp,udp', description: str = '',
                              host_port: Optional[int] = None) -> Optional[int]:
    if host_port is None:
        host_port = get_available_host_port(node_id)
    if not host_port:
        return None

    import json as _json
    import subprocess
    vps_info = get_vps_by_container(container)
    vps_type = 'lxc'
    vm_ip = None
    if vps_info:
        try:
            meta = vps_info.get('metadata') or '{}'
            if isinstance(meta, str):
                meta = _json.loads(meta)
            vps_type = vps_info.get('vps_type') or meta.get('vps_type', 'lxc')
        except:
            pass
        raw_ip = vps_info.get('ip_address') or ''
        vm_ip = raw_ip.split('(')[0].strip().split('/')[0].strip() if raw_ip else None

    is_vm = (vps_type == 'kvm_vm')

    try:
        if is_vm:
            # the forward must point at the VM's address on the LXD bridge, never at its public IPv4
            vm_ip = await _vm_internal_ip(container, node_id, vm_ip)
            if not vm_ip:
                logger.error(f"Cannot port forward VM {container}: no bridge IP found (is it running?)")
                return None
            logger.info(f"VM port forward: host DNAT {host_port} -> {vm_ip}:{vps_port}")
            # keep this address across reboots so the forward never goes stale
            try:
                await execute_lxc(container, f"config device override {container} eth0 ipv4.address={vm_ip}",
                                  node_id=node_id, operation_type="config")
            except Exception:
                try:
                    await execute_lxc(container, f"config device set {container} eth0 ipv4.address={vm_ip}",
                                      node_id=node_id, operation_type="config")
                except Exception:
                    pass
            _vm_forward_apply(host_port, vm_ip, vps_port, protocol)
            _persist_iptables()

        else:
            if 'tcp' in protocol:
                await execute_lxc(container,
                    f"config device add {container} tcp_proxy_{host_port} proxy "
                    f"listen=tcp:0.0.0.0:{host_port} connect=tcp:127.0.0.1:{vps_port}",
                    node_id=node_id)

            if 'udp' in protocol:
                await execute_lxc(container,
                    f"config device add {container} udp_proxy_{host_port} proxy "
                    f"listen=udp:0.0.0.0:{host_port} connect=udp:127.0.0.1:{vps_port}",
                    node_id=node_id)

        now = datetime.now().isoformat()
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''INSERT INTO port_forwards
                (user_id, vps_container, vps_port, host_port, protocol, description, created_at, last_used, hits)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (user_id, container, vps_port, host_port, protocol, description, now, now, 0))
            conn.commit()

            cur.execute('UPDATE port_allocations SET used_ports = used_ports + 1, updated_at = ? WHERE user_id = ?',
                       (now, user_id))
            conn.commit()

        log_activity(user_id, 'create_port_forward', 'port', str(host_port),
                    {'container': container, 'vps_port': vps_port, 'host_port': host_port,
                     'protocol': protocol, 'vps_type': vps_type})
        create_notification(user_id, 'success', 'Port Forward Created',
                          f'Port {vps_port} forwarded to port {host_port} on {container}')

        if socketio:
            socketio.emit('port_forward_created', {
                'host_port': host_port,
                'vps_port': vps_port,
                'container': container
            }, room=f'user_{user_id}')

        return host_port

    except Exception as e:
        logger.error(f"Failed to create port forward: {e}", exc_info=True)
        return None


async def remove_port_forward(forward_id: int) -> Tuple[bool, Optional[int]]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT user_id, vps_container, host_port, protocol FROM port_forwards WHERE id = ?', (forward_id,))
        row = cur.fetchone()
        if not row:
            return False, None
        user_id, container, host_port, protocol = row

    node_id = find_node_id_for_container(container)

    import json as _json
    import subprocess
    vps_info = get_vps_by_container(container)
    vps_type = 'lxc'
    vm_ip = None
    if vps_info:
        try:
            meta = vps_info.get('metadata') or '{}'
            if isinstance(meta, str):
                meta = _json.loads(meta)
            vps_type = vps_info.get('vps_type') or meta.get('vps_type', 'lxc')
        except:
            pass
        raw_ip = vps_info.get('ip_address') or ''
        vm_ip = raw_ip.split('(')[0].strip().split('/')[0].strip() if raw_ip else None

    is_vm = (vps_type == 'kvm_vm')

    try:
        if is_vm:
            _vm_forward_remove(host_port)
            _persist_iptables()
        else:
            if 'tcp' in protocol:
                try:
                    await execute_lxc(container,
                        f"config device remove {container} tcp_proxy_{host_port}",
                        node_id=node_id)
                except:
                    pass
            if 'udp' in protocol:
                try:
                    await execute_lxc(container,
                        f"config device remove {container} udp_proxy_{host_port}",
                        node_id=node_id)
                except:
                    pass

        now = datetime.now().isoformat()
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('DELETE FROM port_forwards WHERE id = ?', (forward_id,))
            conn.commit()
            cur.execute('UPDATE port_allocations SET used_ports = used_ports - 1, updated_at = ? WHERE user_id = ?',
                       (now, user_id))
            conn.commit()

        log_activity(user_id, 'remove_port_forward', 'port', str(host_port))
        create_notification(user_id, 'info', 'Port Forward Removed', f'Port forward {host_port} has been removed.')

        if socketio:
            socketio.emit('port_forward_removed', {
                'host_port': host_port,
                'container': container
            }, room=f'user_{user_id}')

        return True, user_id
    except Exception as e:
        logger.error(f"Failed to remove port forward {forward_id}: {e}")
        return False, None

def get_user_forwards(user_id: int) -> List[Dict]:
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM port_forwards WHERE user_id = ? ORDER BY created_at DESC', (user_id,))
        rows = cur.fetchall()
        return [dict(row) for row in rows]

async def recreate_port_forwards(container_name: str) -> int:
    node_id = find_node_id_for_container(container_name)
    readded_count = 0
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT vps_port, host_port, protocol FROM port_forwards WHERE vps_container = ?', (container_name,))
        rows = cur.fetchall()

    for row in rows:
        vps_port, host_port, protocol = row['vps_port'], row['host_port'], row['protocol']
        try:
            if 'tcp' in protocol:
                await execute_lxc(container_name, f"config device add {container_name} tcp_proxy_{host_port} proxy listen=tcp:0.0.0.0:{host_port} connect=tcp:127.0.0.1:{vps_port}", node_id=node_id)
            if 'udp' in protocol:
                await execute_lxc(container_name, f"config device add {container_name} udp_proxy_{host_port} proxy listen=udp:0.0.0.0:{host_port} connect=udp:127.0.0.1:{vps_port}", node_id=node_id)
            logger.info(f"Re-added port forward {host_port}->{vps_port} for {container_name}")
            readded_count += 1
        except Exception as e:
            logger.error(f"Failed to re-add port forward {host_port}->{vps_port} for {container_name}: {e}")

    return readded_count

async def update_port_forward_hit(host_port: int):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE port_forwards SET hits = hits + 1, last_used = ? WHERE host_port = ?',
                   (datetime.now().isoformat(), host_port))
        conn.commit()

def relativeTime(dt):
    if not dt:
        return "Never"

    if isinstance(dt, str):
        try:
            dt = datetime.fromisoformat(dt)
        except:
            return "Invalid date"

    now = datetime.now()
    diff = now - dt

    seconds = int(diff.total_seconds())

    if seconds < 60:
        return "just now"
    elif seconds < 3600:
        return f"{seconds // 60} minutes ago"
    elif seconds < 86400:
        return f"{seconds // 3600} hours ago"
    elif seconds < 604800:
        return f"{seconds // 86400} days ago"
    else:
        return dt.strftime("%Y-%m-%d")

# ============================================================================
# Host resource functions
# ============================================================================
def get_host_cpu_usage():
    """Get host CPU usage with multiple fallback methods"""
    try:
        # Method 1: Try psutil first (most reliable)
        try:
            import psutil
            cpu_percent = psutil.cpu_percent(interval=0.5)
            if cpu_percent is not None:
                return float(cpu_percent)
        except ImportError:
            pass
        except Exception as e:
            logger.debug(f"psutil CPU method failed: {e}")

        # Method 2: Try mpstat
        if shutil.which("mpstat"):
            try:
                result = subprocess.run(['mpstat', '1', '1'], capture_output=True, text=True, timeout=3)
                if result.returncode == 0:
                    output = result.stdout
                    for line in output.split('\n'):
                        if 'all' in line.lower() and '%' in line:
                            parts = line.split()
                            # Find idle column (usually last)
                            for i, part in enumerate(parts):
                                if 'idle' in part.lower():
                                    try:
                                        idle = float(parts[i+1] if i+1 < len(parts) else parts[-1])
                                        return max(0.0, min(100.0, 100.0 - idle))
                                    except:
                                        pass
                            # Fallback: assume last column is idle
                            try:
                                idle = float(parts[-1])
                                return max(0.0, min(100.0, 100.0 - idle))
                            except:
                                pass
            except Exception as e:
                logger.debug(f"mpstat method failed: {e}")

        # Method 3: Try /proc/stat with sampling
        try:
            def get_cpu_times():
                with open('/proc/stat', 'r') as f:
                    line = f.readline()
                    values = [float(x) for x in line.split()[1:8]]  # Get first 7 values
                    return values

            times1 = get_cpu_times()
            time.sleep(0.5)
            times2 = get_cpu_times()

            # Calculate deltas
            deltas = [times2[i] - times1[i] for i in range(len(times1))]
            total_delta = sum(deltas)

            if total_delta > 0:
                # idle is index 3
                idle_delta = deltas[3]
                cpu_usage = 100.0 * (total_delta - idle_delta) / total_delta
                return max(0.0, min(100.0, cpu_usage))
        except Exception as e:
            logger.debug(f"/proc/stat method failed: {e}")

        # Method 4: Try top command
        try:
            result = subprocess.run(['top', '-bn1'], capture_output=True, text=True, timeout=3)
            if result.returncode == 0:
                for line in result.stdout.split('\n'):
                    if 'Cpu' in line or 'CPU' in line:
                        # Look for idle percentage
                        import re
                        idle_match = re.search(r'(\d+\.?\d*)\s*%?\s*id', line)
                        if idle_match:
                            idle = float(idle_match.group(1))
                            return max(0.0, min(100.0, 100.0 - idle))
        except Exception as e:
            logger.debug(f"top method failed: {e}")

        logger.warning("All CPU usage methods failed, returning 0.0")
        return 0.0

    except Exception as e:
        logger.error(f"Error getting CPU usage: {e}")
        return 0.0

def get_host_ram_usage():
    """Get host RAM usage with multiple fallback methods"""
    try:
        # Method 1: Try psutil first (most reliable)
        try:
            import psutil
            mem = psutil.virtual_memory()
            return {
                'total': mem.total // (1024**2),
                'used': mem.used // (1024**2),
                'free': mem.available // (1024**2),
                'percent': float(mem.percent)
            }
        except ImportError:
            pass
        except Exception as e:
            logger.debug(f"psutil RAM method failed: {e}")

        # Method 2: Try free command
        try:
            result = subprocess.run(['free', '-m'], capture_output=True, text=True, timeout=3)
            if result.returncode == 0:
                lines = result.stdout.splitlines()
                if len(lines) > 1:
                    mem = lines[1].split()
                    total = int(mem[1])
                    used = int(mem[2])
                    if total > 0:
                        return {
                            'total': total,
                            'used': used,
                            'free': total - used,
                            'percent': float((used / total * 100))
                        }
        except Exception as e:
            logger.debug(f"free command method failed: {e}")

        # Method 3: Try /proc/meminfo
        try:
            with open('/proc/meminfo', 'r') as f:
                meminfo = {}
                for line in f:
                    parts = line.split(':')
                    if len(parts) == 2:
                        key = parts[0].strip()
                        value = parts[1].strip().split()[0]
                        meminfo[key] = int(value)

                total = meminfo.get('MemTotal', 0) // 1024
                free = meminfo.get('MemFree', 0) // 1024
                buffers = meminfo.get('Buffers', 0) // 1024
                cached = meminfo.get('Cached', 0) // 1024

                if total > 0:
                    available = free + buffers + cached
                    used = total - available
                    return {
                        'total': total,
                        'used': used,
                        'free': available,
                        'percent': float((used / total * 100))
                    }
        except Exception as e:
            logger.debug(f"/proc/meminfo method failed: {e}")

        logger.warning("All RAM usage methods failed, returning zeros")
        return {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0}

    except Exception as e:
        logger.error(f"Error getting RAM usage: {e}")
        return {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0}
    except Exception as e:
        logger.error(f"Error getting RAM usage: {e}")
        return {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0}

def get_host_disk_usage():
    """Get host disk usage with multiple fallback methods"""
    try:
        # Method 1: Try psutil first (most reliable and cross-platform)
        try:
            import psutil
            usage = psutil.disk_usage('/')
            return {
                'total': f"{usage.total / (1024**3):.1f}G",
                'used': f"{usage.used / (1024**3):.1f}G",
                'free': f"{usage.free / (1024**3):.1f}G",
                'percent': f"{usage.percent:.0f}%"
            }
        except ImportError:
            pass
        except Exception as e:
            logger.debug(f"psutil disk method failed: {e}")

        # Method 2: Try shutil.disk_usage (Python built-in)
        try:
            import shutil
            usage = shutil.disk_usage('/')
            total_gb = usage.total / (1024**3)
            used_gb = usage.used / (1024**3)
            free_gb = usage.free / (1024**3)
            percent = (usage.used / usage.total * 100) if usage.total > 0 else 0
            return {
                'total': f"{total_gb:.1f}G",
                'used': f"{used_gb:.1f}G",
                'free': f"{free_gb:.1f}G",
                'percent': f"{percent:.0f}%"
            }
        except Exception as e:
            logger.debug(f"shutil disk method failed: {e}")

        # Method 3: Try df command
        try:
            result = subprocess.run(['df', '-h', '/'], capture_output=True, text=True, timeout=3)
            if result.returncode == 0:
                lines = result.stdout.splitlines()
                if len(lines) > 1:
                    parts = lines[1].split()
                    if len(parts) >= 5:
                        return {
                            'total': parts[1],
                            'used': parts[2],
                            'free': parts[3],
                            'percent': parts[4]
                        }
        except Exception as e:
            logger.debug(f"df command method failed: {e}")

        # Method 4: Try /proc/mounts and statvfs
        try:
            import os
            stat = os.statvfs('/')
            total = stat.f_blocks * stat.f_frsize
            free = stat.f_bavail * stat.f_frsize
            used = total - free

            total_gb = total / (1024**3)
            used_gb = used / (1024**3)
            free_gb = free / (1024**3)
            percent = (used / total * 100) if total > 0 else 0

            return {
                'total': f"{total_gb:.1f}G",
                'used': f"{used_gb:.1f}G",
                'free': f"{free_gb:.1f}G",
                'percent': f"{percent:.0f}%"
            }
        except Exception as e:
            logger.debug(f"statvfs method failed: {e}")

        logger.warning("All disk usage methods failed, returning Unknown")
        return {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'}

    except Exception as e:
        logger.error(f"Error getting disk usage: {e}")
        return {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'}

def get_host_uptime():
    try:
        import platform
        system = platform.system().lower()

        if system == 'linux':
            # Linux: read from /proc/uptime
            with open('/proc/uptime', 'r') as f:
                uptime_seconds = float(f.readline().split()[0])
        elif system == 'windows':
            # Windows: use WMI or alternative method
            try:
                import subprocess
                result = subprocess.run(['wmic', 'os', 'get', 'LastBootUpTime', '/value'],
                                      capture_output=True, text=True, timeout=10)
                if result.returncode == 0:
                    for line in result.stdout.split('\n'):
                        if 'LastBootUpTime=' in line:
                            boot_time_str = line.split('=')[1].strip()
                            if boot_time_str:
                                # Parse Windows datetime format: 20240314123456.123456+000
                                boot_time_str = boot_time_str.split('.')[0]  # Remove microseconds
                                from datetime import datetime
                                boot_time = datetime.strptime(boot_time_str, '%Y%m%d%H%M%S')
                                uptime_seconds = (datetime.now() - boot_time).total_seconds()
                                break
                    else:
                        raise Exception("Could not parse boot time")
                else:
                    raise Exception("WMIC command failed")
            except Exception as wmic_error:
                # Fallback: use psutil if available
                try:
                    import psutil
                    uptime_seconds = time.time() - psutil.boot_time()
                except ImportError:
                    # Final fallback: estimate from process uptime
                    import os
                    try:
                        # Get current process start time as rough estimate
                        import psutil
                        current_process = psutil.Process(os.getpid())
                        uptime_seconds = time.time() - current_process.create_time()
                    except:
                        return "Unknown"
        else:
            # Other Unix-like systems
            try:
                import subprocess
                result = subprocess.run(['uptime'], capture_output=True, text=True, timeout=5)
                if result.returncode == 0:
                    # Parse uptime output
                    uptime_output = result.stdout.strip()
                    if 'up' in uptime_output:
                        return uptime_output.split('up')[1].split(',')[0].strip()
                    else:
                        return "Unknown"
                else:
                    return "Unknown"
            except:
                return "Unknown"

        # Convert seconds to human readable format
        days = int(uptime_seconds // 86400)
        hours = int((uptime_seconds % 86400) // 3600)
        minutes = int((uptime_seconds % 3600) // 60)

        if days > 0:
            return f"{days}d {hours}h {minutes}m"
        elif hours > 0:
            return f"{hours}h {minutes}m"
        else:
            return f"{minutes}m"

    except Exception as e:
        logger.debug(f"Error getting uptime: {e}")
        return "Unknown"

async def get_host_stats(node_id: int) -> Dict:
    """Get host statistics with improved error handling and caching"""
    node = get_node(node_id)
    if not node:
        logger.warning(f"Node {node_id} not found")
        return {
            "cpu": 0.0,
            "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
            "disk": {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'},
            "uptime": "Unknown"
        }

    if is_proxmox_node(node):
        try:
            return await asyncio.to_thread(pve_node_overview, node)
        except Exception as e:
            logger.warning(f"[PVE] host stats failed: {e}")
            return {"cpu": 0.0, "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
                    "disk": {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': '0%'},
                    "uptime": "Unknown"}

    if node['is_local']:
        try:
            stats = {
                "cpu": get_host_cpu_usage(),
                "ram": get_host_ram_usage(),
                "disk": get_host_disk_usage(),
                "uptime": get_host_uptime()
            }
            logger.debug(f"Local node {node_id} stats: CPU={stats['cpu']:.1f}%, RAM={stats['ram']['percent']:.1f}%, Uptime={stats['uptime']}")
            return stats
        except Exception as e:
            logger.error(f"Error getting local node stats: {e}", exc_info=True)
            # Return more informative error stats
            return {
                "cpu": 0.0,
                "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
                "disk": {'total': 'Error', 'used': 'Error', 'free': 'Error', 'percent': '0%'},
                "uptime": "Error"
            }
    else:
        try:
            import requests
            url = f"{node['url']}/api/host/stats"
            headers = {"X-API-Key": node["api_key"]}
            verify_ssl = bool(node.get('verify_ssl', 1))

            logger.debug(f"Fetching stats from remote node {node['name']}: {url} (verify_ssl={verify_ssl})")
            response = requests.get(url, headers=headers, timeout=10, verify=verify_ssl)
            response.raise_for_status()
            stats = response.json()

            logger.debug(f"Remote node {node['name']} stats received: {stats}")

            # Update node info in database
            try:
                with get_db() as conn:
                    cur = conn.cursor()
                    cur.execute('''UPDATE nodes SET
                                  status = ?,
                                  last_seen = ?,
                                  cpu_cores = ?,
                                  ram_total = ?,
                                  disk_total = ?
                                  WHERE id = ?''',
                               ('online',
                                datetime.now().isoformat(),
                                stats.get('cpu_cores', 0),
                                stats.get('ram', {}).get('total', 0),
                                stats.get('disk', {}).get('total_gb', 0),
                                node_id))
                    conn.commit()
            except Exception as db_err:
                logger.error(f"Failed to update node {node_id} in database: {db_err}")

            return stats

        except requests.exceptions.Timeout:
            logger.warning(f"Timeout connecting to node {node['name']}")
            mark_node_offline(node_id)
            return {
                "cpu": 0.0,
                "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
                "disk": {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'},
                "uptime": "Unknown"
            }
        except requests.exceptions.ConnectionError:
            logger.warning(f"Connection error to node {node['name']}")
            mark_node_offline(node_id)
            return {
                "cpu": 0.0,
                "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
                "disk": {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'},
                "uptime": "Unknown"
            }
        except Exception as e:
            logger.error(f"Failed to get host stats from node {node['name']}: {e}", exc_info=True)
            mark_node_offline(node_id)
            return {
                "cpu": 0.0,
                "ram": {'total': 0, 'used': 0, 'free': 0, 'percent': 0.0},
                "disk": {'total': 'Unknown', 'used': 'Unknown', 'free': 'Unknown', 'percent': 'Unknown'},
                "uptime": "Unknown"
            }

def mark_node_offline(node_id: int):
    """Helper function to mark a node as offline"""
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('UPDATE nodes SET status = ?, last_seen = ? WHERE id = ?',
                       ('offline', datetime.now().isoformat(), node_id))
            conn.commit()
    except Exception as e:
        logger.error(f"Failed to mark node {node_id} offline: {e}")

async def get_node_status(node_id: int) -> Dict:
    """Get node status with improved error handling"""
    node = get_node(node_id)
    if not node:
        logger.warning(f"Node {node_id} not found for status check")
        return {"status": "❓ Unknown", "online": False}

    if is_proxmox_node(node):
        try:
            stats = await asyncio.to_thread(pve_node_overview, node)
            now = datetime.now().isoformat()
            try:
                with get_db() as conn:
                    conn.execute('UPDATE nodes SET status = ?, last_seen = ?, cpu_cores = ? WHERE id = ?',
                                 ('online', now, stats.get('cpu_cores') or 0, node_id))
                    conn.commit()
            except Exception:
                pass
            return {"status": "🟢 Online (Proxmox)", "online": True, "local": False,
                    "proxmox": True, "last_seen": now, "stats": stats}
        except Exception as e:
            logger.warning(f"[PVE] node {node.get('name')} unreachable: {e}")
            try:
                mark_node_offline(node_id)
            except Exception:
                pass
            return {"status": "🔴 Offline", "online": False, "local": False, "proxmox": True,
                    "last_seen": node.get('last_seen'), "error": str(e)}

    if node['is_local']:
        try:
            stats = await get_host_stats(node_id)
            return {
                "status": "🟢 Online (Local)",
                "online": True,
                "local": True,
                "last_seen": datetime.now().isoformat(),
                "stats": stats
            }
        except Exception as e:
            logger.error(f"Error getting local node status: {e}")
            return {
                "status": "⚠️ Error",
                "online": False,
                "local": True,
                "last_seen": datetime.now().isoformat()
            }

    try:
        import requests
        headers = {"X-API-Key": node['api_key']}
        verify_ssl = bool(node.get('verify_ssl', 1))

        logger.debug(f"Pinging remote node {node['name']}: {node['url']}/api/ping (verify_ssl={verify_ssl})")
        response = requests.get(f"{node['url']}/api/ping", headers=headers, timeout=5, verify=verify_ssl)

        if response.status_code == 200:
            data = response.json()
            now = datetime.now().isoformat()

            try:
                with get_db() as conn:
                    cur = conn.cursor()
                    cur.execute('UPDATE nodes SET status = ?, last_seen = ? WHERE id = ?',
                               ('online', now, node_id))
                    conn.commit()
            except Exception as db_err:
                logger.error(f"Failed to update node {node_id} status in database: {db_err}")

            stats = await get_host_stats(node_id)
            return {
                "status": "🟢 Online",
                "online": True,
                "local": False,
                "last_seen": now,
                "stats": stats,
                "ping_time": data.get('time')
            }
        else:
            logger.warning(f"Node {node['name']} returned status {response.status_code}")
            mark_node_offline(node_id)
            return {
                "status": "🔴 Offline",
                "online": False,
                "local": False,
                "last_seen": node.get('last_seen')
            }

    except requests.exceptions.Timeout:
        logger.warning(f"Timeout pinging node {node['name']}")
        mark_node_offline(node_id)
        return {
            "status": "⏱️ Timeout",
            "online": False,
            "local": False,
            "last_seen": node.get('last_seen')
        }
    except requests.exceptions.ConnectionError:
        logger.warning(f"Connection error to node {node['name']}")
        mark_node_offline(node_id)
        return {
            "status": "🔴 Offline",
            "online": False,
            "local": False,
            "last_seen": node.get('last_seen')
        }
    except Exception as e:
        logger.error(f"Failed to ping node {node['name']}: {e}", exc_info=True)
        mark_node_offline(node_id)
        return {
            "status": "❌ Error",
            "online": False,
            "local": False,
            "last_seen": node.get('last_seen'),
            "error": str(e)
        }

# ============================================================================
# Container stats functions
# ============================================================================
async def get_container_status(container_name: str, node_id: Optional[int] = None) -> str:
    """Get container status with improved error handling"""
    if node_id is None:
        node_id = find_node_id_for_container(container_name)

    _pn = get_node(node_id)
    if is_proxmox_node(_pn):
        try:
            st = await asyncio.to_thread(pve_guest_status, _pn, container_name)
            return pve_status_to_panel(st)
        except Exception as e:
            logger.error(f"[PVE] status of {container_name} failed: {e}")
            return "unknown"

    try:
        result = await execute_lxc(container_name, f"info {container_name}", node_id=node_id, timeout=15, operation_type="stats")
        logger.debug(f"LXC info result for {container_name}: {result}")

        for line in result.split('\n'):
            if line.startswith("Status: "):
                status = line.split(": ", 1)[1].strip().lower()
                logger.debug(f"Container {container_name} status: {status}")
                return status
        logger.warning(f"Status line not found for container {container_name}. Full output: {result}")
        return "unknown"
    except Exception as e:
        logger.error(f"Error getting status for {container_name}: {e}")
        return "unknown"

def get_node_health_status(node_id):
    """Get health status of a node including enhanced circuit breaker info"""
    node = get_node(node_id)
    if not node:
        return {'status': 'not_found', 'message': 'Node not found'}

    health_status = {
        'node_id': node_id,
        'node_name': node['name'],
        'is_local': node['is_local'],
        'circuit_breaker_open': is_node_circuit_open(node_id),
        'failure_count': 0,
        'http_500_failures': 0,
        'last_failure': None,
        'last_500_failure': None,
        'status': 'healthy'
    }

    if node_id in node_circuit_breakers:
        breaker = node_circuit_breakers[node_id]
        health_status['failure_count'] = breaker['failures']
        health_status['http_500_failures'] = breaker.get('http_500_failures', 0)
        health_status['last_failure'] = breaker['last_failure']
        health_status['last_500_failure'] = breaker.get('last_500_failure', None)

        # Check HTTP 500 circuit breaker first
        if breaker.get('http_500_failures', 0) >= HTTP_500_THRESHOLD:
            health_status['status'] = 'http_500_circuit_open'
            time_since_failure = time.time() - breaker.get('last_500_failure', 0)
            time_remaining = CIRCUIT_BREAKER_TIMEOUT - time_since_failure
            health_status['retry_in_seconds'] = max(0, int(time_remaining))
            health_status['message'] = f'HTTP 500 circuit breaker open ({breaker.get("http_500_failures", 0)} server errors)'
        elif breaker['failures'] >= CIRCUIT_BREAKER_THRESHOLD:
            health_status['status'] = 'circuit_open'
            time_since_failure = time.time() - breaker['last_failure']
            time_remaining = CIRCUIT_BREAKER_TIMEOUT - time_since_failure
            health_status['retry_in_seconds'] = max(0, int(time_remaining))
            health_status['message'] = f'Circuit breaker open ({breaker["failures"]} failures)'
        elif breaker['failures'] >= 2 or breaker.get('http_500_failures', 0) > 0:
            # Only show degraded if there are multiple failures or any HTTP 500 errors
            # Single failures are common and shouldn't mark a node as degraded
            health_status['status'] = 'degraded'
            health_status['message'] = f'Node experiencing issues ({breaker["failures"]} failures, {breaker.get("http_500_failures", 0)} server errors)'
        elif breaker['failures'] == 1:
            # Single failure - check if it's recent (within last 60 seconds)
            current_time = time.time()
            time_since_failure = current_time - breaker.get('last_failure', 0)
            if time_since_failure < 60:  # Recent failure
                health_status['status'] = 'degraded'
                health_status['message'] = f'Node experiencing recent issues (1 recent failure)'
            # If failure is old, don't show as degraded

    return health_status

def log_node_health_summary():
    """Log a summary of all node health statuses"""
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT id, name FROM nodes')
            nodes = cur.fetchall()

        unhealthy_nodes = []
        for node in nodes:
            node_id, node_name = node
            health = get_node_health_status(node_id)
            if health['status'] != 'healthy':
                unhealthy_nodes.append(f"{node_name} (ID: {node_id}): {health['status']}")

        if unhealthy_nodes:
            logger.info(f"Unhealthy nodes detected: {', '.join(unhealthy_nodes)}")
        else:
            logger.debug("All nodes are healthy")

    except Exception as e:
        logger.error(f"Error checking node health: {e}")

# Circuit breaker for remote nodes with enhanced error tracking
node_circuit_breakers = {}
CIRCUIT_BREAKER_THRESHOLD = 8  # Increased threshold for better tolerance (was 5)
CIRCUIT_BREAKER_TIMEOUT = 180   # Increased timeout (was 120)
HTTP_500_THRESHOLD = 4  # Increased threshold for HTTP 500 errors (was 3)

# Simple cache for VPS stats to provide fallback data during connection issues
vps_stats_cache = {}
VPS_STATS_CACHE_TIMEOUT = 180  # 3 minutes cache timeout (reduced from 5 minutes)

# Rate limiting for stats requests to prevent overwhelming remote nodes
stats_request_timestamps = {}
STATS_REQUEST_COOLDOWN = 5  # Minimum 5 seconds between stats requests for same container

def is_node_circuit_open(node_id):
    """Check if circuit breaker is open for a node with enhanced logic"""
    if node_id not in node_circuit_breakers:
        return False

    breaker = node_circuit_breakers[node_id]
    current_time = time.time()

    # Check for HTTP 500 specific circuit breaker
    if breaker.get('http_500_failures', 0) >= HTTP_500_THRESHOLD:
        # For HTTP 500 errors, use longer timeout
        if current_time - breaker.get('last_500_failure', 0) > CIRCUIT_BREAKER_TIMEOUT:
            # Reset HTTP 500 circuit breaker
            breaker['http_500_failures'] = 0
            logger.info(f"HTTP 500 circuit breaker reset for node {node_id}")
        else:
            return True

    # Check general circuit breaker
    if breaker['failures'] >= CIRCUIT_BREAKER_THRESHOLD:
        # Check if timeout has passed
        if current_time - breaker['last_failure'] > CIRCUIT_BREAKER_TIMEOUT:
            # Reset circuit breaker
            breaker['failures'] = 0
            breaker['http_500_failures'] = 0  # Reset 500 failures too
            logger.info(f"Circuit breaker reset for node {node_id}")
            return False
        return True
    return False

def record_node_failure(node_id, is_http_500=False):
    """Record a failure for a node with enhanced tracking"""
    if node_id not in node_circuit_breakers:
        node_circuit_breakers[node_id] = {
            'failures': 0,
            'last_failure': 0,
            'http_500_failures': 0,
            'last_500_failure': 0
        }

    current_time = time.time()
    node_circuit_breakers[node_id]['failures'] += 1
    node_circuit_breakers[node_id]['last_failure'] = current_time

    # Track HTTP 500 errors separately
    if is_http_500:
        node_circuit_breakers[node_id]['http_500_failures'] += 1
        node_circuit_breakers[node_id]['last_500_failure'] = current_time

        if node_circuit_breakers[node_id]['http_500_failures'] >= HTTP_500_THRESHOLD:
            logger.warning(f"HTTP 500 circuit breaker opened for node {node_id} after {HTTP_500_THRESHOLD} server errors")

    if node_circuit_breakers[node_id]['failures'] >= CIRCUIT_BREAKER_THRESHOLD:
        logger.warning(f"Circuit breaker opened for node {node_id} after {CIRCUIT_BREAKER_THRESHOLD} failures")

def record_node_success(node_id):
    """Record a success for a node"""
    if node_id in node_circuit_breakers:
        node_circuit_breakers[node_id]['failures'] = 0
        node_circuit_breakers[node_id]['http_500_failures'] = 0
        logger.debug(f"Node {node_id} success recorded - failure counts reset")

def cleanup_old_node_failures():
    """Clean up old failure records to prevent nodes from staying degraded forever"""
    current_time = time.time()
    cleanup_threshold = 300  # 5 minutes

    for node_id, breaker in list(node_circuit_breakers.items()):
        # If last failure was more than 5 minutes ago and failures < threshold, reset
        if (breaker.get('last_failure', 0) > 0 and
            current_time - breaker['last_failure'] > cleanup_threshold and
            breaker['failures'] < CIRCUIT_BREAKER_THRESHOLD):

            logger.debug(f"Cleaning up old failures for node {node_id} (last failure was {int((current_time - breaker['last_failure'])/60)} minutes ago)")
            breaker['failures'] = 0

        # Same for HTTP 500 failures
        if (breaker.get('last_500_failure', 0) > 0 and
            current_time - breaker.get('last_500_failure', 0) > cleanup_threshold and
            breaker.get('http_500_failures', 0) < HTTP_500_THRESHOLD):

            logger.debug(f"Cleaning up old HTTP 500 failures for node {node_id}")
            breaker['http_500_failures'] = 0

def reset_node_circuit_breaker(node_id):
    """Manually reset circuit breaker for a node"""
    if node_id in node_circuit_breakers:
        logger.info(f"Manually resetting circuit breaker for node {node_id}")
        node_circuit_breakers[node_id]['failures'] = 0
        node_circuit_breakers[node_id]['http_500_failures'] = 0
        node_circuit_breakers[node_id]['last_failure'] = 0
        node_circuit_breakers[node_id]['last_500_failure'] = 0
        return True
    return False

def get_healthy_nodes():
    """Get list of nodes that are healthy (circuit breaker not open)"""
    nodes = get_nodes()
    healthy_nodes = []

    for node in nodes:
        if node['is_local'] or not is_node_circuit_open(node['id']):
            health_status = get_node_health_status(node['id'])
            node['health_status'] = health_status['status']
            node['health_message'] = health_status.get('message', 'Healthy')
            healthy_nodes.append(node)

    return healthy_nodes

def get_node_availability_info(node_id):
    """Get detailed availability information for a node"""
    node = get_node(node_id)
    if not node:
        return None

    health_status = get_node_health_status(node_id)

    return {
        'node': node,
        'is_available': not is_node_circuit_open(node_id),
        'health_status': health_status['status'],
        'message': health_status.get('message', 'Healthy'),
        'retry_in_seconds': health_status.get('retry_in_seconds', 0),
        'failure_count': health_status.get('failure_count', 0),
        'http_500_failures': health_status.get('http_500_failures', 0)
    }

def should_skip_stats_request(container_name: str) -> bool:
    """Check if we should skip stats request due to rate limiting"""
    current_time = time.time()
    last_request = stats_request_timestamps.get(container_name, 0)

    # Reduce cooldown to 3 seconds to allow more frequent updates
    if current_time - last_request < 3:  # Reduced from STATS_REQUEST_COOLDOWN
        logger.debug(f"Skipping stats request for {container_name} due to rate limiting")
        return True

    stats_request_timestamps[container_name] = current_time
    return False

def get_cached_vps_stats(container_name: str) -> Optional[Dict]:
    """Get cached VPS stats if available and not expired"""
    if container_name not in vps_stats_cache:
        return None

    cache_entry = vps_stats_cache[container_name]
    current_time = time.time()

    # Check if cache is expired
    if current_time - cache_entry['timestamp'] > VPS_STATS_CACHE_TIMEOUT:
        # Remove expired cache entry
        del vps_stats_cache[container_name]
        return None

    return cache_entry['stats']

def cache_vps_stats(container_name: str, stats: Dict):
    """Cache VPS stats for fallback during connection issues"""
    # Only cache if stats are valid (not error states)
    if stats.get('status') not in ['timeout', 'error', 'unknown', 'server_error', 'circuit_open', 'connection_error']:
        vps_stats_cache[container_name] = {
            'stats': stats.copy(),
            'timestamp': time.time()
        }

def cleanup_expired_cache():
    """Remove expired cache entries to prevent memory leaks"""
    current_time = time.time()
    expired_keys = []

    # Clean up VPS stats cache
    for container_name, cache_entry in vps_stats_cache.items():
        if current_time - cache_entry['timestamp'] > VPS_STATS_CACHE_TIMEOUT:
            expired_keys.append(container_name)

    for key in expired_keys:
        del vps_stats_cache[key]

    # Clean up rate limiting timestamps (older than 1 hour)
    rate_limit_expired = []
    for container_name, timestamp in stats_request_timestamps.items():
        if current_time - timestamp > 3600:  # 1 hour
            rate_limit_expired.append(container_name)

    for key in rate_limit_expired:
        del stats_request_timestamps[key]

    if expired_keys or rate_limit_expired:
        logger.debug(f"Cleaned up {len(expired_keys)} expired cache entries and {len(rate_limit_expired)} old rate limit entries")

def get_all_circuit_breaker_status():
    """Get status of all circuit breakers"""
    status = {}
    for node_id, breaker in node_circuit_breakers.items():
        node = get_node(node_id)
        node_name = node['name'] if node else f"Node {node_id}"

        is_open = is_node_circuit_open(node_id)
        status[node_id] = {
            'node_name': node_name,
            'is_open': is_open,
            'failures': breaker['failures'],
            'http_500_failures': breaker.get('http_500_failures', 0),
            'last_failure': breaker.get('last_failure', 0),
            'last_500_failure': breaker.get('last_500_failure', 0)
        }
    return status

async def get_container_stats(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get container statistics with improved error handling and data transformation"""
    if node_id is None:
        node_id = find_node_id_for_container(container_name)

    _pn = get_node(node_id)
    if is_proxmox_node(_pn):
        try:
            return await asyncio.to_thread(pve_container_stats, _pn, container_name)
        except Exception as e:
            logger.warning(f"[PVE] stats of {container_name} failed: {e}")
            cached = get_cached_vps_stats(container_name)
            if cached:
                return cached
            return {'status': 'connection_error', 'cpu': 0.0,
                    'ram': {'used': 0, 'total': 0, 'pct': 0.0}, 'disk': {'use_percent': '0%'},
                    'uptime': 'Unknown', 'processes': 0, 'network': {},
                    'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0}}

    # Check rate limiting for remote nodes to prevent overwhelming them
    node = get_node(node_id)
    if node and not node['is_local'] and should_skip_stats_request(container_name):
        # Return cached stats if available
        cached_stats = get_cached_vps_stats(container_name)
        if cached_stats:
            logger.debug(f"Returning cached stats for {container_name} due to rate limiting")
            return cached_stats

    # Check circuit breaker for remote nodes
    if node_id and is_node_circuit_open(node_id):
        logger.info(f"Circuit breaker open for node {node_id}, checking for cached stats")

        # Try to get cached stats first
        cached_stats = get_cached_vps_stats(container_name)
        if cached_stats:
            logger.info(f"Returning cached stats for {container_name} due to circuit breaker")
            # Mark as cached data
            cached_stats = cached_stats.copy()
            cached_stats['status'] = 'circuit_open_cached'
            cached_stats['uptime'] = 'Circuit Breaker Open (Cached Data)'
            return cached_stats

        # No cache available, return circuit breaker status
        return {
            "status": "circuit_open",
            "cpu": 0.0,
            "ram": {"used": 0, "total": 0, "pct": 0.0},
            "disk": {"use_percent": "0%"},
            "uptime": "Circuit Breaker Open",
            "processes": 0,
            "network": {},
            "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
        }

    node = get_node(node_id)
    if not node:
        logger.warning(f"Node {node_id} not found for container {container_name}")
        return {
            "status": "unknown",
            "cpu": 0.0,
            "ram": {"used": 0, "total": 0, "pct": 0.0},
            "disk": {"use_percent": "0%"},
            "uptime": "Unknown",
            "processes": 0,
            "network": {},
            "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
        }

    if node['is_local']:
        try:
            status = await get_container_status(container_name, node_id)
            logger.debug(f"Container {container_name} status from get_container_status: '{status}'")

            # Only get detailed stats if container is running
            if status == "running":
                logger.debug(f"Container {container_name} is running, fetching detailed stats")
                cpu = await get_container_cpu_pct_local(container_name, node_id)
                ram = await get_container_ram_local(container_name, node_id)
                disk = await get_container_disk_local(container_name, node_id)
                uptime = await get_container_uptime_local(container_name, node_id)
                processes = await get_container_processes_local(container_name, node_id)
                network = await get_container_network_local(container_name, node_id)

                # Get private IP for running containers
                try:
                    private_ip = await get_container_private_ip(container_name, node_id)
                except Exception as e:
                    logger.warning(f"Error getting private IP for {container_name}: {e}")
                    private_ip = "N/A"
            else:
                logger.debug(f"Container {container_name} is not running (status: {status}), using default stats")
                cpu = 0.0
                ram = {"used": 0, "total": 0, "pct": 0.0}
                disk = {"use_percent": "0%"}
                uptime = "Stopped"
                processes = 0
                network = {}
                private_ip = "N/A"

            result = {
                "status": status,
                "cpu": cpu,
                "ram": ram,
                "disk": disk,
                "uptime": uptime,
                "processes": processes,
                "network": network,
                "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}  # Default values
            }

            # Cache successful stats (including private IP if available)
            if private_ip != "N/A":
                result['private_ip'] = private_ip
            cache_vps_stats(container_name, result)

            logger.debug(f"Returning stats for {container_name}: status={result['status']}, cpu={result['cpu']}")
            return result
        except Exception as e:
            logger.error(f"Error getting local container stats for {container_name}: {e}", exc_info=True)
            return {
                "status": "unknown",
                "cpu": 0.0,
                "ram": {"used": 0, "total": 0, "pct": 0.0},
                "disk": {"use_percent": "0%"},
                "uptime": "Unknown",
                "processes": 0,
                "network": {},
                "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
            }
    else:
        try:
            import requests
            url = f"{node['url']}/api/container/stats"
            data = {"container": container_name}
            headers = {"X-API-Key": node["api_key"]}
            verify_ssl = bool(node.get('verify_ssl', 1))

            logger.debug(f"Fetching container stats from {node['name']}: {url} (verify_ssl={verify_ssl})")

            # Reduced timeout for faster failure detection and better user experience
            response = requests.post(url, json=data, headers=headers, timeout=8, verify=verify_ssl)  # Reduced to 8s
            response.raise_for_status()
            stats = response.json()

            # Record success for circuit breaker
            record_node_success(node_id)

            # Transform the response to match expected format
            # Node agent returns 'percent' but we need 'pct' for consistency
            ram_data = stats.get("ram", {"used": 0, "total": 0, "percent": 0.0})
            if isinstance(ram_data, dict):
                if "percent" in ram_data and "pct" not in ram_data:
                    ram_data["pct"] = ram_data["percent"]
                if "pct" not in ram_data:
                    ram_data["pct"] = 0.0
            else:
                ram_data = {"used": 0, "total": 0, "pct": 0.0}

            # Transform disk data - node returns string like "2G/10G (20%)"
            # We need dict with use_percent field
            disk_data = stats.get("disk", "Unknown")
            if isinstance(disk_data, str):
                if disk_data in ["Unknown", "Stopped", "N/A"]:
                    disk_data = {
                        "size": "Unknown",
                        "used": "Unknown",
                        "available": "Unknown",
                        "use_percent": "0%"
                    }
                else:
                    # Parse format like "2G/10G (20%)"
                    import re
                    match = re.match(r'(.+?)/(.+?)\s*\((.+?)\)', disk_data)
                    if match:
                        used, total, percent = match.groups()
                        disk_data = {
                            "size": total.strip(),
                            "used": used.strip(),
                            "available": "Unknown",
                            "use_percent": percent.strip()
                        }
                    else:
                        disk_data = {
                            "size": "Unknown",
                            "used": "Unknown",
                            "available": "Unknown",
                            "use_percent": "0%"
                        }
            elif not isinstance(disk_data, dict):
                disk_data = {"use_percent": "0%"}

            # Ensure use_percent exists
            if "use_percent" not in disk_data:
                disk_data["use_percent"] = "0%"

            result = {
                "status": stats.get("status", "unknown"),
                "cpu": float(stats.get("cpu", 0.0)),
                "ram": ram_data,
                "disk": disk_data,
                "uptime": stats.get("uptime", "Unknown"),
                "processes": stats.get("processes", 0),
                "network": stats.get("network", {}),
                "load_average": stats.get("load_average", {"1min": 0.0, "5min": 0.0, "15min": 0.0})
            }

            # Cache successful remote stats
            cache_vps_stats(container_name, result)

            return result

        except requests.exceptions.Timeout:
            # Don't log timeout warnings too frequently to reduce log spam
            last_timeout_log = getattr(record_node_failure, f'_last_timeout_log_{node_id}', 0)
            current_time = time.time()

            if current_time - last_timeout_log > 60:  # Only log timeout warnings every 60 seconds
                logger.warning(f"Timeout getting container stats from node {node['name']}")
                setattr(record_node_failure, f'_last_timeout_log_{node_id}', current_time)

            # Don't record failure immediately for timeout - it might be temporary

            # Try to get cached stats first
            cached_stats = get_cached_vps_stats(container_name)
            if cached_stats:
                logger.debug(f"Returning cached stats for {container_name} due to timeout")
                cached_stats = cached_stats.copy()
                cached_stats['status'] = 'timeout_cached'
                cached_stats['uptime'] = 'Connection Timeout (Cached Data)'
                return cached_stats

            # Only record failure if no cache available
            record_node_failure(node_id)

            return {
                "status": "timeout",
                "cpu": 0.0,
                "ram": {"used": 0, "total": 0, "pct": 0.0},
                "disk": {"use_percent": "0%"},
                "uptime": "Connection Timeout",
                "processes": 0,
                "network": {},
                "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
            }
        except requests.exceptions.ConnectionError:
            # Don't log connection error warnings too frequently to reduce log spam
            last_connection_log = getattr(record_node_failure, f'_last_connection_log_{node_id}', 0)
            current_time = time.time()

            if current_time - last_connection_log > 60:  # Only log connection warnings every 60 seconds
                logger.warning(f"Connection error getting container stats from node {node['name']}")
                setattr(record_node_failure, f'_last_connection_log_{node_id}', current_time)

            # Don't record failure immediately for connection error - it might be temporary

            # Try to get cached stats first
            cached_stats = get_cached_vps_stats(container_name)
            if cached_stats:
                logger.debug(f"Returning cached stats for {container_name} due to connection error")
                cached_stats = cached_stats.copy()
                cached_stats['status'] = 'connection_error_cached'
                cached_stats['uptime'] = 'Connection Error (Cached Data)'
                return cached_stats

            # Only record failure if no cache available
            record_node_failure(node_id)

            return {
                "status": "connection_error",
                "cpu": 0.0,
                "ram": {"used": 0, "total": 0, "pct": 0.0},
                "disk": {"use_percent": "0%"},
                "uptime": "Connection Error",
                "processes": 0,
                "network": {},
                "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
            }
        except requests.exceptions.HTTPError as e:
            # Handle HTTP errors specifically
            if hasattr(e, 'response') and hasattr(e.response, 'status_code'):
                status_code = e.response.status_code
                if status_code >= 500:
                    logger.error(f"HTTP {status_code} error getting container stats from node {node['name']}")
                    record_node_failure(node_id, is_http_500=True)
                    return {
                        "status": "server_error",
                        "cpu": 0.0,
                        "ram": {"used": 0, "total": 0, "pct": 0.0},
                        "disk": {"use_percent": "0%"},
                        "uptime": "Unknown",
                        "processes": 0,
                        "network": {},
                        "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
                    }
                else:
                    logger.warning(f"HTTP {status_code} error getting container stats from node {node['name']}")
                    record_node_failure(node_id)
                    return {
                        "status": "unknown",
                        "cpu": 0.0,
                        "ram": {"used": 0, "total": 0, "pct": 0.0},
                        "disk": {"use_percent": "0%"},
                        "uptime": "Unknown",
                        "processes": 0,
                        "network": {},
                        "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
                    }
            else:
                logger.warning(f"HTTP error getting container stats from node {node['name']}: {e}")
                record_node_failure(node_id)
                return {
                    "status": "unknown",
                    "cpu": 0.0,
                    "ram": {"used": 0, "total": 0, "pct": 0.0},
                    "disk": {"use_percent": "0%"},
                    "uptime": "Unknown",
                    "processes": 0,
                    "network": {},
                    "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
                }
        except Exception as e:
            logger.error(f"Failed to get container stats from node {node['name']}: {e}", exc_info=True)
            record_node_failure(node_id)
            return {
                "status": "unknown",
                "cpu": 0.0,
                "ram": {"used": 0, "total": 0, "pct": 0.0},
                "disk": {"use_percent": "0%"},
                "uptime": "Unknown",
                "processes": 0,
                "network": {},
                "load_average": {"1min": 0.0, "5min": 0.0, "15min": 0.0}
            }

async def get_container_cpu_pct_local(container_name: str, node_id: int) -> float:
    """Get container CPU usage - simplified and reliable method"""
    try:
        # Method 1: Simple sh script with /proc/stat sampling (most compatible)
        simple_script = r"""sh -c '
cat /proc/stat | grep "^cpu " > /tmp/cpu1
sleep 1
cat /proc/stat | grep "^cpu " > /tmp/cpu2
awk "{
    getline < \"/tmp/cpu1\"
    u1=\$2; n1=\$3; s1=\$4; i1=\$5
    getline < \"/tmp/cpu2\"
    u2=\$2; n2=\$3; s2=\$4; i2=\$5
    total=(u2-u1)+(n2-n1)+(s2-s1)+(i2-i1)
    used=(u2-u1)+(n2-n1)+(s2-s1)
    if(total>0) print (used*100)/total; else print 0
}" /tmp/cpu2
rm -f /tmp/cpu1 /tmp/cpu2
'"""
        try:
            result = await execute_lxc(container_name, f"exec {container_name} -- {simple_script}", node_id=node_id)
            cpu_pct = float(result.strip())
            if 0 <= cpu_pct <= 100:
                logger.debug(f"CPU for {container_name}: {cpu_pct}%")
                return round(cpu_pct, 2)
        except Exception as e:
            logger.debug(f"Simple sh script failed for {container_name}: {e}")

        # Method 2: Even simpler - just use top with proper parsing
        try:
            result = await execute_lxc(container_name, f"exec {container_name} -- sh -c 'top -bn1 | grep \"Cpu(s)\"'", node_id=node_id)
            if result:
                # Parse output like: %Cpu(s):  2.3 us,  1.2 sy,  0.0 ni, 96.5 id
                import re
                # Look for idle percentage
                idle_match = re.search(r'(\d+\.?\d*)\s*id', result)
                if idle_match:
                    idle = float(idle_match.group(1))
                    cpu_pct = 100.0 - idle
                    logger.debug(f"CPU for {container_name} (top): {cpu_pct}%")
                    return round(cpu_pct, 2)
        except Exception as e:
            logger.debug(f"Top method failed for {container_name}: {e}")

        # Method 3: Use vmstat if available
        try:
            result = await execute_lxc(container_name, f"exec {container_name} -- sh -c 'vmstat 1 2 | tail -1'", node_id=node_id)
            if result:
                parts = result.split()
                if len(parts) >= 15:
                    # vmstat output: idle is usually column 15 (0-indexed: 14)
                    idle = float(parts[14])
                    cpu_pct = 100.0 - idle
                    logger.debug(f"CPU for {container_name} (vmstat): {cpu_pct}%")
                    return round(cpu_pct, 2)
        except Exception as e:
            logger.debug(f"vmstat method failed for {container_name}: {e}")

        # Method 4: Direct /proc/stat read with inline calculation
        try:
            result = await execute_lxc(container_name,
                f"exec {container_name} -- sh -c 'grep \"^cpu \" /proc/stat && sleep 1 && grep \"^cpu \" /proc/stat'",
                node_id=node_id)

            lines = [line for line in result.split('\n') if line.startswith('cpu ')]
            if len(lines) >= 2:
                # Parse first reading
                fields1 = [int(x) for x in lines[0].split()[1:8]]
                total1 = sum(fields1)
                idle1 = fields1[3]

                # Parse second reading
                fields2 = [int(x) for x in lines[1].split()[1:8]]
                total2 = sum(fields2)
                idle2 = fields2[3]

                # Calculate delta
                total_delta = total2 - total1
                idle_delta = idle2 - idle1

                if total_delta > 0:
                    cpu_pct = 100.0 * (total_delta - idle_delta) / total_delta
                    logger.debug(f"CPU for {container_name} (/proc/stat): {cpu_pct}%")
                    return round(cpu_pct, 2)
        except Exception as e:
            logger.debug(f"/proc/stat method failed for {container_name}: {e}")

        logger.warning(f"All CPU detection methods failed for {container_name}, returning 0")
        return 0.0

    except Exception as e:
        logger.error(f"Error getting CPU for {container_name}: {e}")
        return 0.0
        logger.error(f"Error getting CPU for {container_name}: {e}")
        return 0.0

async def get_container_ram_local(container_name: str, node_id: int) -> Dict:
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- free -m", node_id=node_id)
        lines = result.split('\n')
        if len(lines) > 1:
            parts = lines[1].split()
            total = int(parts[1])
            used = int(parts[2])
            free = int(parts[3])
            pct = (used / total * 100) if total > 0 else 0.0
            return {'used': used, 'total': total, 'free': free, 'pct': pct}
        return {'used': 0, 'total': 0, 'free': 0, 'pct': 0.0}
    except Exception as e:
        logger.error(f"Error getting RAM for {container_name}: {e}")
        return {'used': 0, 'total': 0, 'free': 0, 'pct': 0.0}

async def get_container_disk_local(container_name: str, node_id: int) -> Dict:
    try:
        result = await execute_lxc(
            container_name,
            f"exec {container_name} -- df -h /",
            node_id=node_id
        )

        lines = result.strip().split("\n")

        # Parse the output (skip header)
        if len(lines) >= 2:
            # Get the data line (could be line 1 or 2 depending on format)
            for line in lines[1:]:
                parts = line.split()

                if len(parts) >= 6:
                    filesystem, size, used, avail, usep, mount = parts[:6]

                    return {
                        "filesystem": filesystem,
                        "size": size,
                        "used": used,
                        "available": avail,
                        "use_percent": usep,
                        "mounted": mount,
                    }
                elif len(parts) >= 5:
                    # Sometimes mount point might be missing or format is different
                    size, used, avail, usep = parts[0], parts[1], parts[2], parts[3]

                    return {
                        "filesystem": "rootfs",
                        "size": size,
                        "used": used,
                        "available": avail,
                        "use_percent": usep,
                        "mounted": "/",
                    }

        # Fallback: try df -hP for POSIX format
        try:
            result = await execute_lxc(
                container_name,
                f"exec {container_name} -- df -hP /",
                node_id=node_id
            )

            lines = result.strip().split("\n")
            if len(lines) >= 2:
                parts = lines[1].split()
                if len(parts) >= 5:
                    return {
                        "filesystem": parts[0],
                        "size": parts[1],
                        "used": parts[2],
                        "available": parts[3],
                        "use_percent": parts[4],
                        "mounted": parts[5] if len(parts) > 5 else "/",
                    }
        except Exception as e:
            logger.debug(f"df -hP fallback failed for {container_name}: {e}")

        return {
            "size": "Unknown",
            "used": "Unknown",
            "available": "Unknown",
            "use_percent": "0%"
        }

    except Exception as e:
        logger.error(f"Error getting disk for {container_name}: {e}")
        return {
            "size": "Unknown",
            "used": "Unknown",
            "available": "Unknown",
            "use_percent": "0%"
        }

async def get_container_uptime_local(container_name: str, node_id: int) -> str:
    """Get container uptime with improved parsing"""
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- uptime -p", node_id=node_id, timeout=3)
        if result and result.strip():
            return result.strip()
    except Exception as e:
        logger.debug(f"uptime -p failed for {container_name}: {e}")

    # Fallback to regular uptime
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- uptime", node_id=node_id, timeout=3)
        if result and result.strip():
            return result.strip()
    except Exception as e:
        logger.debug(f"uptime failed for {container_name}: {e}")

    # Fallback to /proc/uptime
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- cat /proc/uptime", node_id=node_id, timeout=3)
        if result:
            uptime_seconds = float(result.split()[0])
            days = int(uptime_seconds // 86400)
            hours = int((uptime_seconds % 86400) // 3600)
            minutes = int((uptime_seconds % 3600) // 60)

            parts = []
            if days > 0:
                parts.append(f"{days}d")
            if hours > 0:
                parts.append(f"{hours}h")
            if minutes > 0 or not parts:
                parts.append(f"{minutes}m")

            return " ".join(parts)
    except Exception as e:
        logger.debug(f"/proc/uptime failed for {container_name}: {e}")

    logger.warning(f"All uptime methods failed for {container_name}")
    return "Unknown"

async def get_container_processes_local(container_name: str, node_id: int) -> int:
    """Get container process count with improved error handling"""
    try:
        # Method 1: ps aux | wc -l
        result = await execute_lxc(container_name, f"exec {container_name} -- sh -c 'ps aux | wc -l'", node_id=node_id, timeout=3)
        if result and result.strip().isdigit():
            # Subtract 1 for header line
            count = int(result.strip()) - 1
            return max(0, count)
    except Exception as e:
        logger.debug(f"ps aux method failed for {container_name}: {e}")

    # Method 2: ps -e | wc -l
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- sh -c 'ps -e | wc -l'", node_id=node_id, timeout=3)
        if result and result.strip().isdigit():
            count = int(result.strip()) - 1
            return max(0, count)
    except Exception as e:
        logger.debug(f"ps -e method failed for {container_name}: {e}")

    # Method 3: Count /proc directories
    try:
        result = await execute_lxc(container_name, f"exec {container_name} -- sh -c 'ls -d /proc/[0-9]* | wc -l'", node_id=node_id, timeout=3)
        if result and result.strip().isdigit():
            return int(result.strip())
    except Exception as e:
        logger.debug(f"/proc count method failed for {container_name}: {e}")

    logger.warning(f"All process count methods failed for {container_name}")
    return 0

async def get_container_network_local(container_name: str, node_id: int) -> Dict:
    """Get container network information with improved parsing"""
    ips = []

    try:
        # Method 1: ip addr show
        result = await execute_lxc(container_name, f"exec {container_name} -- ip addr show", node_id=node_id, timeout=3)
        if result:
            for line in result.split('\n'):
                if 'inet ' in line and '127.0.0.1' not in line:
                    parts = line.strip().split()
                    if len(parts) >= 2:
                        ip = parts[1].split('/')[0]
                        if ip not in ips:
                            ips.append(ip)
    except Exception as e:
        logger.debug(f"ip addr method failed for {container_name}: {e}")

    # Method 2: hostname -I (fallback)
    if not ips:
        try:
            result = await execute_lxc(container_name, f"exec {container_name} -- hostname -I", node_id=node_id, timeout=3)
            if result:
                for ip in result.strip().split():
                    if ip and ip != '127.0.0.1' and ip not in ips:
                        ips.append(ip)
        except Exception as e:
            logger.debug(f"hostname -I method failed for {container_name}: {e}")

    return {'ips': ips}

async def get_container_private_ip(container_name: str, node_id: int, public_ip: str = None) -> str:
    """Get the private IP address of the container (internal LXC IP)"""
    _pn = get_node(node_id)
    if is_proxmox_node(_pn):
        try:
            return await asyncio.to_thread(pve_guest_ip, _pn, container_name)
        except Exception:
            return 'N/A'

    # The routed public IP's NIC is *supposed* to come up as eth1, but LXD
    # only renames it that if the guest's udev/network stack cooperates —
    # it doesn't always ("direct" routed IP on some images/kernels keeps the
    # new NIC's kernel name instead of eth1). When that happens, looking for
    # "eth0" or excluding "eth1" by name isn't reliable, so whenever we know
    # the VPS's actual public IP (passed in, or looked up from the DB by
    # container name), exclude that exact address by value instead — that
    # can never misidentify the public IP as private, regardless of which
    # interface name it ended up on.
    if public_ip is None:
        try:
            _vps = get_vps_by_container(container_name)
            public_ip = (_vps or {}).get('ip_address') or None
        except Exception:
            public_ip = None
    public_ip = (public_ip or '').strip() or None

    try:
        # eth0 is always the container's real/internal (bridge-facing) interface
        # in our network setup — eth1, when present, is either a cosmetic dummy
        # alias (AWS/Oracle/Azure NAT mode) or the actual routed public-IP NIC
        # (direct mode). `hostname -I` / a blind `ip addr show` instead picks
        # whichever interface the kernel happens to list first, which on a
        # routed VPS is often eth1 — showing the PUBLIC IP in the "Private IP"
        # field (and the panel's own public-IP field ends up looking wrong by
        # comparison). Ask for eth0 specifically first.
        result = await execute_lxc(
            container_name,
            f"exec {container_name} -- sh -c "
            "\"ip -4 -o addr show eth0 2>/dev/null | awk '{print $4}' | cut -d/ -f1 | head -n1\"",
            node_id=node_id,
        )
        ip = (result or "").strip().splitlines()[0].strip() if result else ""
        if ip and not ip.startswith("127.") and ip != public_ip:
            return ip

        # Fallback (no eth0, or eth0 itself turned out to carry the public IP
        # because the routed NIC didn't rename to eth1): scan every interface,
        # skip lo/eth1 by name AND skip the known public IP by value — the
        # value check is what actually guarantees correctness when the naming
        # didn't go as expected.
        result = await execute_lxc(container_name, f"exec {container_name} -- ip addr show", node_id=node_id)
        if result:
            current_if = None
            candidates = []
            for line in result.split('\n'):
                m = re.match(r'^\d+:\s+([^:@]+)[:@]', line)
                if m:
                    current_if = m.group(1).strip()
                    continue
                if 'inet ' in line:
                    parts = line.strip().split()
                    if len(parts) >= 2:
                        ip = parts[1].split('/')[0]
                        if ip.startswith('127.') or ip == public_ip:
                            continue
                        if current_if in (None, 'lo', 'eth1'):
                            continue
                        candidates.append(ip)
            if candidates:
                return candidates[0]

        return "N/A"
    except Exception as e:
        logger.error(f"Error getting private IP for {container_name}: {e}")
        return "N/A"

# ============================================================================
# Register API Blueprint
# ============================================================================
from api import api_bp
app.register_blueprint(api_bp)
logger.info("API blueprint registered at /api/v1")

# ============================================================================
# Web Routes - Authentication
# ============================================================================
@app.route('/')
def index():
    if current_user.is_authenticated:
        return redirect(url_for('dashboard'))
    return render_template('index.html', panel_name=get_setting('site_name', 'HVM PANEL'))

# ============================================================================
# AUTHENTICATION ROUTES
# ============================================================================

@app.route('/login', methods=['GET', 'POST'])
def login():
    if current_user.is_authenticated:
        return redirect(url_for('dashboard'))

    if request.method == 'POST':
        username_or_email = request.form.get('username')  # Can be username or email
        password = request.form.get('password')
        remember = request.form.get('remember') == 'on'

        # Try to find user by username first, then by email
        user = User.get_by_username(username_or_email)
        if not user:
            user = User.get_by_email(username_or_email)

        if user and check_password_hash(user.password_hash, password):
            if user.two_factor_enabled:
                session['2fa_user_id'] = user.id
                return redirect(url_for('two_factor'))

            login_user(user, remember=remember)
            now = datetime.now().isoformat()
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('UPDATE users SET last_login = ?, last_active = ? WHERE id = ?',
                           (now, now, user.id))
                conn.commit()

            log_activity(user.id, 'login', 'auth', None, {'ip': request.remote_addr})
            create_notification(user.id, 'info', 'New Login', f'New login from {request.remote_addr}', expires_in=86400)
            flash(f'Welcome back, {user.username}!', 'success')

            next_page = request.args.get('next')
            return redirect(next_page) if next_page else redirect(url_for('dashboard'))
        else:
            flash('Invalid username/email or password', 'danger')
            log_activity(None, 'login_failed', 'auth', None, {'username_or_email': username_or_email, 'ip': request.remote_addr})

    return render_template('login.html', panel_name=get_setting('site_name', 'HVM PANEL'))

@app.route('/2fa', methods=['GET', 'POST'])
def two_factor():
    if '2fa_user_id' not in session:
        return redirect(url_for('login'))

    if request.method == 'POST':
        code = request.form.get('code')
        user_id = session.pop('2fa_user_id', None)
        user = User.get(user_id)
        if user:
            login_user(user)
            now = datetime.now().isoformat()
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('UPDATE users SET last_login = ?, last_active = ? WHERE id = ?',
                           (now, now, user.id))
                conn.commit()
            flash(f'Welcome back, {user.username}!', 'success')
            return redirect(url_for('dashboard'))
        else:
            flash('Invalid 2FA code', 'danger')

    return render_template('2fa.html', panel_name=get_setting('site_name', 'HVM PANEL'))

@app.route('/register', methods=['GET', 'POST'])
def register():
    if current_user.is_authenticated:
        return redirect(url_for('dashboard'))

    registration_enabled = get_setting('registration_enabled', '1')
    if registration_enabled != '1':
        flash('Registration is currently disabled', 'warning')
        return redirect(url_for('login'))

    if request.method == 'POST':
        username = request.form.get('username')
        email = request.form.get('email')
        password = request.form.get('password')
        confirm_password = request.form.get('confirm_password')
        terms = request.form.get('terms') == 'on'

        if not terms:
            flash('You must accept the terms of service', 'danger')
            return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

        if password != confirm_password:
            flash('Passwords do not match', 'danger')
            return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

        if len(password) < 8:
            flash('Password must be at least 8 characters', 'danger')
            return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

        if User.get_by_username(username):
            flash('Username already taken', 'danger')
            return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

        if User.get_by_email(email):
            flash('Email already registered', 'danger')
            return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

        password_hash = generate_password_hash(password)
        api_key = generate_api_key()
        now = datetime.now().isoformat()

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''INSERT INTO users
                (username, email, password_hash, is_admin, is_main_admin, created_at, last_login, api_key, preferences)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (username, email, password_hash, 0, 0, now, now, api_key, '{}'))
            user_id = cur.lastrowid

            default_quota = int(get_setting('default_port_quota', '5'))
            cur.execute('INSERT INTO port_allocations (user_id, allocated_ports, used_ports, updated_at) VALUES (?, ?, ?, ?)',
                       (user_id, default_quota, 0, now))
            conn.commit()

        log_activity(user_id, 'register', 'auth', None, {'username': username, 'email': email})
        create_notification(user_id, 'success', 'Welcome!', f'Welcome to {get_setting("site_name", "HVM PANEL")}! Your account has been created.')
        flash('Registration successful! Please log in.', 'success')
        return redirect(url_for('login'))

    return render_template('register.html', panel_name=get_setting('site_name', 'HVM PANEL'))

# ============================================================================
# Discord OAuth Authentication
# ============================================================================

@app.route('/auth/discord/login')
def discord_login():
    """Initiate Discord OAuth login"""
    if not get_setting('discord_auth_enabled', '0') == '1':
        flash('Discord authentication is not enabled', 'danger')
        return redirect(url_for('login'))

    client_id = get_setting('discord_client_id', '')
    redirect_uri = get_setting('discord_redirect_uri', '')

    if not client_id or not redirect_uri:
        flash('Discord authentication is not configured', 'danger')
        return redirect(url_for('login'))

    # Generate state for CSRF protection
    state = secrets.token_urlsafe(32)
    session['discord_oauth_state'] = state
    session['discord_oauth_action'] = 'login'

    # Build Discord OAuth URL
    params = {
        'client_id': client_id,
        'redirect_uri': redirect_uri,
        'response_type': 'code',
        'scope': 'identify email',
        'state': state
    }

    oauth_url = f"https://discord.com/api/oauth2/authorize?{urlencode(params)}"
    return redirect(oauth_url)

@app.route('/auth/discord/register')
def discord_register():
    """Initiate Discord OAuth registration"""
    if not get_setting('discord_auth_enabled', '0') == '1':
        flash('Discord authentication is not enabled', 'danger')
        return redirect(url_for('register'))

    if not get_setting('registration_enabled', '1') == '1':
        flash('Registration is currently disabled', 'danger')
        return redirect(url_for('login'))

    client_id = get_setting('discord_client_id', '')
    redirect_uri = get_setting('discord_redirect_uri', '')

    if not client_id or not redirect_uri:
        flash('Discord authentication is not configured', 'danger')
        return redirect(url_for('register'))

    # Generate state for CSRF protection
    state = secrets.token_urlsafe(32)
    session['discord_oauth_state'] = state
    session['discord_oauth_action'] = 'register'

    # Build Discord OAuth URL
    params = {
        'client_id': client_id,
        'redirect_uri': redirect_uri,
        'response_type': 'code',
        'scope': 'identify email',
        'state': state
    }

    oauth_url = f"https://discord.com/api/oauth2/authorize?{urlencode(params)}"
    return redirect(oauth_url)

@app.route('/auth/discord/callback')
def discord_callback():
    """Handle Discord OAuth callback"""
    # Verify state
    state = request.args.get('state')
    if not state or state != session.get('discord_oauth_state'):
        flash('Invalid OAuth state', 'danger')
        return redirect(url_for('login'))

    # Get authorization code
    code = request.args.get('code')
    error = request.args.get('error')

    if error:
        flash(f'Discord authorization failed: {error}', 'danger')
        return redirect(url_for('login'))

    if not code:
        flash('No authorization code received', 'danger')
        return redirect(url_for('login'))

    # Exchange code for access token
    client_id = get_setting('discord_client_id', '')
    client_secret = get_setting('discord_client_secret', '')
    redirect_uri = get_setting('discord_redirect_uri', '')

    token_data = {
        'client_id': client_id,
        'client_secret': client_secret,
        'grant_type': 'authorization_code',
        'code': code,
        'redirect_uri': redirect_uri
    }

    headers = {'Content-Type': 'application/x-www-form-urlencoded'}

    try:
        token_response = requests.post(
            'https://discord.com/api/oauth2/token',
            data=token_data,
            headers=headers,
            timeout=10
        )
        token_response.raise_for_status()
        token_json = token_response.json()
        access_token = token_json['access_token']
    except Exception as e:
        logger.error(f"Discord token exchange error: {e}")
        flash('Failed to authenticate with Discord', 'danger')
        return redirect(url_for('login'))

    # Fetch user info from Discord
    try:
        user_response = requests.get(
            'https://discord.com/api/users/@me',
            headers={'Authorization': f'Bearer {access_token}'},
            timeout=10
        )
        user_response.raise_for_status()
        discord_user = user_response.json()
    except Exception as e:
        logger.error(f"Discord user fetch error: {e}")
        flash('Failed to fetch user information from Discord', 'danger')
        return redirect(url_for('login'))

    discord_id = discord_user['id']
    discord_username = f"{discord_user['username']}#{discord_user['discriminator']}" if discord_user.get('discriminator') and discord_user.get('discriminator') != '0' else discord_user['username']
    discord_email = discord_user.get('email')
    discord_avatar = discord_user.get('avatar')

    action = session.get('discord_oauth_action', 'login')

    # Clean up session
    session.pop('discord_oauth_state', None)
    session.pop('discord_oauth_action', None)

    with get_db() as conn:
        cur = conn.cursor()

        # Check if Discord ID already exists
        cur.execute('SELECT * FROM users WHERE discord_id = ?', (discord_id,))
        existing_user = cur.fetchone()

        if action == 'login':
            if existing_user:
                # Log in existing user
                user = User(dict(existing_user))  # Convert Row to dict
                login_user(user, remember=True)

                # Update last login and profile picture from Discord
                profile_picture = None
                if discord_avatar:
                    profile_picture = f"https://cdn.discordapp.com/avatars/{discord_id}/{discord_avatar}.png"

                cur.execute('UPDATE users SET last_login = ?, last_active = ?, discord_username = ?, discord_avatar = ?, discord_email = ?, profile_picture = ? WHERE id = ?',
                          (datetime.now().isoformat(), datetime.now().isoformat(), discord_username, discord_avatar, discord_email, profile_picture, user.id))
                conn.commit()

                log_activity(user.id, 'login_discord', 'auth', str(user.id))
                flash(f'Welcome back, {user.username}!', 'success')
                return redirect(url_for('dashboard'))
            else:
                # Check if auto-registration is enabled
                if get_setting('discord_auto_register', '0') == '1':
                    # Auto-register new user
                    return discord_auto_register(discord_id, discord_username, discord_email, discord_avatar)
                else:
                    flash('No account found with this Discord account. Please register first.', 'warning')
                    return redirect(url_for('register'))

        elif action == 'register':
            if existing_user:
                flash('This Discord account is already registered. Please log in instead.', 'warning')
                return redirect(url_for('login'))
            else:
                # Register new user
                return discord_auto_register(discord_id, discord_username, discord_email, discord_avatar)

        elif action == 'link':
            # Link Discord to existing logged-in user
            if not current_user.is_authenticated:
                flash('You must be logged in to link Discord', 'danger')
                return redirect(url_for('login'))

            # Check if Discord ID is already linked to another account
            if existing_user and existing_user['id'] != current_user.id:
                flash(f'This Discord account is already linked to another user', 'danger')
                return redirect(url_for('profile'))

            # Generate Discord avatar URL
            profile_picture = None
            if discord_avatar:
                profile_picture = f"https://cdn.discordapp.com/avatars/{discord_id}/{discord_avatar}.png"

            # Update current user with Discord info
            cur.execute('''UPDATE users
                SET discord_id = ?, discord_username = ?, discord_avatar = ?, discord_email = ?, profile_picture = ?
                WHERE id = ?''',
                (discord_id, discord_username, discord_avatar, discord_email, profile_picture, current_user.id))
            conn.commit()

            flash('Discord account linked successfully!', 'success')
            log_activity(current_user.id, 'link_discord', 'auth', str(current_user.id))
            return redirect(url_for('profile'))

    flash('An error occurred during authentication', 'danger')
    return redirect(url_for('login'))

def discord_auto_register(discord_id, discord_username, discord_email, discord_avatar):
    """Auto-register a new user from Discord"""
    try:
        with get_db() as conn:
            cur = conn.cursor()

            # Generate username from Discord username
            base_username = discord_username.split('#')[0].lower()
            base_username = re.sub(r'[^a-z0-9_]', '', base_username)

            # Ensure unique username
            username = base_username
            counter = 1
            while True:
                cur.execute('SELECT id FROM users WHERE username = ?', (username,))
                if not cur.fetchone():
                    break
                username = f"{base_username}{counter}"
                counter += 1

            # Use Discord email or generate placeholder
            email = discord_email if discord_email else f"{username}@discord.local"

            # Ensure unique email
            counter = 1
            original_email = email
            while True:
                cur.execute('SELECT id FROM users WHERE email = ?', (email,))
                if not cur.fetchone():
                    break
                email = f"{username}{counter}@discord.local"
                counter += 1

            # Generate Discord avatar URL
            profile_picture = None
            if discord_avatar:
                # Discord CDN URL format: https://cdn.discordapp.com/avatars/{user_id}/{avatar_hash}.png
                profile_picture = f"https://cdn.discordapp.com/avatars/{discord_id}/{discord_avatar}.png"

            # Generate random password (user won't need it)
            random_password = secrets.token_urlsafe(32)
            password_hash = generate_password_hash(random_password)
            api_key = generate_api_key()

            now = datetime.now().isoformat()

            # Create user with profile picture
            cur.execute('''INSERT INTO users
                (username, email, password_hash, is_admin, is_main_admin, created_at, last_login, last_active, api_key, preferences,
                 discord_id, discord_username, discord_avatar, discord_email, profile_picture)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (username, email, password_hash, 0, 0, now, now, now, api_key, '{}',
                 discord_id, discord_username, discord_avatar, discord_email, profile_picture))

            user_id = cur.lastrowid

            # Initialize port allocations
            default_quota = int(get_setting('default_port_quota', '5'))
            cur.execute('INSERT INTO port_allocations (user_id, allocated_ports, used_ports, updated_at) VALUES (?, ?, ?, ?)',
                       (user_id, default_quota, 0, now))

            conn.commit()

            # Log in the new user
            cur.execute('SELECT * FROM users WHERE id = ?', (user_id,))
            user_row = cur.fetchone()
            user = User(dict(user_row))  # Convert Row to dict
            login_user(user, remember=True)

            log_activity(user.id, 'register_discord', 'auth', str(user.id))
            create_notification(user.id, 'success', 'Welcome!', f'Welcome to {get_setting("site_name", "HVM Panel")}, {username}! Your account has been created.')
            flash(f'Welcome to {get_setting("site_name", "HVM Panel")}, {username}! Your account has been created.', 'success')
            return redirect(url_for('dashboard'))

    except Exception as e:
        logger.error(f"Discord auto-register error: {e}")
        flash('Failed to create account. Please try again.', 'danger')
        return redirect(url_for('register'))

@app.route('/auth/discord/link')
@login_required
def discord_link():
    """Link Discord account to existing user"""
    if not get_setting('discord_auth_enabled', '0') == '1':
        flash('Discord authentication is not enabled', 'danger')
        return redirect(url_for('profile'))

    client_id = get_setting('discord_client_id', '')
    redirect_uri = get_setting('discord_redirect_uri', '')

    if not client_id or not redirect_uri:
        flash('Discord authentication is not configured', 'danger')
        return redirect(url_for('profile'))

    # Generate state for CSRF protection
    state = secrets.token_urlsafe(32)
    session['discord_oauth_state'] = state
    session['discord_oauth_action'] = 'link'

    # Build Discord OAuth URL
    params = {
        'client_id': client_id,
        'redirect_uri': redirect_uri,
        'response_type': 'code',
        'scope': 'identify email',
        'state': state
    }

    oauth_url = f"https://discord.com/api/oauth2/authorize?{urlencode(params)}"
    return redirect(oauth_url)

@app.route('/auth/discord/link-callback')
@login_required
def discord_link_callback():
    """Handle Discord account linking callback"""
    # Verify state
    state = request.args.get('state')
    if not state or state != session.get('discord_oauth_state'):
        flash('Invalid OAuth state', 'danger')
        return redirect(url_for('profile'))

    code = request.args.get('code')
    if not code:
        flash('No authorization code received', 'danger')
        return redirect(url_for('profile'))

    # Exchange code for token
    client_id = get_setting('discord_client_id', '')
    client_secret = get_setting('discord_client_secret', '')
    redirect_uri = get_setting('discord_redirect_uri', '').replace('/callback', '/link-callback')

    token_data = {
        'client_id': client_id,
        'client_secret': client_secret,
        'grant_type': 'authorization_code',
        'code': code,
        'redirect_uri': redirect_uri
    }

    headers = {'Content-Type': 'application/x-www-form-urlencoded'}

    try:
        token_response = requests.post(
            'https://discord.com/api/oauth2/token',
            data=token_data,
            headers=headers,
            timeout=10
        )
        token_response.raise_for_status()
        token_json = token_response.json()
        access_token = token_json['access_token']

        # Fetch user info
        user_response = requests.get(
            'https://discord.com/api/users/@me',
            headers={'Authorization': f'Bearer {access_token}'},
            timeout=10
        )
        user_response.raise_for_status()
        discord_user = user_response.json()

        discord_id = discord_user['id']
        discord_username = f"{discord_user['username']}#{discord_user['discriminator']}" if discord_user.get('discriminator') and discord_user.get('discriminator') != '0' else discord_user['username']
        discord_email = discord_user.get('email')
        discord_avatar = discord_user.get('avatar')

        # Clean up session
        session.pop('discord_oauth_state', None)
        session.pop('discord_oauth_action', None)

        # Update current user with Discord info
        with get_db() as conn:
            cur = conn.cursor()

            # Check if Discord ID is already linked to another account
            cur.execute('SELECT id, username FROM users WHERE discord_id = ? AND id != ?', (discord_id, current_user.id))
            other_user = cur.fetchone()
            if other_user:
                flash(f'This Discord account is already linked to another user ({other_user[1]})', 'danger')
                return redirect(url_for('profile'))

            # Generate Discord avatar URL
            profile_picture = None
            if discord_avatar:
                profile_picture = f"https://cdn.discordapp.com/avatars/{discord_id}/{discord_avatar}.png"

            cur.execute('''UPDATE users
                SET discord_id = ?, discord_username = ?, discord_avatar = ?, discord_email = ?, profile_picture = ?
                WHERE id = ?''',
                (discord_id, discord_username, discord_avatar, discord_email, profile_picture, current_user.id))
            conn.commit()

        flash('Discord account linked successfully!', 'success')
        log_activity(current_user.id, 'link_discord', 'auth', str(current_user.id))

    except Exception as e:
        logger.error(f"Discord link error: {e}")
        flash('Failed to link Discord account', 'danger')

    return redirect(url_for('profile'))

@app.route('/auth/discord/unlink', methods=['POST'])
@login_required
def discord_unlink():
    """Unlink Discord account from user"""
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE users
                SET discord_id = NULL, discord_username = NULL, discord_avatar = NULL, discord_email = NULL
                WHERE id = ?''',
                (current_user.id,))
            conn.commit()

        flash('Discord account unlinked successfully', 'success')
        log_activity(current_user.id, 'unlink_discord', 'auth', str(current_user.id))
    except Exception as e:
        logger.error(f"Discord unlink error: {e}")
        flash('Failed to unlink Discord account', 'danger')

    return redirect(url_for('profile'))

@app.route('/logout')
@login_required
def logout():
    log_activity(current_user.id, 'logout', 'auth')
    logout_user()
    flash('You have been logged out', 'info')
    return redirect(url_for('index'))

def send_email(to_email, subject, body, html_body=None):
    """Send email using SMTP configuration from settings"""
    try:
        import smtplib
        from email.mime.text import MIMEText
        from email.mime.multipart import MIMEMultipart

        # Get SMTP settings
        smtp_host = get_setting('smtp_host', '')
        smtp_port = int(get_setting('smtp_port', '587'))
        smtp_username = get_setting('smtp_username', '')
        smtp_password = get_setting('smtp_password', '')
        smtp_use_tls = get_setting('smtp_use_tls', '1') == '1'
        smtp_use_ssl = get_setting('smtp_use_ssl', '0') == '1'
        smtp_from_email = get_setting('smtp_from_email', smtp_username)
        smtp_from_name = get_setting('smtp_from_name', get_setting('site_name', 'HVM Panel'))

        if not smtp_host or not smtp_username or not smtp_password:
            logger.error("SMTP configuration incomplete")
            return False, "SMTP not configured"

        # Create message
        msg = MIMEMultipart('alternative')
        msg['Subject'] = subject
        msg['From'] = f"{smtp_from_name} <{smtp_from_email}>"
        msg['To'] = to_email

        # Add text part
        text_part = MIMEText(body, 'plain')
        msg.attach(text_part)

        # Add HTML part if provided
        if html_body:
            html_part = MIMEText(html_body, 'html')
            msg.attach(html_part)

        # Connect to server and send email
        if smtp_use_ssl:
            server = smtplib.SMTP_SSL(smtp_host, smtp_port)
        else:
            server = smtplib.SMTP(smtp_host, smtp_port)
            if smtp_use_tls:
                server.starttls()

        server.login(smtp_username, smtp_password)
        server.send_message(msg)
        server.quit()

        logger.info(f"Email sent successfully to {to_email}")
        return True, "Email sent successfully"

    except Exception as e:
        logger.error(f"Failed to send email to {to_email}: {e}")
        return False, str(e)

def generate_password_reset_token(user_id):
    """Generate a secure password reset token"""
    import secrets
    import hashlib

    # Generate a random token
    token = secrets.token_urlsafe(32)

    # Store token in database with expiration
    expiry = (datetime.now() + timedelta(hours=1)).isoformat()

    with get_db() as conn:
        cur = conn.cursor()
        # Clean up old tokens for this user
        cur.execute('DELETE FROM password_reset_tokens WHERE user_id = ?', (user_id,))

        # Insert new token
        cur.execute('''INSERT INTO password_reset_tokens
                      (user_id, token, expires_at, created_at)
                      VALUES (?, ?, ?, ?)''',
                   (user_id, token, expiry, datetime.now().isoformat()))
        conn.commit()

    return token

def verify_password_reset_token(token):
    """Verify and return user_id for a valid token"""
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''SELECT user_id, expires_at FROM password_reset_tokens
                      WHERE token = ?''', (token,))
        row = cur.fetchone()

        if not row:
            return None

        user_id, expires_at = row

        # Check if token has expired
        if datetime.fromisoformat(expires_at) < datetime.now():
            # Clean up expired token
            cur.execute('DELETE FROM password_reset_tokens WHERE token = ?', (token,))
            conn.commit()
            return None

        return user_id

def cleanup_expired_reset_tokens():
    """Clean up expired password reset tokens"""
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('DELETE FROM password_reset_tokens WHERE expires_at < ?',
                   (datetime.now().isoformat(),))
        deleted = cur.rowcount
        conn.commit()
        if deleted > 0:
            logger.info(f"Cleaned up {deleted} expired password reset tokens")

@app.route('/forgot-password', methods=['GET', 'POST'])
def forgot_password():
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()

        if not email:
            flash('Please enter your email address', 'danger')
            return render_template('forgot_password.html',
                                 panel_name=get_setting('site_name', 'HVM PANEL'))

        # Always show success message for security (don't reveal if email exists)
        success_message = 'If the email address is registered, you will receive a password reset link shortly.'

        # Check if user exists
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT id, username FROM users WHERE email = ?', (email,))
            user = cur.fetchone()

        if user:
            user_id, username = user

            # Generate reset token
            token = generate_password_reset_token(user_id)

            # Create reset URL
            reset_url = url_for('reset_password', token=token, _external=True)

            # Prepare email content
            site_name = get_setting('site_name', 'HVM Panel')
            subject = f"Password Reset - {site_name}"

            # Text version
            text_body = f"""Hello {username},

You have requested a password reset for your {site_name} account.

Click the link below to reset your password:
{reset_url}

This link will expire in 1 hour for security reasons.

If you did not request this password reset, please ignore this email.

Best regards,
{site_name} Team"""

            # HTML version
            html_body = f"""
<!DOCTYPE html>
<html>
<head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Password Reset</title>
    <style>
        body {{ font-family: Arial, sans-serif; line-height: 1.6; color: #333; }}
        .container {{ max-width: 600px; margin: 0 auto; padding: 20px; }}
        .header {{ background: #3b82f6; color: white; padding: 20px; text-align: center; border-radius: 8px 8px 0 0; }}
        .content {{ background: #f8f9fa; padding: 30px; border-radius: 0 0 8px 8px; }}
        .button {{ display: inline-block; background: #3b82f6; color: white; padding: 12px 24px; text-decoration: none; border-radius: 6px; margin: 20px 0; }}
        .footer {{ margin-top: 20px; padding-top: 20px; border-top: 1px solid #ddd; font-size: 14px; color: #666; }}
        .warning {{ background: #fff3cd; border: 1px solid #ffeaa7; padding: 15px; border-radius: 6px; margin: 20px 0; }}
    </style>
</head>
<body>
    <div class="container">
        <div class="header">
            <h1>{site_name}</h1>
            <p>Password Reset Request</p>
        </div>
        <div class="content">
            <h2>Hello {username},</h2>
            <p>You have requested a password reset for your {site_name} account.</p>
            <p>Click the button below to reset your password:</p>
            <p style="text-align: center;">
                <a href="{reset_url}" class="button">Reset Password</a>
            </p>
            <div class="warning">
                <strong>⚠️ Security Notice:</strong>
                <ul>
                    <li>This link will expire in <strong>1 hour</strong></li>
                    <li>If you did not request this reset, please ignore this email</li>
                    <li>Never share this link with anyone</li>
                </ul>
            </div>
            <p>If the button doesn't work, copy and paste this link into your browser:</p>
            <p style="word-break: break-all; background: #e9ecef; padding: 10px; border-radius: 4px; font-family: monospace;">
                {reset_url}
            </p>
        </div>
        <div class="footer">
            <p>Best regards,<br>{site_name} Team</p>
            <p><small>This is an automated message. Please do not reply to this email.</small></p>
        </div>
    </div>
</body>
</html>"""

            # Send email
            success, error_msg = send_email(email, subject, text_body, html_body)

            if success:
                logger.info(f"Password reset email sent to {email} for user {username}")
                log_activity(user_id, 'request_password_reset', 'user', str(user_id),
                           {'email': email})
            else:
                logger.error(f"Failed to send password reset email to {email}: {error_msg}")

        flash(success_message, 'info')
        return redirect(url_for('login'))

    return render_template('forgot_password.html',
                         panel_name=get_setting('site_name', 'HVM PANEL'))

@app.route('/reset-password/<token>', methods=['GET', 'POST'])
def reset_password(token):
    # Verify token
    user_id = verify_password_reset_token(token)

    if not user_id:
        flash('Invalid or expired reset link. Please request a new password reset.', 'danger')
        return redirect(url_for('forgot_password'))

    if request.method == 'POST':
        password = request.form.get('password', '')
        confirm_password = request.form.get('confirm_password', '')

        if not password or len(password) < 8:
            flash('Password must be at least 8 characters long', 'danger')
            return render_template('reset_password.html', token=token,
                                 panel_name=get_setting('site_name', 'HVM PANEL'))

        if password != confirm_password:
            flash('Passwords do not match', 'danger')
            return render_template('reset_password.html', token=token,
                                 panel_name=get_setting('site_name', 'HVM PANEL'))

        # Update password
        password_hash = generate_password_hash(password)

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('UPDATE users SET password_hash = ? WHERE id = ?',
                       (password_hash, user_id))

            # Delete the used token
            cur.execute('DELETE FROM password_reset_tokens WHERE token = ?', (token,))

            # Get user info for logging
            cur.execute('SELECT username, email FROM users WHERE id = ?', (user_id,))
            user_info = cur.fetchone()

            conn.commit()

        if user_info:
            username, email = user_info
            logger.info(f"Password reset completed for user {username} ({email})")
            log_activity(user_id, 'complete_password_reset', 'user', str(user_id))

            # Send confirmation email
            site_name = get_setting('site_name', 'HVM Panel')
            subject = f"Password Changed - {site_name}"

            text_body = f"""Hello {username},

Your password has been successfully changed for your {site_name} account.

If you did not make this change, please contact support immediately.

Best regards,
{site_name} Team"""

            html_body = f"""
<!DOCTYPE html>
<html>
<head>
    <meta charset="utf-8">
    <title>Password Changed</title>
    <style>
        body {{ font-family: Arial, sans-serif; line-height: 1.6; color: #333; }}
        .container {{ max-width: 600px; margin: 0 auto; padding: 20px; }}
        .header {{ background: #10b981; color: white; padding: 20px; text-align: center; border-radius: 8px 8px 0 0; }}
        .content {{ background: #f8f9fa; padding: 30px; border-radius: 0 0 8px 8px; }}
        .success {{ background: #d1fae5; border: 1px solid #10b981; padding: 15px; border-radius: 6px; margin: 20px 0; }}
    </style>
</head>
<body>
    <div class="container">
        <div class="header">
            <h1>{site_name}</h1>
            <p>Password Changed Successfully</p>
        </div>
        <div class="content">
            <h2>Hello {username},</h2>
            <div class="success">
                <strong>✅ Success!</strong> Your password has been successfully changed.
            </div>
            <p>Your {site_name} account password was updated on {datetime.now().strftime('%B %d, %Y at %I:%M %p')}.</p>
            <p>If you did not make this change, please contact our support team immediately.</p>
            <p>Best regards,<br>{site_name} Team</p>
        </div>
    </div>
</body>
</html>"""

            send_email(email, subject, text_body, html_body)

        flash('Password reset successful! You can now log in with your new password.', 'success')
        return redirect(url_for('login'))

    return render_template('reset_password.html', token=token,
                         panel_name=get_setting('site_name', 'HVM PANEL'))


# ============================================================================
# Notifications Routes
# ============================================================================
@app.route('/notifications')
@login_required
def notifications():
    page = int(request.args.get('page', 1))
    per_page = 20
    offset = (page - 1) * per_page

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''SELECT * FROM notifications
                      WHERE user_id = ? AND (expires_at IS NULL OR expires_at > ?)
                      ORDER BY created_at DESC LIMIT ? OFFSET ?''',
                   (current_user.id, datetime.now().isoformat(), per_page, offset))
        notifications = [dict(row) for row in cur.fetchall()]

        for notif in notifications:
            if notif['data']:
                try:
                    notif['data'] = json.loads(notif['data'])
                except:
                    notif['data'] = {}

        cur.execute('''SELECT COUNT(*) FROM notifications
                      WHERE user_id = ? AND (expires_at IS NULL OR expires_at > ?)''',
                   (current_user.id, datetime.now().isoformat()))
        total = cur.fetchone()[0]

    return render_template('notifications.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          notifications=notifications,
                          page=page,
                          total_pages=(total + per_page - 1) // per_page)

@app.route('/notifications/unread')
@login_required
def unread_notifications():
    notifications = get_user_notifications(current_user.id, unread_only=True, limit=10)
    count = get_unread_notifications_count(current_user.id)

    return jsonify({
        'success': True,
        'count': count,
        'notifications': notifications
    })

@app.route('/notifications/mark-read/<int:notification_id>', methods=['POST'])
@login_required
def mark_notification_read_route(notification_id):
    success = mark_notification_read(notification_id, current_user.id)
    return jsonify({'success': success})

@app.route('/notifications/mark-all-read', methods=['POST'])
@login_required
def mark_all_notifications_read_route():
    count = mark_all_notifications_read(current_user.id)
    return jsonify({'success': True, 'count': count})

@app.route('/notifications/clear-all', methods=['POST'])
@login_required
def clear_all_notifications():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('DELETE FROM notifications WHERE user_id = ?', (current_user.id,))
        conn.commit()
    return jsonify({'success': True})

@app.route('/notifications/delete/<int:notification_id>', methods=['POST'])
@login_required
def delete_notification_route(notification_id):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('DELETE FROM notifications WHERE id = ? AND user_id = ?',
                   (notification_id, current_user.id))
        conn.commit()
    return jsonify({'success': True})

# ============================================================================
# OS Icons Routes
# ============================================================================
@app.errorhandler(413)
def _too_large(e):
    return jsonify({'success': False, 'error': 'File too large'}), 413

@app.route('/os-icons')
@login_required
@admin_required
def os_icons():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM os_icons ORDER BY os_name')
        icons = [dict(row) for row in cur.fetchall()]
    missing = [i['os_name'] for i in icons if not static_url_exists(i.get('icon_path'))]
    if missing:
        logger.warning(f"OS icon files missing on disk (re-upload them): {missing}")
    icons = [i for i in icons if i['os_name'] not in missing]

    return render_template('admin/os_icons.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          icons=icons,
                          os_options=OS_OPTIONS)

@app.route('/os-icons/upload', methods=['POST'])
@login_required
@admin_required
def upload_os_icon():
    os_name = (request.form.get('os_custom') or '').strip() or request.form.get('os_name')

    if 'icon' not in request.files:
        return jsonify({'success': False, 'error': 'No file uploaded'}), 400

    file = request.files['icon']
    if file.filename == '':
        return jsonify({'success': False, 'error': 'No file selected'}), 400

    if not os_name:
        return jsonify({'success': False, 'error': 'OS name required'}), 400

    if not allowed_file(file.filename):
        return jsonify({'success': False, 'error': 'Invalid file type'}), 400

    file.seek(0, os.SEEK_END)
    size = file.tell()
    file.seek(0)

    if size > app.config['MAX_IMAGE_SIZE']:
        return jsonify({'success': False, 'error': 'File too large (max 5MB)'}), 400

    try:
        ext = file.filename.rsplit('.', 1)[1].lower()
        safe_os = re.sub(r'[^A-Za-z0-9_-]+', '_', os_name).strip('_') or 'os'
        filename = f"os_{safe_os}_{int(time.time())}.{ext}"
        folder = os.path.join(app.config['UPLOAD_FOLDER'], 'os_icons')
        os.makedirs(folder, exist_ok=True)
        filepath = os.path.join(folder, filename)
        file.save(filepath)
    except Exception as e:
        logger.error(f"OS icon save failed: {e}")
        return jsonify({'success': False, 'error': f'Could not save the file: {e}'}), 500

    # Shrink raster images; never let a failed optimisation damage the saved file
    if PIL_AVAILABLE and Image and ext not in ('svg', 'ico', 'gif'):
        try:
            img = Image.open(filepath)
            img.load()
            img.thumbnail((128, 128), Image.Resampling.LANCZOS)
            tmp = filepath + '.tmp'
            if ext in ('jpg', 'jpeg'):
                img.convert('RGB').save(tmp, format='JPEG', quality=88, optimize=True)
            elif ext == 'webp':
                img.save(tmp, format='WEBP', quality=88)
            else:
                img.save(tmp, format='PNG', optimize=True)
            os.replace(tmp, filepath)
        except Exception as e:
            logger.warning(f"OS icon optimise skipped: {e}")
            try:
                os.remove(filepath + '.tmp')
            except OSError:
                pass

    icon_path = f'/static/uploads/os_icons/{filename}'

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''INSERT OR REPLACE INTO os_icons (os_name, icon_path, uploaded_at, uploaded_by)
                      VALUES (?, ?, ?, ?)''',
                   (os_name, icon_path, datetime.now().isoformat(), current_user.id))
        conn.commit()

    log_activity(current_user.id, 'upload_os_icon', 'os_icon', None, {'os_name': os_name})
    return jsonify({'success': True, 'icon_path': icon_path})

@app.route('/vps/<int:vps_id>/custom-image', methods=['POST'])
@login_required
@admin_required
def upload_vps_image(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404
    if request.form.get('remove') == '1':
        with get_db() as conn:
            conn.execute("UPDATE vps SET metadata = json_remove(COALESCE(metadata,'{}'), '$.custom_image') WHERE id = ?", (vps_id,))
            conn.commit()
        return jsonify({'success': True, 'image': None})
    f = request.files.get('image')
    if not f or not f.filename:
        return jsonify({'success': False, 'error': 'No image selected'}), 400
    if not allowed_file(f.filename):
        return jsonify({'success': False, 'error': 'Invalid file type'}), 400
    ext = f.filename.rsplit('.', 1)[1].lower()
    folder = os.path.join(app.config['UPLOAD_FOLDER'], 'vps_images')
    os.makedirs(folder, exist_ok=True)
    name = f"vps_{vps_id}_{int(time.time())}.{ext}"
    path = os.path.join(folder, name)
    f.save(path)
    if PIL_AVAILABLE and Image and ext not in ('svg', 'ico', 'gif'):
        try:
            img = Image.open(path); img.load(); img.thumbnail((256, 256), Image.Resampling.LANCZOS)
            tmp = path + '.tmp'
            img.convert('RGB').save(tmp, format='JPEG') if ext in ('jpg', 'jpeg') else img.save(tmp, format='PNG')
            os.replace(tmp, path)
        except Exception as e:
            logger.warning(f"VPS image optimise skipped: {e}")
    url = f'/static/uploads/vps_images/{name}'
    with get_db() as conn:
        conn.execute("UPDATE vps SET metadata = json_set(COALESCE(metadata,'{}'), '$.custom_image', ?) WHERE id = ?", (url, vps_id))
        conn.commit()
    return jsonify({'success': True, 'image': url})

@app.route('/os-icons/<path:os_name>/delete', methods=['POST'])
@login_required
@admin_required
def delete_os_icon(os_name):
    """Delete OS icon"""
    try:
        with get_db() as conn:
            cur = conn.cursor()

            # Get icon path before deleting
            cur.execute('SELECT icon_path FROM os_icons WHERE os_name = ?', (os_name,))
            row = cur.fetchone()

            if row:
                icon_path = row[0]

                # Delete from database
                cur.execute('DELETE FROM os_icons WHERE os_name = ?', (os_name,))
                conn.commit()

                # Try to delete the file
                try:
                    if icon_path and icon_path.startswith('/static/uploads/'):
                        file_path = os.path.join(app.static_folder, icon_path[len('/static/'):])
                        if os.path.exists(file_path):
                            os.remove(file_path)
                            logger.info(f"Deleted icon file: {file_path}")
                except Exception as e:
                    logger.warning(f"Failed to delete icon file: {e}")

                log_activity(current_user.id, 'delete_os_icon', 'os_icon', None, {'os_name': os_name})
                return jsonify({'success': True, 'message': 'Icon removed successfully'})
            else:
                return jsonify({'success': False, 'error': 'Icon not found'}), 404

    except Exception as e:
        logger.error(f"Error deleting OS icon: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/os-icons/<os_name>')
def get_os_icon(os_name):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT icon_path FROM os_icons WHERE os_name = ?', (os_name,))
        row = cur.fetchone()
        if row and static_url_exists(row[0]):
            return jsonify({'success': True, 'icon_path': row[0]})

    return jsonify({'success': True, 'icon_path': '/static/img/os/default.svg'})

# ============================================================================
# User Profile Routes
# ============================================================================
@app.route('/profile', methods=['GET', 'POST'])
@login_required
def profile():
    if request.method == 'POST':
        username = request.form.get('username')
        email = request.form.get('email')
        current_password = request.form.get('current_password')
        new_password = request.form.get('new_password')
        confirm_password = request.form.get('confirm_password')
        theme = request.form.get('theme')
        language = request.form.get('language')

        updates = {}

        if any([username != current_user.username, email != current_user.email, new_password]):
            if not current_password or not check_password_hash(current_user.password_hash, current_password):
                flash('Current password is incorrect', 'danger')
                return redirect(url_for('profile'))

        if username and username != current_user.username:
            if User.get_by_username(username):
                flash('Username already taken', 'danger')
            else:
                updates['username'] = username

        if email and email != current_user.email:
            if User.get_by_email(email):
                flash('Email already taken', 'danger')
            else:
                updates['email'] = email

        if new_password:
            if new_password != confirm_password:
                flash('New passwords do not match', 'danger')
            elif len(new_password) < 8:
                flash('Password must be at least 8 characters', 'danger')
            else:
                updates['password_hash'] = generate_password_hash(new_password)

        if theme:
            updates['theme'] = theme
        if language:
            updates['language'] = language

        if updates:
            with get_db() as conn:
                cur = conn.cursor()
                fields = ', '.join(f"{k} = ?" for k in updates)
                values = list(updates.values()) + [current_user.id]
                cur.execute(f'UPDATE users SET {fields} WHERE id = ?', values)
                conn.commit()

            log_activity(current_user.id, 'update_profile', 'user', str(current_user.id),
                        {'fields': list(updates.keys())})
            create_notification(current_user.id, 'success', 'Profile Updated', 'Your profile has been updated successfully.')
            flash('Profile updated successfully', 'success')
        else:
            flash('No changes made', 'info')

        return redirect(url_for('profile'))

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''SELECT * FROM activity_logs WHERE user_id = ?
                       ORDER BY created_at DESC LIMIT 50''', (current_user.id,))
        activities = [dict(row) for row in cur.fetchall()]

    notifications = get_user_notifications(current_user.id, limit=10)

    return render_template('profile.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          activities=activities,
                          notifications=notifications)

@app.route('/profile/picture', methods=['POST'])
@login_required
def upload_profile_picture():
    if 'picture' not in request.files:
        return jsonify({'success': False, 'error': 'No file uploaded'}), 400

    file = request.files['picture']
    if file.filename == '':
        return jsonify({'success': False, 'error': 'No file selected'}), 400

    if not allowed_file(file.filename):
        return jsonify({'success': False, 'error': 'Invalid file type'}), 400

    file.seek(0, os.SEEK_END)
    size = file.tell()
    file.seek(0)

    if size > app.config['MAX_IMAGE_SIZE']:
        return jsonify({'success': False, 'error': 'File too large (max 5MB)'}), 400

    filename = secure_filename(f"user_{current_user.id}_{int(time.time())}.{file.filename.rsplit('.', 1)[1].lower()}")
    filepath = os.path.join(app.config['UPLOAD_FOLDER'], 'profiles', filename)
    os.makedirs(os.path.dirname(filepath), exist_ok=True)
    file.save(filepath)

    if PIL_AVAILABLE and Image:
        try:
            img = Image.open(filepath)
            img.thumbnail((256, 256), Image.Resampling.LANCZOS)
            img.save(filepath, optimize=True, quality=85)
        except Exception as e:
            logger.error(f"Failed to optimize image: {e}")

    if current_user.profile_picture:
        old_path = current_user.profile_picture.lstrip('/')
        if os.path.exists(old_path):
            try:
                os.remove(old_path)
            except:
                pass

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET profile_picture = ? WHERE id = ?',
                   (f'/static/uploads/profiles/{filename}', current_user.id))
        conn.commit()

    return jsonify({'success': True, 'path': f'/static/uploads/profiles/{filename}'})

@app.route('/profile/picture/delete', methods=['POST'])
@login_required
def delete_profile_picture():
    if current_user.profile_picture:
        old_path = current_user.profile_picture.lstrip('/')
        if os.path.exists(old_path):
            try:
                os.remove(old_path)
            except:
                pass

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET profile_picture = NULL WHERE id = ?', (current_user.id,))
        conn.commit()

    return jsonify({'success': True})

@app.route('/profile/api-key/regenerate', methods=['POST'])
@login_required
def regenerate_api_key():
    new_key = generate_api_key()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET api_key = ? WHERE id = ?', (new_key, current_user.id))
        conn.commit()

    log_activity(current_user.id, 'regenerate_api_key', 'user', str(current_user.id))
    create_notification(current_user.id, 'warning', 'API Key Regenerated', 'Your API key has been regenerated.')
    return jsonify({'success': True, 'api_key': new_key})

@app.route('/profile/preferences', methods=['POST'])
@login_required
def update_preferences():
    data = request.get_json()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET preferences = ? WHERE id = ?',
                   (json.dumps(data.get('preferences', {})), current_user.id))
        conn.commit()

    return jsonify({'success': True})

@app.route('/profile_picture')
@login_required
def profile_picture():
    if current_user.profile_picture and os.path.exists(current_user.profile_picture.lstrip('/')):
        return send_from_directory('static', current_user.profile_picture.replace('/static/', ''))
    else:
        return send_from_directory('static/img', 'default_avatar.png')

def allowed_file(filename):
    return '.' in filename and filename.rsplit('.', 1)[1].lower() in app.config['ALLOWED_EXTENSIONS']

# ============================================================================
# Web Routes - Main Dashboard
# ============================================================================
@app.route('/dashboard')
@login_required
def dashboard():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET last_active = ? WHERE id = ?',
                   (datetime.now().isoformat(), current_user.id))
        conn.commit()

    vps_list = get_vps_for_user(current_user.id)

    # Fast loading: Use database status and set default live stats
    for vps in vps_list:
        # Use database status for initial load
        if is_vps_suspended(vps):
            vps['live_status'] = 'suspended'
        else:
            vps['live_status'] = vps.get('status', 'unknown').lower()

        # Set default values for live stats (will be updated via AJAX)
        vps['live_cpu'] = 0
        vps['live_ram'] = {'pct': 0}

    total_cpu = sum(int(vps['cpu']) for vps in vps_list)
    total_ram = sum(int(str(vps['ram']).replace('GB', '').replace('MB', '')) for vps in vps_list)
    total_disk = sum(int(str(vps['storage']).replace('GB', '')) for vps in vps_list)

    running_count = sum(1 for vps in vps_list if vps.get('live_status') == 'running' and not is_vps_suspended(vps))
    suspended_count = sum(1 for vps in vps_list if is_vps_suspended(vps))
    stopped_count = len(vps_list) - running_count - suspended_count

    notifications = get_user_notifications(current_user.id, unread_only=True, limit=5)

    for vps in vps_list:
        if vps.get('live_status') == 'running' and vps.get('live_ram', {}).get('pct', 0) > 90:
            create_notification(
                current_user.id,
                'warning',
                'High RAM Usage',
                f'VPS {vps["container_name"]} is using high RAM ({vps["live_ram"]["pct"]:.1f}%)'
            )

    # Fast load: node health is fetched by the page with AJAX (/admin/nodes/<id>/check)
    node_status = []
    if current_user.is_admin:
        for node in get_nodes()[:3]:
            node_status.append({
                'id': node['id'],
                'name': node['name'],
                'location': node.get('location'),
                'status': 'Checking...',
                'online': None,
                'vps_count': get_current_vps_count(node['id']),
                'total_vps': node['total_vps']
            })

    return render_template('dashboard.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          site_description=get_setting('site_description', ''),
                          header_icon=get_setting('header_icon', '/static/img/logo.png'),
                          vps_list=vps_list,
                          vps_count=len(vps_list),
                          running_count=running_count,
                          suspended_count=suspended_count,
                          stopped_count=stopped_count,
                          total_cpu=total_cpu,
                          total_ram=total_ram,
                          total_disk=total_disk,
                          notifications=notifications,
                          node_status=node_status,
                          socketio_available=SOCKETIO_AVAILABLE)


# ============================================================================
# VPS list / detail / reinstall routes  (restored + AJAX fast-load)
# ============================================================================
def _user_can_access_vps(vps) -> bool:
    if not vps:
        return False
    if current_user.is_admin or vps['user_id'] == current_user.id:
        return True
    shared_with = vps.get('shared_with', []) or []
    return str(current_user.id) in [str(uid) for uid in shared_with]


def _get_vps_forwards(container_name: str) -> List[Dict]:
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM port_forwards WHERE vps_container = ? '
                        'ORDER BY created_at DESC', (container_name,))
            return [dict(r) for r in cur.fetchall()]
    except Exception as e:
        logger.warning(f"Could not load port forwards for {container_name}: {e}")
        return []


_BAD_STAT_STATUSES = ('timeout', 'error', 'unknown', 'server_error',
                      'circuit_open', 'connection_error')


def _placeholder_stats(vps) -> Dict:
    """Instant stats built from DB/cache only, no LXC call (used for fast first paint)."""
    db_status = 'suspended' if is_vps_suspended(vps) else (vps.get('status') or 'stopped').lower()
    stats = {
        'status': db_status,
        'cpu': 0.0,
        'ram': {'used': 0, 'total': 0, 'pct': 0.0},
        'disk': {'use_percent': '0%'},
        'uptime': 'Loading...',
        'processes': 0,
        'network': {},
        'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
        'private_ip': 'Loading...',
    }
    cached = get_cached_vps_stats(vps['container_name'])
    if cached:
        merged = dict(stats)
        merged.update({k: v for k, v in cached.items() if v is not None})
        merged['status'] = db_status  # page layout always follows the DB status
        stats = merged
    return stats


@app.route('/vps')
@login_required
def vps_list():
    vps_items = get_vps_for_user(current_user.id)
    seen = {v['id'] for v in vps_items}
    # VPS shared with this user
    try:
        for v in get_all_vps():
            if v['id'] in seen:
                continue
            shared = v.get('shared_with', []) or []
            if str(current_user.id) in [str(uid) for uid in shared]:
                vps_items.append(v)
    except Exception as e:
        logger.debug(f"shared VPS lookup failed: {e}")

    # Fast load: DB status only, live stats come in via AJAX (/vps/<id>/stats)
    for vps in vps_items:
        vps['live_status'] = 'suspended' if is_vps_suspended(vps) else (vps.get('status') or 'unknown').lower()
        vps['live_cpu'] = 0
        vps['live_ram'] = {'pct': 0}
        vps['live_disk'] = None

    for vps in vps_items:
        meta = vps.get('metadata') or {}
        if isinstance(meta, str):
            try:
                meta = json.loads(meta)
            except Exception:
                meta = {}
        kind = _vps_kind(vps)
        vps['kind_key'] = kind if kind in ('lxc', 'kvm', 'kvm_vm') else 'lxc'
        vps['bios_on'] = bool(meta.get('bios_enabled') or meta.get('hw_profile'))
        vps['gpu_on'] = bool((meta.get('hw_profile') or {}).get('gpu_enabled')) if isinstance(meta.get('hw_profile'), dict) else False

    return render_template('vps_list.html',
                           panel_name=get_setting('site_name', 'HVM PANEL'),
                           vps_list=vps_items)


@app.route('/vps/<int:vps_id>', strict_slashes=False)
@login_required
def vps_detail(vps_id):
    """VPS detail page.

    Renders instantly from the database (no LXC/SSH calls). Live stats,
    private IP, uptime etc. are loaded by the page with AJAX from
    /vps/<id>/stats right after it opens.
    """
    vps = get_vps_by_id(vps_id)
    if not vps:
        flash('VPS not found', 'danger')
        return redirect(url_for('vps_list'))
    if not _user_can_access_vps(vps):
        flash('Access denied', 'danger')
        return redirect(url_for('vps_list'))

    if is_vps_suspended(vps) and not current_user.is_admin:
        return redirect(url_for('vps_suspended_page', vps_id=vps_id))

    status = (vps.get('status') or '').lower()
    if status == 'installing':
        return redirect(url_for('vps_installing', vps_id=vps_id))
    if status == 'reinstalling':
        return redirect(url_for('vps_reinstalling', vps_id=vps_id))
    if status == 'transferring':
        return redirect(url_for('vps_migrating_page', vps_id=vps_id))

    node = get_node(vps['node_id'])
    stats = _placeholder_stats(vps)
    if stats.get('status') == 'running' and not get_cached_vps_stats(vps['container_name']) \
            and not (node and is_proxmox_node(node)):
        try:   # quick first paint with REAL numbers (short timeout so the page never waits)
            _live = run_sync(asyncio.wait_for(get_container_stats(vps['container_name'], vps['node_id']), timeout=2.5))
            if _live:
                stats.update({k: v for k, v in _live.items() if v is not None})
                stats['status'] = 'running'
        except Exception:
            pass
    try:   # RAM total at least from the plan, never "0MB"
        if not (stats.get('ram') or {}).get('total'):
            _m = re.match(r'\s*([\d.]+)\s*(GB|MB)', str(vps.get('ram') or ''), re.I)
            if _m:
                _mb = float(_m.group(1)) * (1024 if _m.group(2).upper() == 'GB' else 1)
                stats['ram'] = dict(stats.get('ram') or {}, total=int(_mb))
    except Exception:
        pass
    private_ip = stats.get('private_ip') or 'Loading...'

    display_ip = vps.get('ip_address') or vps.get('ip_alias') or \
        (get_node_display_ip(vps['node_id']) if node else None) or 'N/A'

    return render_template(
        'vps_detail.html',
        panel_name=get_setting('site_name', 'HVM PANEL'),
        vps=vps,
        node=node,
        stats=stats,
        forwards=_get_vps_forwards(vps['container_name']),
        private_ip=private_ip,
        display_ip=display_ip,
        os_icon=get_os_icon_name(vps.get('os_version')),
        os_icon_url=_os_icon_url_for(vps.get('os_version')),
        os_options=OS_OPTIONS,
    )



# ── Proxmox guests: routed public IPv4 (AWS / Oracle / Azure) ────────────
def _pve_routed_bundle(vps):
    """Host-side script that routes a cloud public IPv4 to a Proxmox guest."""
    meta = vps.get('metadata') or {}
    if isinstance(meta, str):
        try: meta = json.loads(meta or '{}')
        except Exception: meta = {}
    r = (meta or {}).get('routed') or {}
    pub, sec = r.get('public_ip'), r.get('private_ip')
    if r.get('provider') == 'direct' and pub and not sec:
        sec = pub          # directly routed IP: the host itself answers for it
    if not pub or not sec:
        return None
    node = get_node(vps['node_id'])
    guest = pve_guest_ip(node, vps['container_name'])
    if not guest or guest == 'N/A':
        raise RuntimeError('Guest has no private IP yet. Start the VPS and try again.')
    guest = guest.split('/')[0]
    script = _fill(_HOST_SCRIPT, SEC_IP=sec, PUB_IP=pub, LXC_IP=guest, TABLE=AWS_ROUTE_TABLE,
                   BRIDGE=CONTAINER_BRIDGE, BRIDGE_NET=f"{CONTAINER_NAT_RANGE}.0/24")
    unit = "hvm-routed-" + re.sub(r'[^A-Za-z0-9-]', '-', vps['container_name'])
    path = f"/usr/local/sbin/{unit}.sh"
    unit_text = ("[Unit]\nDescription=HVM routed IPv4 for %s\nAfter=network-online.target\n\n"
                 "[Service]\nType=oneshot\nExecStart=/bin/bash %s\nRemainAfterExit=yes\n\n"
                 "[Install]\nWantedBy=multi-user.target\n") % (vps['container_name'], path)
    cmd = (f"echo {_b64(script)} | base64 -d > {path} && chmod 700 {path} && bash {path} && "
           f"echo {_b64(unit_text)} | base64 -d > /etc/systemd/system/{unit}.service && "
           f"systemctl daemon-reload && systemctl enable {unit}.service && echo ROUTED-OK")
    diag = (f"echo '== secondary IP on NIC'; ip -4 addr | grep -F {sec} || echo 'MISSING: add {sec} as secondary private IP on the cloud NIC'; "
            f"echo '== forwarding'; sysctl -n net.ipv4.ip_forward; "
            f"echo '== DNAT rules'; iptables -t nat -S PREROUTING | grep -F {guest} || echo 'MISSING: run the routed command again'; "
            f"echo '== host -> guest ssh'; (timeout 4 bash -c '</dev/tcp/{guest}/22' && echo OK) || echo 'FAIL: sshd not running / blocked inside the guest'; "
            f"echo '== proxmox firewall'; systemctl is-active pve-firewall 2>/dev/null; "
            f"echo '== egress via secondary IP (should print {pub})'; curl -s -m6 --interface {sec} https://ifconfig.me; echo; "
            f"echo 'Also check: cloud Security Group / NSG allows port 22 to {pub}; public IP is attached to {sec}'")
    return {'provider': r.get('provider', 'aws'), 'public_ip': pub, 'private_ip': sec,
            'guest_ip': guest, 'command': cmd, 'diag': diag}


@app.route('/vps/<int:vps_id>/routed-ip', methods=['GET', 'POST'])
@login_required
def vps_pve_routed_ip(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or not _user_can_access_vps(vps):
        return jsonify({'success': False, 'error': 'Not found'}), 404
    node = get_node(vps['node_id'])
    if not node or not is_proxmox_node(node):
        return jsonify({'success': False, 'error': 'Only for Proxmox VPS'}), 400
    if request.method == 'POST':
        if not current_user.is_admin:
            return jsonify({'success': False, 'error': 'Admin only'}), 403
        d = request.get_json(silent=True) or {}
        try:
            pub = str(ipaddress.IPv4Address((d.get('public_ip') or '').strip()))
            sec = str(ipaddress.IPv4Address((d.get('private_ip') or '').strip() or pub)) if d.get('provider') == 'direct' else str(ipaddress.IPv4Address((d.get('private_ip') or '').strip()))
        except Exception:
            return jsonify({'success': False, 'error': 'Invalid public / private IPv4'}), 400
        prov = d.get('provider') if d.get('provider') in ('aws', 'oracle', 'azure', 'direct') else 'aws'
        with get_db() as conn:
            conn.execute("UPDATE vps SET metadata = json_set(COALESCE(metadata,'{}'), '$.routed', json(?)), ip_address=? WHERE id=?",
                         (json.dumps({'public_ip': pub, 'private_ip': sec, 'provider': prov}), pub, vps_id))
            conn.commit()
        vps = get_vps_by_id(vps_id)
    try:
        b = _pve_routed_bundle(vps)
    except Exception as e:
        return jsonify({'success': False, 'error': str(e)}), 400
    return jsonify({'success': True, 'routed': b})


@app.route('/vps/<int:vps_id>/reinstall', methods=['POST'])
@login_required
def vps_reinstall(vps_id):
    vps = get_vps_by_id(vps_id)
    if not _user_can_access_vps(vps):
        return jsonify({'success': False, 'error': 'Access denied'}), 403
    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403
    if (vps.get('status') or '') in BUSY_STATUSES:
        return jsonify({'success': False, 'error': f"VPS is busy ({vps.get('status')})"}), 409

    data = request.get_json(silent=True) or {}
    os_version = (data.get('os_version') or '').strip()
    valid = {o['value'] for o in OS_OPTIONS}
    _alias = {v.lower(): v for v in valid}
    os_version = _alias.get(os_version.lower(), os_version)
    if not os_version or (valid and os_version not in valid):
        return jsonify({'success': False, 'error': 'Invalid OS version'}), 400

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''UPDATE vps SET status = 'reinstalling',
                      metadata = json_remove(
                          json_set(
                              json_set(
                                  json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', 0),
                                  '$.reinstall_message', 'Starting reinstall...'),
                              '$.reinstall_os', ?),
                          '$.reinstall_error')
                      WHERE id = ?''', (os_version, vps_id))
        conn.commit()

    container_name, node_id = vps['container_name'], vps['node_id']

    def run_reinstall():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        try:
            with app.app_context():
                loop.run_until_complete(
                    reinstall_vps_async(vps_id, container_name, node_id, os_version))
        except Exception as e:
            logger.error(f"Reinstall thread crashed: {e}", exc_info=True)
        finally:
            loop.close()

    threading.Thread(target=run_reinstall, daemon=True).start()
    log_activity(current_user.id, 'reinstall_vps', 'vps', str(vps_id), {'os_version': os_version})

    return jsonify({'success': True, 'message': 'Reinstall started',
                    'redirect': url_for('vps_reinstalling', vps_id=vps_id)})


@app.route('/vps/<int:vps_id>/reinstalling')
@login_required
def vps_reinstalling(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        abort(404)
    if not _user_can_access_vps(vps):
        flash('VPS not found or access denied', 'danger')
        return redirect(url_for('vps_list'))
    if (vps.get('status') or '') != 'reinstalling':
        return redirect(url_for('vps_detail', vps_id=vps_id))
    meta = vps.get('metadata') or {}
    return render_template('vps_reinstalling.html',
                           panel_name=get_setting('site_name', 'HVM PANEL'),
                           vps=vps,
                           new_os=meta.get('reinstall_os'))


@app.route('/vps/<int:vps_id>/reinstall-progress')
@login_required
def vps_reinstall_progress(vps_id):
    vps = get_vps_by_id(vps_id)
    if not _user_can_access_vps(vps):
        return jsonify({'success': False, 'error': 'Access denied'}), 403
    meta = vps.get('metadata') or {}
    progress = meta.get('reinstall_progress', 0) or 0
    status = vps.get('status')
    return jsonify({
        'success': True,
        'status': status,
        'progress': progress,
        'message': meta.get('reinstall_message', ''),
        'error': meta.get('reinstall_error'),
        'os_version': meta.get('reinstall_os') or vps.get('os_version'),
        'completed': status == 'running' and progress >= 100,
    })


async def reinstall_vps_async(vps_id, container_name, node_id, os_version):
    import asyncio
    try:
        vps = get_vps_by_id(vps_id)
        ram_gb = int(vps['ram'].replace('GB', ''))
        cpu = int(vps['cpu'])
        storage_gb = int(vps['storage'].replace('GB', ''))
        ram_mb = ram_gb * 1024

        # Same kind of VPS as before: container (lxc), shared-kernel KVM or real VM
        _meta = vps.get('metadata') or {}
        if isinstance(_meta, str):
            try:
                _meta = json.loads(_meta)
            except Exception:
                _meta = {}
        vps_type = vps.get('vps_type') or _meta.get('vps_type') or 'lxc'
        is_vm = (vps_type == 'kvm_vm')

        # Clean up any NAT/iptables state for the OLD container before it's
        # deleted. configure_routed_ip() re-adding rules for the new container
        # further down is idempotent, but tearing this down explicitly first —
        # instead of relying only on the "drop stale rules" grep inside
        # _setup_nat_iptables — avoids a window where the old container's
        # conntrack entries for this IP linger into the new container's first
        # few seconds of traffic. This is the "duplication"/extra packet loss
        # on reinstall the stale-rule cleanup alone didn't fully catch.
        _ip_pre = (vps.get('ip_address') or '').split('(')[0].strip().split('/')[0].strip()
        if _ip_pre:
            try:
                _aws_priv_pre = await _saved_aws_private_ip(_ip_pre)
            except Exception:
                _aws_priv_pre = None
            if _aws_priv_pre:
                try:
                    await remove_routed_ip_aws(container_name, _ip_pre, _aws_priv_pre, node_id)
                except Exception as e:
                    logger.warning(f"[reinstall] pre-cleanup of AWS rules failed for {container_name}: {e}")
            if not _aws_priv_pre and is_behind_nat():
                try:
                    _host_iface_pre = get_host_default_interface()
                    _priv_pre = await _get_container_private_ip(container_name, node_id, _ip_pre)
                    await _teardown_nat_iptables(_ip_pre, _priv_pre, _host_iface_pre)
                except Exception as e:
                    logger.warning(f"[reinstall] pre-teardown NAT cleanup failed for {container_name}: {e}")

        update_vps_reinstall_progress(vps_id, 10, "Stopping container...")
        try:
            await execute_lxc(container_name, f"stop {container_name} --force", node_id=node_id)
        except Exception as e:
            logger.warning(f"Stop failed: {e}")
        await asyncio.sleep(1)

        update_vps_reinstall_progress(vps_id, 25, "Deleting old container...")
        await execute_lxc(container_name, f"delete {container_name} --force", node_id=node_id)
        await asyncio.sleep(1)

        update_vps_reinstall_progress(vps_id, 35, "Creating new virtual machine..." if is_vm else "Creating new container...")
        if is_vm:
            await execute_lxc(container_name,
                f"init {os_version} {container_name} --vm "
                f"-c limits.cpu={cpu} -c limits.memory={ram_mb}MB -c security.secureboot=false "
                f"-s {DEFAULT_STORAGE_POOL}", node_id=node_id, operation_type="create")
        else:
            await execute_lxc(container_name, f"init {os_version} {container_name} -s {DEFAULT_STORAGE_POOL}", node_id=node_id)
        await asyncio.sleep(1)

        update_vps_reinstall_progress(vps_id, 45, "Configuring resources...")
        if not is_vm:
            await execute_lxc(container_name, f"config set {container_name} limits.memory {ram_mb}MB", node_id=node_id)
            await execute_lxc(container_name, f"config set {container_name} limits.cpu {cpu}", node_id=node_id)
        try:
            await execute_lxc(container_name, f"config device override {container_name} root", node_id=node_id)
        except Exception:
            pass
        await execute_lxc(container_name, f"config device set {container_name} root size={storage_gb}GB", node_id=node_id)
        await asyncio.sleep(1)

        update_vps_reinstall_progress(vps_id, 55, "Applying security settings...")
        if not is_vm:
            await apply_lxc_config(container_name, node_id)
        if vps_type == 'kvm':
            for kcmd in (f"config set {container_name} security.privileged true",
                         f"config set {container_name} security.nesting true",
                         f"config device add {container_name} kvm unix-char path=/dev/kvm"):
                try:
                    await execute_lxc(container_name, kcmd, node_id=node_id)
                except Exception as e:
                    logger.warning(f"KVM reinstall config: {e}")
        # public IP NIC goes in while stopped -> boots with eth1, no hot-plug / extra restart
        _ip0 = (vps.get('ip_address') or '').split('(')[0].strip().split('/')[0].strip()
        if _ip0:
            try:
                _ap0 = await _saved_aws_private_ip(_ip0)
            except Exception:
                _ap0 = None
            await preadd_public_nic(container_name, node_id, _ip0, is_vm=is_vm,
                                    aws_private_ip=_ap0 or None)

        update_vps_reinstall_progress(vps_id, 70, "Booting virtual machine..." if is_vm else "Starting container...")
        if is_vm:
            _hw = _meta.get('hw_profile') if isinstance(_meta, dict) else None
            if isinstance(_hw, str):
                try:
                    _hw = json.loads(_hw)
                except Exception:
                    _hw = None
            if not (isinstance(_hw, dict) and _hw.get('enabled')):
                _hw = None
            await start_vm_with_profile(container_name, node_id, _hw)
            await asyncio.sleep(20)
            if _hw:
                await apply_vm_identity(container_name, node_id, _hw)
                await apply_guest_cosmetics(container_name, node_id, _hw, is_vm=True)
        else:
            await execute_lxc(container_name, f"start {container_name}", node_id=node_id)
            try:
                await wait_for_container_ready(container_name, node_id, timeout=60)
            except Exception:
                await asyncio.sleep(8)
            # re-apply the saved hardware profile (CPU name / kernel string / board) on containers
            if isinstance(_hw_c := _meta.get('hw_profile'), str):
                try:
                    _hw_c = json.loads(_hw_c)
                except Exception:
                    _hw_c = None
            if isinstance(_hw_c, dict) and _hw_c.get('enabled'):
                try:
                    await apply_bios_config(container_name, node_id, _hw_c, vps_type)
                except Exception as _be:
                    logger.warning(f"[reinstall] hardware profile failed: {_be}")

        _ip = (vps.get('ip_address') or '').split('(')[0].strip().split('/')[0].strip()
        if _ip:
            update_vps_reinstall_progress(vps_id, 78, f"Adding {_ip} to the main IPv4 (eth1)...")
            _aws_priv = None
            try:
                _aws_priv = await _saved_aws_private_ip(_ip)
            except Exception:
                pass
            await configure_routed_ip(container_name, _ip, node_id, is_vm=is_vm,
                                      aws_private_ip=_aws_priv or None)
            await asyncio.sleep(1)
            # Make sure the public IP is really on a guest interface (it is re-applied on
            # every boot before Wings/Docker start); re-attach now if it is not.
            try:
                if not await _ensure_public_ip_attached(container_name, node_id, _ip):
                    logger.warning(f"[reinstall] {_ip} not visible inside {container_name} after setup")
            except Exception as e:
                logger.warning(f"[reinstall] public IP attach check failed: {e}")

        update_vps_reinstall_progress(vps_id, 85, "Applying permissions...")
        await apply_internal_permissions(container_name, node_id)
        await asyncio.sleep(1)

        # Re-apply the DNS/internet fix one more time before installing SSH.
        # install_vps_async does this as a second, later pass (after its IP
        # config + perf tuning) and that is what makes a fresh install's
        # nameserver reliable; reinstall only relied on the single pass done
        # inside configure_routed_ip() above, right when the network/guest
        # agent may not be fully settled yet after the container was just
        # re-created from scratch. Without this second pass, a resolv.conf
        # that didn't "stick" the first time stays broken for the rest of
        # the reinstall (openssh-server install below needs DNS to fetch
        # packages), and then persists into the running VPS.
        try:
            await _ensure_guest_internet(container_name, node_id)
        except Exception as e:
            logger.warning(f"[reinstall] DNS/internet re-check failed for {container_name}: {e}")

        update_vps_reinstall_progress(vps_id, 92, "Configuring SSH and setting new password...")
        new_password = generate_strong_vps_password()
        await configure_ssh_and_root_password(container_name, node_id, new_password)
        store_vps_password(vps_id, new_password)

        update_vps_reinstall_progress(vps_id, 97, "Recreating port forwards...")
        await recreate_port_forwards(container_name)
        await asyncio.sleep(1)

        update_vps_reinstall_progress(vps_id, 100, "Reinstall complete!")

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET
                          os_version = ?, status = 'running',
                          last_started = ?, updated_at = ?,
                          metadata = json_set(
                              json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', 100),
                              '$.reinstall_message', 'Reinstall complete!'
                          )
                          WHERE id = ?''',
                       (os_version, datetime.now().isoformat(), datetime.now().isoformat(), vps_id))
            conn.commit()

        create_notification(vps['user_id'], 'success', 'VPS Reinstalled',
                          f'VPS {container_name} has been reinstalled with {os_version}. A new root password has been generated.')

        if socketio:
            socketio.emit('vps_reinstalled', {'vps_id': vps_id, 'os_version': os_version, 'status': 'running'},
                          room=f'vps_{vps_id}')

    except Exception as e:
        logger.error(f"Reinstall failed for VPS {vps_id}: {e}", exc_info=True)
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET status = 'failed',
                          metadata = json_set(
                              json_set(
                                  json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', -1),
                                  '$.reinstall_message', ?
                              ),
                              '$.reinstall_error', ?
                          )
                          WHERE id = ?''', (f"Reinstall failed: {str(e)}", str(e), vps_id))
            conn.commit()
        vps = get_vps_by_id(vps_id)
        if vps:
            create_notification(vps['user_id'], 'danger', 'VPS Reinstall Failed',
                              f'Failed to reinstall VPS {container_name}: {str(e)}')


def update_vps_reinstall_progress(vps_id, progress, message):
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET
                          metadata = json_set(
                              json_set(COALESCE(metadata, '{}'), '$.reinstall_progress', ?),
                              '$.reinstall_message', ?
                          )
                          WHERE id = ?''', (progress, message, vps_id))
            conn.commit()
        logger.info(f"VPS {vps_id} reinstall progress: {progress}% - {message}")
    except Exception as e:
        logger.error(f"Failed to update reinstall progress: {e}")

# ============================================================================
# VPS File Manager Routes - SFTP Based
# ============================================================================
class _PveAttr:
    def __init__(self, filename, mode, size, mtime, uid, gid):
        self.filename, self.st_mode, self.st_size = filename, mode, size
        self.st_mtime, self.st_uid, self.st_gid = mtime, uid, gid


class _PveFile:
    def __init__(self, fs, path, mode):
        self.fs, self.path, self.mode, self.buf = fs, path, mode, b''
    def read(self, n=-1):
        return self.fs._read_all(self.path)
    def write(self, data):
        self.buf += data.encode() if isinstance(data, str) else data
    def __enter__(self): return self
    def __exit__(self, *a):
        self.close()
    def close(self):
        if 'w' in self.mode or 'a' in self.mode:
            self.fs._write_all(self.path, self.buf, append=('a' in self.mode))
            self.buf = b''


class _PveStream:
    def __init__(self, text, rc):
        self._b = text.encode() if isinstance(text, str) else text
        class _Ch:
            def recv_exit_status(_s): return rc
        self.channel = _Ch()
    def read(self): return self._b
    def __iter__(self): return iter(self._b.decode(errors='replace').splitlines(True))


class PveHostSFTP:
    """SFTP-like + exec adapter for a Proxmox LXC: everything runs on the Proxmox host through
    `pct exec`, so the panel needs NO network route to the guest."""
    def __init__(self, node, vmid):
        self.node, self.vmid = node, int(vmid)
    # ---- low level ----
    def _x(self, cmd, timeout=60):
        return node_shell(self.node, f"pct exec {self.vmid} -- sh -c {shlex.quote(cmd)}", timeout)
    def _ok(self, cmd, timeout=60):
        out, err, rc = self._x(cmd, timeout)
        if rc != 0:
            raise IOError((err or out or f'command failed ({rc})').strip()[:300])
        return out
    def _read_all(self, path):
        size = self.stat(path).st_size
        chunks, off, step = [], 0, 1048576
        while off < size or off == 0:
            out = self._ok(f"dd if={shlex.quote(path)} bs={step} skip={off // step} count=1 2>/dev/null | base64 -w0", 120)
            chunks.append(base64.b64decode(out or ''))
            off += step
            if off >= size: break
        return b''.join(chunks)
    def _write_all(self, path, data, append=False):
        q = shlex.quote(path)
        if not append:
            self._ok(f": > {q}")
        for i in range(0, len(data), 45000):
            b = base64.b64encode(data[i:i + 45000]).decode()
            self._ok(f"echo {b} | base64 -d >> {q}", 60)
    # ---- sftp api ----
    def stat(self, path):
        out = self._ok(f"stat -c '%f|%s|%Y|%u|%g' -- {shlex.quote(path)}")
        f, sz, mt, u, g = out.strip().split('|')
        return _PveAttr(os.path.basename(path), int(f, 16), int(sz), int(mt), int(u), int(g))
    def listdir_attr(self, path):
        cmd = (f"cd {shlex.quote(path)} || exit 1; for f in .[!.]* ..?* *; do "
               "[ -e \"$f\" ] || [ -L \"$f\" ] || continue; stat -c '%f|%s|%Y|%u|%g|%n' -- \"$f\"; done")
        res = []
        for line in self._ok(cmd, 60).splitlines():
            parts = line.split('|', 5)
            if len(parts) == 6:
                res.append(_PveAttr(parts[5], int(parts[0], 16), int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])))
        return res
    def open(self, path, mode='r'): return _PveFile(self, path, mode)
    def get(self, remote, local):
        with open(local, 'wb') as fh: fh.write(self._read_all(remote))
    def put(self, local, remote):
        with open(local, 'rb') as fh: self._write_all(remote, fh.read())
    def remove(self, p): self._ok(f"rm -f -- {shlex.quote(p)}")
    def rmdir(self, p): self._ok(f"rmdir -- {shlex.quote(p)}")
    def mkdir(self, p, mode=0o755): self._ok(f"mkdir -m {mode:o} -- {shlex.quote(p)}")
    def rename(self, a, b): self._ok(f"mv -- {shlex.quote(a)} {shlex.quote(b)}")
    def chmod(self, p, mode): self._ok(f"chmod {mode:o} -- {shlex.quote(p)}")
    def close(self): pass
    # ---- ssh-like api ----
    def exec_command(self, cmd, timeout=60):
        out, err, rc = self._x(cmd, timeout or 60)
        return None, _PveStream(out, rc), _PveStream(err, rc)


def get_sftp_connection(vps):
    """Create SFTP connection to VPS using stored password"""
    import paramiko

    if not vps:
        raise Exception("VPS data is None")
    if 'node_id' not in vps or vps['node_id'] is None:
        raise Exception("VPS node_id is missing or None")
    if 'container_name' not in vps or not vps['container_name']:
        raise Exception("VPS container_name is missing or empty")

    vps_id = vps.get('id')
    if not vps_id:
        raise Exception("VPS ID is missing")

    container_name = vps['container_name']
    node_id = vps['node_id']

    _pn = get_node(node_id)
    if _pn and is_proxmox_node(_pn):       # Proxmox guest: SFTP straight to its IP
        try:
            _vmid, _kind, _pnode = _pve_vps_ref(container_name, _pn)
        except Exception:
            _kind = None
        if _kind == 'lxc' and (_pn.get('pve_agent_url') or '').strip():   # host agent present: no guest route needed
            _h = PveHostSFTP(_pn, _vmid)
            return _h, _h
        import socket as _sk, concurrent.futures as _cf
        _ex = _cf.ThreadPoolExecutor(max_workers=1)
        try:
            host = _ex.submit(pve_guest_ip, _pn, container_name).result(timeout=10)
        except Exception:
            host = None
        finally:
            _ex.shutdown(wait=False)
        if not host or host == 'N/A':
            raise Exception('Proxmox VPS has no IP yet (is it running? is the guest agent installed?)')
        pw = get_vps_password(vps_id) or ''
        if not pw:
            raise Exception('VPS password not found. Reset the password from the VPS page.')
        _hint = (f'Cannot reach {host}:22 from the panel. If this is a private IP, run on the panel server: '
                 f'ip route add {host.rsplit(".", 1)[0]}.0/24 via <PROXMOX_HOST_IP> '
                 f'(and make sure sshd allows root password login in the VPS)')
        _cands = [host]
        try:   # a routed public IPv4 is reachable from anywhere: use it when the private IP has no route
            _m = vps.get('metadata')
            _m = json.loads(_m) if isinstance(_m, str) else (_m or {})
            _pub = ((_m.get('routed') or {}).get('public_ip') or '').strip()
            if _pub and _pub not in _cands:
                _cands.append(_pub)
        except Exception:
            pass
        sock, _last = None, None
        for _h in _cands:
            try:
                sock = _sk.create_connection((_h, 22), timeout=6)
                host = _h
                break
            except Exception as e:
                _last = e
        if sock is None:
            raise Exception(f'{_hint} [{_last}]')
        ssh = paramiko.SSHClient()
        ssh.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        try:
            ssh.connect(host, 22, 'root', pw, sock=sock, timeout=10, banner_timeout=10, auth_timeout=10,
                        allow_agent=False, look_for_keys=False)
            sftp = ssh.open_sftp()
            sftp.get_channel().settimeout(30)
        except Exception as e:
            try: ssh.close()
            except Exception: pass
            raise Exception(f'SSH login to {host} failed ({e}). Check the root password / sshd PermitRootLogin & PasswordAuthentication')
        return ssh, sftp

    # ── FIX: Always sync password from container before connecting ──
    password = _get_synced_password(vps_id, container_name, node_id)
    logger.info(f"Using password for SFTP to VPS {vps_id} (length: {len(password)} chars)")

    node = get_node(node_id)
    if not node:
        raise Exception(f"Node {node_id} not found")

    node_url = node.get('url')
    node_host = None

    if node_url:
        from urllib.parse import urlparse
        parsed = urlparse(node_url)
        if parsed.hostname:
            node_host = parsed.hostname
        elif '://' in node_url:
            node_host = node_url.split('://')[1].split(':')[0]
        else:
            node_host = node_url.split(':')[0]
        if not node_host:
            raise Exception(f"Could not extract hostname from node URL: {node_url}")
    else:
        node_host = node.get('host') or globals().get('YOUR_SERVER_IP') or '127.0.0.1'
        logger.info(f"Node {node_id} URL missing; using fallback host {node_host}")

    # Try direct private IP connection first
    try:
        private_ip = run_sync(get_container_private_ip(container_name, node_id))
        if private_ip and private_ip != "N/A":
            ssh = paramiko.SSHClient()
            ssh.set_missing_host_key_policy(paramiko.AutoAddPolicy())
            try:
                ssh.connect(
                    hostname=private_ip,
                    port=22,
                    username='root',
                    password=password,
                    timeout=360,
                    banner_timeout=60,
                    auth_timeout=360,
                    channel_timeout=60,
                    allow_agent=False,
                    look_for_keys=False
                )
                sftp = ssh.open_sftp()
                logger.info(f"SFTP connected directly to {private_ip}:22")
                return ssh, sftp
            except paramiko.AuthenticationException:
                ssh.close()
                # ── FIX: Auth failed on direct IP — force resync and retry once ──
                logger.warning(f"Auth failed on direct IP {private_ip}, forcing password resync...")
                password = _get_synced_password(vps_id, container_name, node_id, force_resync=True)
                ssh2 = paramiko.SSHClient()
                ssh2.set_missing_host_key_policy(paramiko.AutoAddPolicy())
                try:
                    ssh2.connect(
                        hostname=private_ip,
                        port=22,
                        username='root',
                        password=password,
                        timeout=360,
                        banner_timeout=60,
                        auth_timeout=360,
                        allow_agent=False,
                        look_for_keys=False
                    )
                    sftp = ssh2.open_sftp()
                    logger.info(f"SFTP connected after resync to {private_ip}:22")
                    return ssh2, sftp
                except Exception as e:
                    ssh2.close()
                    logger.debug(f"Retry after resync also failed: {e}, trying port forward")
            except Exception as e:
                logger.debug(f"Direct IP connection failed: {e}, trying port forward")
                ssh.close()
    except Exception as e:
        logger.debug(f"Could not get private IP: {e}")

    # Fallback: port forward
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''
            SELECT host_port FROM port_forwards
            WHERE vps_container = ? AND vps_port = 22
        ''', (container_name,))
        row = cur.fetchone()

        if row:
            ssh_port = row['host_port']
        else:
            logger.info(f"Auto-creating SSH port forward for {container_name}")
            try:
                host_port = run_sync(create_port_forward(
                    user_id=vps['user_id'],
                    container=container_name,
                    vps_port=22,
                    node_id=node_id,
                    protocol='tcp',
                    description='SSH (auto-created for file manager)'
                ))
                if not host_port:
                    raise Exception("No available ports for SSH forward")
                ssh_port = host_port
                logger.info(f"Created SSH forward: {node_host}:{ssh_port} -> {container_name}:22")
            except Exception as e:
                raise Exception(f"Could not create SSH port forward: {str(e)}")

    ssh = paramiko.SSHClient()
    ssh.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    try:
        ssh.connect(
            hostname=node_host,
            port=ssh_port,
            username='root',
            password=password,
            timeout=360,
            banner_timeout=60,
            auth_timeout=360,
            channel_timeout=60,
            allow_agent=False,
            look_for_keys=False
        )
        sftp = ssh.open_sftp()
        logger.info(f"SFTP connected via port forward {node_host}:{ssh_port}")
        return ssh, sftp
    except paramiko.AuthenticationException:
        ssh.close()
        # ── FIX: Force resync and retry on port forward too ──
        logger.warning(f"Auth failed on port forward, forcing password resync...")
        password = _get_synced_password(vps_id, container_name, node_id, force_resync=True)
        ssh2 = paramiko.SSHClient()
        ssh2.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        try:
            ssh2.connect(
                hostname=node_host,
                port=ssh_port,
                username='root',
                password=password,
                timeout=360,
                banner_timeout=60,
                auth_timeout=360,
                allow_agent=False,
                look_for_keys=False
            )
            sftp = ssh2.open_sftp()
            logger.info(f"SFTP connected after resync via port forward {node_host}:{ssh_port}")
            return ssh2, sftp
        except Exception as e:
            ssh2.close()
            raise Exception(f"SFTP connection failed after resync: {str(e)}")
    except Exception as e:
        ssh.close()
        raise Exception(f"SFTP connection failed: {str(e)}")


def _get_synced_password(vps_id, container_name, node_id, force_resync=False):
    """
    Get password from container if running, fallback to DB.
    If force_resync=True, reset the container password to match DB.
    """
    db_password = get_vps_password(vps_id)

    try:
        status = run_sync(get_container_status(container_name, node_id))

        if status.upper() != 'RUNNING':
            logger.info(f"Container {container_name} not running, using DB password")
            return db_password

        if force_resync:
            # ── Push DB password INTO the container to force them back in sync ──
            logger.info(f"Force resyncing: pushing DB password into container {container_name}")
            escaped = db_password.replace("'", "'\\''")
            cmds = [
                f"exec {container_name} -- bash -c \"echo 'root:{escaped}' | chpasswd\"",
                f"exec {container_name} -- bash -c \"printf '%s' '{escaped}' > /root/.hvm_password && chmod 600 /root/.hvm_password\"",
            ]
            for cmd in cmds:
                try:
                    run_sync(execute_lxc(container_name, cmd, node_id=node_id, timeout=10))
                except Exception as e:
                    logger.warning(f"Resync cmd failed: {e}")
            return db_password

        # Try reading password file from container
        password_files = ['/root/.hvm_password', '/etc/hvm/password', '/root/.ssh/root_password']
        for pwd_file in password_files:
            try:
                result = run_sync(execute_lxc(container_name, f"exec {container_name} -- cat {pwd_file}", node_id=node_id, timeout=5))
                if result and result.strip():
                    container_password = result.strip()
                    if container_password != db_password:
                        # Container has a different password — update DB to match
                        logger.info(f"Password mismatch detected for VPS {vps_id}, syncing DB from container")
                        update_vps(vps_id, root_password=container_password)
                    return container_password
            except Exception as e:
                logger.debug(f"Could not read {pwd_file}: {e}")
                continue

    except Exception as e:
        logger.warning(f"Could not sync password for VPS {vps_id}: {e}")

    return db_password

def normalize_vps_path(path, default='/'):
    import posixpath

    if not path:
        return default

    path = str(path).strip().replace('\\', '/')
    if not path.startswith('/'):
        path = '/' + path

    # Prevent path traversal before normalization
    if any(segment == '..' for segment in path.split('/')):
        raise ValueError('Invalid path')

    normalized = posixpath.normpath(path)
    if normalized == '.':
        normalized = '/'

    return normalized


@app.route('/vps/<int:vps_id>/files')
@login_required
def vps_files(vps_id):
    """VPS File Manager"""
    vps = get_vps_by_id(vps_id)
    if not vps:
        flash('VPS not found', 'danger')
        return redirect(url_for('dashboard'))

    # Check ownership
    if vps['user_id'] != current_user.id and not current_user.is_admin:
        flash('Access denied', 'danger')
        return redirect(url_for('dashboard'))

    # Check if VPS is suspended - redirect all users to suspended page
    if is_vps_suspended(vps):
        return redirect(url_for('vps_suspended_page', vps_id=vps_id))

    # Check if VPS is running
    try:
        status = run_sync(get_container_status(vps['container_name'], vps['node_id']))
    except Exception:
        status = vps.get('status') or 'unknown'

    return render_template('vps_files.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          vps=vps,
                          status=status)

@app.route('/vps/<int:vps_id>/files/browse', methods=['POST'])
@login_required
def vps_files_browse(vps_id):
    """Browse VPS files via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    if not data:
        return jsonify({'success': False, 'error': 'No data provided'}), 400

    try:
        path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # List directory
        files = []
        for item in sftp.listdir_attr(path):
            import stat
            is_dir = stat.S_ISDIR(item.st_mode)
            is_link = stat.S_ISLNK(item.st_mode)

            # Format size
            if is_dir:
                size = '-'
            else:
                size_bytes = item.st_size
                if size_bytes < 1024:
                    size = f"{size_bytes}B"
                elif size_bytes < 1024 * 1024:
                    size = f"{size_bytes / 1024:.1f}K"
                elif size_bytes < 1024 * 1024 * 1024:
                    size = f"{size_bytes / (1024 * 1024):.1f}M"
                else:
                    size = f"{size_bytes / (1024 * 1024 * 1024):.1f}G"

            # Format permissions
            perms = stat.filemode(item.st_mode)

            # Format modified time
            from datetime import datetime
            modified = datetime.fromtimestamp(item.st_mtime).strftime('%Y-%m-%d %H:%M')

            files.append({
                'name': item.filename,
                'size': size,
                'modified': modified,
                'permissions': perms,
                'owner': f"{item.st_uid}:{item.st_gid}",
                'is_dir': is_dir,
                'is_link': is_link
            })

        # Sort: directories first, then by name
        files.sort(key=lambda x: (not x['is_dir'], x['name'].lower()))

        return jsonify({
            'success': True,
            'path': path,
            'files': files
        })

    except Exception as e:
        logger.error(f"Error browsing files: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/upload', methods=['POST'])
@login_required
def vps_files_upload(vps_id):
    """Upload file to VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    if 'file' not in request.files:
        return jsonify({'success': False, 'error': 'No file provided'}), 400

    file = request.files['file']
    try:
        path = normalize_vps_path(request.form.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    if file.filename == '':
        return jsonify({'success': False, 'error': 'No file selected'}), 400

    # Security checks
    if '..' in file.filename:
        return jsonify({'success': False, 'error': 'Invalid file name'}), 400

    ssh = None
    sftp = None
    tmp_path = None
    try:
        # Save file temporarily
        import tempfile
        with tempfile.NamedTemporaryFile(delete=False) as tmp:
            file.save(tmp.name)
            tmp_path = tmp.name

        # Connect via SFTP
        ssh, sftp = get_sftp_connection(vps)

        # Upload file
        target_path = f"{path.rstrip('/')}/{file.filename}"
        sftp.put(tmp_path, target_path)

        log_activity(current_user.id, 'upload_file', 'vps', str(vps_id),
                    {'file': file.filename, 'path': path})

        return jsonify({
            'success': True,
            'message': f'File {file.filename} uploaded successfully'
        })

    except Exception as e:
        logger.error(f"Error uploading file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.unlink(tmp_path)
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/download', methods=['POST'])
@login_required
def vps_files_download(vps_id):
    """Download file from VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        file_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    ssh = None
    sftp = None
    tmp_path = None
    try:
        import tempfile

        # Connect via SFTP
        ssh, sftp = get_sftp_connection(vps)

        # Download to temp file
        tmp = tempfile.NamedTemporaryFile(delete=False)
        tmp.close()
        tmp_path = tmp.name

        sftp.get(file_path, tmp_path)

        filename = os.path.basename(file_path)

        log_activity(current_user.id, 'download_file', 'vps', str(vps_id),
                    {'file': file_path})

        return send_file(tmp_path, as_attachment=True, download_name=filename)

    except Exception as e:
        logger.error(f"Error downloading file: {e}")
        if tmp_path and os.path.exists(tmp_path):
            os.unlink(tmp_path)
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/delete', methods=['POST'])
@login_required
def vps_files_delete(vps_id):
    """Delete file or directory from VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400
    is_dir = data.get('is_dir', False)

    # Prevent deleting critical directories
    critical_paths = ['/', '/bin', '/boot', '/dev', '/etc', '/lib', '/proc', '/root', '/sbin', '/sys', '/usr', '/var']
    if path in critical_paths:
        return jsonify({'success': False, 'error': 'Cannot delete system directory'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        if is_dir:
            # Remove directory recursively
            def rmdir_recursive(sftp, path):
                for item in sftp.listdir_attr(path):
                    item_path = f"{path}/{item.filename}"
                    import stat
                    if stat.S_ISDIR(item.st_mode):
                        rmdir_recursive(sftp, item_path)
                    else:
                        sftp.remove(item_path)
                sftp.rmdir(path)

            rmdir_recursive(sftp, path)
        else:
            sftp.remove(path)

        log_activity(current_user.id, 'delete_file', 'vps', str(vps_id),
                    {'path': path, 'is_dir': is_dir})

        return jsonify({
            'success': True,
            'message': f'{"Directory" if is_dir else "File"} deleted successfully'
        })

    except Exception as e:
        logger.error(f"Error deleting file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/rename', methods=['POST'])
@login_required
def vps_files_rename(vps_id):
    """Rename file or directory in VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        old_path = normalize_vps_path(data.get('old_path'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path or name'}), 400
    new_name = data.get('new_name')

    if not old_path or not new_name or '..' in new_name or '/' in new_name:
        return jsonify({'success': False, 'error': 'Invalid path or name'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # Get directory of old path
        directory = os.path.dirname(old_path)
        new_path = f"{directory}/{new_name}" if directory != '/' else f"/{new_name}"

        sftp.rename(old_path, new_path)

        log_activity(current_user.id, 'rename_file', 'vps', str(vps_id),
                    {'old': old_path, 'new': new_path})

        return jsonify({
            'success': True,
            'message': 'Renamed successfully'
        })

    except Exception as e:
        logger.error(f"Error renaming file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/mkdir', methods=['POST'])
@login_required
def vps_files_mkdir(vps_id):
    """Create new directory in VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        path = normalize_vps_path(data.get('path'), '/root')
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path or name'}), 400
    name = data.get('name')

    if not name or '..' in name or '/' in name:
        return jsonify({'success': False, 'error': 'Invalid path or name'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        new_dir = f"{path.rstrip('/')}/{name}"
        sftp.mkdir(new_dir)

        log_activity(current_user.id, 'create_directory', 'vps', str(vps_id),
                    {'path': new_dir})

        return jsonify({
            'success': True,
            'message': f'Directory {name} created successfully'
        })

    except Exception as e:
        logger.error(f"Error creating directory: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/read', methods=['POST'])
@login_required
def vps_files_read(vps_id):
    """Read file content from VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        file_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # Check file size (limit to 5MB for editing)
        file_stat = sftp.stat(file_path)
        if file_stat.st_size > 5 * 1024 * 1024:
            return jsonify({'success': False, 'error': 'File too large to edit (max 5MB)'}), 400

        # Read file content
        with sftp.open(file_path, 'r') as f:
            content = f.read().decode('utf-8', errors='replace')

        return jsonify({
            'success': True,
            'content': content,
            'size': file_stat.st_size
        })

    except Exception as e:
        logger.error(f"Error reading file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/write', methods=['POST'])
@login_required
def vps_files_write(vps_id):
    """Write file content to VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        file_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400
    content = data.get('content', '')

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # Write file content
        with sftp.open(file_path, 'w') as f:
            f.write(content.encode('utf-8'))

        log_activity(current_user.id, 'edit_file', 'vps', str(vps_id),
                    {'file': file_path})

        return jsonify({
            'success': True,
            'message': 'File saved successfully'
        })

    except Exception as e:
        logger.error(f"Error writing file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/move', methods=['POST'])
@login_required
def vps_files_move(vps_id):
    """Move/copy file or directory in VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        source = normalize_vps_path(data.get('source', '/root'))
        destination = normalize_vps_path(data.get('destination', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400
    copy = data.get('copy', False)

    if not source or not destination:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # Get source name
        source_name = os.path.basename(source)
        target_path = f"{destination.rstrip('/')}/{source_name}"

        if copy:
            # Copy via SSH command (faster than SFTP)
            stdin, stdout, stderr = ssh.exec_command(f"cp -r '{source}' '{target_path}'")
            exit_code = stdout.channel.recv_exit_status()
            if exit_code != 0:
                error = stderr.read().decode()
                raise Exception(f"Copy failed: {error}")
            action = 'copied'
        else:
            # Move/rename
            sftp.rename(source, target_path)
            action = 'moved'

        log_activity(current_user.id, 'move_file' if not copy else 'copy_file', 'vps', str(vps_id),
                    {'source': source, 'destination': target_path})

        return jsonify({
            'success': True,
            'message': f'Successfully {action}'
        })

    except Exception as e:
        logger.error(f"Error moving/copying file: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/chmod', methods=['POST'])
@login_required
def vps_files_chmod(vps_id):
    """Change file permissions in VPS via SFTP"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        file_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path or permissions'}), 400
    permissions = data.get('permissions')

    if not file_path or not permissions:
        return jsonify({'success': False, 'error': 'Invalid path or permissions'}), 400

    ssh = None
    sftp = None
    try:
        ssh, sftp = get_sftp_connection(vps)

        # Convert octal string to integer
        mode = int(permissions, 8)
        sftp.chmod(file_path, mode)

        log_activity(current_user.id, 'chmod_file', 'vps', str(vps_id),
                    {'file': file_path, 'permissions': permissions})

        return jsonify({
            'success': True,
            'message': 'Permissions updated successfully'
        })

    except Exception as e:
        logger.error(f"Error changing permissions: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if sftp:
            sftp.close()
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/compress', methods=['POST'])
@login_required
def vps_files_compress(vps_id):
    """Compress files/directories in VPS"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    paths = data.get('paths', [])
    archive_name = data.get('name', 'archive.tar.gz')
    try:
        current_dir = normalize_vps_path(data.get('current_dir', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid current directory'}), 400

    if not paths or any('..' in p for p in paths):
        return jsonify({'success': False, 'error': 'Invalid paths'}), 400

    ssh = None
    try:
        ssh, _ = get_sftp_connection(vps)

        # Build tar command
        files_str = ' '.join([f"'{os.path.basename(p)}'" for p in paths])
        archive_path = f"{current_dir.rstrip('/')}/{archive_name}"

        # Change to directory and create archive
        cmd = f"cd '{current_dir}' && tar -czf '{archive_name}' {files_str}"
        stdin, stdout, stderr = ssh.exec_command(cmd)
        exit_code = stdout.channel.recv_exit_status()

        if exit_code != 0:
            error = stderr.read().decode()
            raise Exception(f"Compression failed: {error}")

        log_activity(current_user.id, 'compress_files', 'vps', str(vps_id),
                    {'archive': archive_name, 'files': len(paths)})

        return jsonify({
            'success': True,
            'message': f'Archive {archive_name} created successfully'
        })

    except Exception as e:
        logger.error(f"Error compressing files: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/extract', methods=['POST'])
@login_required
def vps_files_extract(vps_id):
    """Extract archive in VPS"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    try:
        archive_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid path'}), 400

    ssh = None
    try:
        ssh, _ = get_sftp_connection(vps)

        # Determine extraction command based on file extension
        if archive_path.endswith('.tar.gz') or archive_path.endswith('.tgz'):
            cmd = f"tar -xzf '{archive_path}' -C '{os.path.dirname(archive_path)}'"
        elif archive_path.endswith('.tar'):
            cmd = f"tar -xf '{archive_path}' -C '{os.path.dirname(archive_path)}'"
        elif archive_path.endswith('.zip'):
            cmd = f"unzip -o '{archive_path}' -d '{os.path.dirname(archive_path)}'"
        else:
            return jsonify({'success': False, 'error': 'Unsupported archive format'}), 400

        stdin, stdout, stderr = ssh.exec_command(cmd)
        exit_code = stdout.channel.recv_exit_status()

        if exit_code != 0:
            error = stderr.read().decode()
            raise Exception(f"Extraction failed: {error}")

        log_activity(current_user.id, 'extract_archive', 'vps', str(vps_id),
                    {'archive': archive_path})

        return jsonify({
            'success': True,
            'message': 'Archive extracted successfully'
        })

    except Exception as e:
        logger.error(f"Error extracting archive: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if ssh:
            ssh.close()

@app.route('/vps/<int:vps_id>/files/search', methods=['POST'])
@login_required
def vps_files_search(vps_id):
    """Search files in VPS"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    query = data.get('query', '').strip()
    try:
        search_path = normalize_vps_path(data.get('path', '/root'))
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid search query'}), 400

    if not query:
        return jsonify({'success': False, 'error': 'Invalid search query'}), 400

    ssh = None
    try:
        ssh, _ = get_sftp_connection(vps)

        # Use find command to search
        cmd = f"find '{search_path}' -iname '*{query}*' -type f -o -iname '*{query}*' -type d | head -100"
        stdin, stdout, stderr = ssh.exec_command(cmd, timeout=10)

        results = []
        for line in stdout:
            path = line.strip()
            if path:
                results.append({
                    'path': path,
                    'name': os.path.basename(path),
                    'directory': os.path.dirname(path)
                })

        return jsonify({
            'success': True,
            'results': results,
            'count': len(results)
        })

    except Exception as e:
        logger.error(f"Error searching files: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500
    finally:
        if ssh:
            ssh.close()


# ============================================================================
# VPS Control Routes
# ============================================================================
@app.route('/vps/<int:vps_id>/control/<action>', methods=['POST'])
@login_required
def vps_control(vps_id, action):
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    actions = ['start', 'stop', 'restart', 'freeze', 'unfreeze']
    if action not in actions:
        return jsonify({'success': False, 'error': 'Invalid action'}), 400

    try:
        if action == 'start':
            run_sync(execute_lxc(vps['container_name'], f"start {vps['container_name']}", node_id=vps['node_id'], operation_type="start"))
            run_sync(apply_internal_permissions(vps['container_name'], vps['node_id']))
            run_sync(recreate_port_forwards(vps['container_name']))

            # Apply bandwidth quota monitoring if configured
            if vps.get('bandwidth_quota_gb', 0) > 0:
                try:
                    run_sync(configure_bandwidth_quota(
                        vps['container_name'],
                        vps.get('bandwidth_quota_gb', 0),
                        vps['node_id']
                    ))
                    logger.info(f"Applied bandwidth quota monitoring to {vps['container_name']} on start")
                except Exception as e:
                    logger.error(f"Failed to apply bandwidth quota to {vps['container_name']} on start: {e}")

            update_vps(vps_id, status='running', last_started=datetime.now().isoformat())
            log_activity(current_user.id, 'start_vps', 'vps', str(vps_id))
            create_notification(current_user.id, 'success', 'VPS Started', f'VPS {vps["container_name"]} has been started.')

            if socketio:
                socketio.emit('vps_status_change', {
                    'vps_id': vps_id,
                    'status': 'running'
                }, room=f'vps_{vps_id}')

        elif action == 'stop':
            run_sync(execute_lxc(vps['container_name'], f"stop {vps['container_name']}", node_id=vps['node_id'], operation_type="general"))
            update_vps(vps_id, status='stopped', last_stopped=datetime.now().isoformat())
            log_activity(current_user.id, 'stop_vps', 'vps', str(vps_id))
            create_notification(current_user.id, 'info', 'VPS Stopped', f'VPS {vps["container_name"]} has been stopped.')

            if socketio:
                socketio.emit('vps_status_change', {
                    'vps_id': vps_id,
                    'status': 'stopped'
                }, room=f'vps_{vps_id}')

        elif action == 'restart':
            run_sync(execute_lxc(vps['container_name'], f"restart {vps['container_name']}", node_id=vps['node_id'], operation_type="start"))
            run_sync(apply_internal_permissions(vps['container_name'], vps['node_id']))
            run_sync(recreate_port_forwards(vps['container_name']))

            # Apply bandwidth quota monitoring if configured
            if vps.get('bandwidth_quota_gb', 0) > 0:
                try:
                    run_sync(configure_bandwidth_quota(
                        vps['container_name'],
                        vps.get('bandwidth_quota_gb', 0),
                        vps['node_id']
                    ))
                    logger.info(f"Applied bandwidth quota monitoring to {vps['container_name']} on restart")
                except Exception as e:
                    logger.error(f"Failed to apply bandwidth quota to {vps['container_name']} on restart: {e}")

            update_vps(vps_id, status='running', last_started=datetime.now().isoformat())
            log_activity(current_user.id, 'restart_vps', 'vps', str(vps_id))
            create_notification(current_user.id, 'success', 'VPS Restarted', f'VPS {vps["container_name"]} has been restarted.')

            if socketio:
                socketio.emit('vps_status_change', {
                    'vps_id': vps_id,
                    'status': 'running'
                }, room=f'vps_{vps_id}')

        elif action == 'freeze':
            run_sync(execute_lxc(vps['container_name'], f"freeze {vps['container_name']}", node_id=vps['node_id']))
            update_vps(vps_id, status='frozen')
            log_activity(current_user.id, 'freeze_vps', 'vps', str(vps_id))
            create_notification(current_user.id, 'warning', 'VPS Frozen', f'VPS {vps["container_name"]} has been frozen.')

            if socketio:
                socketio.emit('vps_status_change', {
                    'vps_id': vps_id,
                    'status': 'frozen'
                }, room=f'vps_{vps_id}')

        elif action == 'unfreeze':
            run_sync(execute_lxc(vps['container_name'], f"unfreeze {vps['container_name']}", node_id=vps['node_id']))
            update_vps(vps_id, status='running')
            log_activity(current_user.id, 'unfreeze_vps', 'vps', str(vps_id))
            create_notification(current_user.id, 'success', 'VPS Unfrozen', f'VPS {vps["container_name"]} has been unfrozen.')

            if socketio:
                socketio.emit('vps_status_change', {
                    'vps_id': vps_id,
                    'status': 'running'
                }, room=f'vps_{vps_id}')

        return jsonify({'success': True})
    except Exception as e:
        logger.error(f"VPS control error: {e}")
        create_notification(current_user.id, 'error', 'Action Failed', f'Failed to {action} VPS: {str(e)}')
        return jsonify({'success': False, 'error': str(e)}), 500

# ============================================================================
# Console Routes - FIXED VERSION
# ============================================================================
@app.route('/vps/<int:vps_id>/console')
@login_required
def vps_console(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        flash('Access denied', 'danger')
        return redirect(url_for('vps_list'))

    if is_vps_suspended(vps):
        return redirect(url_for('vps_suspended_page', vps_id=vps_id))

    vps_ip = vps.get('ip_address', '')
    node = get_node(vps['node_id'])

    return render_template(
        'console.html',
        panel_name=get_setting('site_name', 'HVM PANEL'),
        vps=vps,
        vps_ip=vps_ip,
        node=node,
        ssh_available=SSH_AVAILABLE
    )

@app.route('/vps/<int:vps_id>/console/connect', methods=['POST'])
@login_required
def vps_console_connect(vps_id):
    """Get SSH connection details - local node uses localhost with auto port forward"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    # FIX: admins can still connect to suspended VPS
    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    try:
        from urllib.parse import urlparse

        node = get_node(vps['node_id'])

        if not node or (not node.get('url') and not node.get('is_local')):
            return jsonify({'success': False, 'error': 'Node not configured'}), 404

        node_url = node.get('url') or 'http://127.0.0.1'
        parsed = urlparse(node_url)
        raw_host = parsed.hostname or (
            node_url.split('://')[1].split(':')[0]
            if '://' in node_url
            else node_url.split(':')[0]
        )

        LOCAL_HOSTS = {'localhost', '127.0.0.1', '::1', '0.0.0.0'}
        is_local = raw_host.lower() in LOCAL_HOSTS
        connect_host = '127.0.0.1' if is_local else raw_host

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''
                SELECT pf.host_port, pf.protocol, pf.id
                FROM port_forwards pf
                INNER JOIN vps v ON pf.vps_container = v.container_name
                WHERE pf.vps_container = ?
                  AND pf.vps_port = 22
                  AND v.id = ?
                ORDER BY pf.created_at DESC
                LIMIT 1
            ''', (vps['container_name'], vps_id))
            row = cur.fetchone()

        ssh_port = None
        port_created = False

        if row:
            ssh_port = row['host_port']
            logger.info(f"Using existing SSH port forward: {connect_host}:{ssh_port} -> {vps['container_name']}:22")
        else:
            logger.info(f"No SSH port forward found for {vps['container_name']}, creating...")
            try:
                host_port = run_sync(create_port_forward(
                    user_id=vps['user_id'],
                    container=vps['container_name'],
                    vps_port=22,
                    node_id=vps['node_id'],
                    protocol='tcp,udp',
                    description='SSH (auto-created for console)'
                ))

                if not host_port:
                    return jsonify({'success': False, 'error': 'No available ports for SSH forward'}), 500

                ssh_port = host_port
                port_created = True
                logger.info(f"Created SSH port forward: {connect_host}:{ssh_port} -> {vps['container_name']}:22")

            except Exception as e:
                logger.error(f"Failed to create SSH port forward: {e}")
                return jsonify({'success': False, 'error': f'Port forward failed: {str(e)}'}), 500

        # FIX: try multiple password sources
        password = get_vps_password(vps_id)
        if not password:
            # fallback: check vps record directly
            password = vps.get('password') or vps.get('root_password') or vps.get('pass')
        if not password:
            return jsonify({'success': False, 'error': 'VPS password not found'}), 404

        logger.info(f"Console connect VPS {vps_id}: root@{connect_host}:{ssh_port} (local={is_local}, port_created={port_created})")

        status = 'unknown'
        private_ip = vps.get('ip_address', 'N/A')  # FIX: seed from stored VPS IP first

        try:
            status = run_sync(get_container_status(vps['container_name'], vps['node_id']))
            if status == 'running':
                try:
                    fetched_ip = run_sync(get_container_private_ip(vps['container_name'], vps['node_id'], vps.get('ip_address')))
                    if fetched_ip:  # FIX: only overwrite if we got a real value
                        private_ip = fetched_ip
                except Exception as ip_err:
                    logger.warning(f"Could not fetch live private IP for {vps['container_name']}: {ip_err}")
        except Exception as status_err:
            logger.warning(f"Could not fetch status for {vps['container_name']}: {status_err}")

        # A KVM VM's port forward is an iptables DNAT: it only works for traffic that comes
        # from OUTSIDE, so 127.0.0.1:<port> on the panel host refuses the connection
        # ("Unable to connect to port ... on 127.0.0.1"). Go straight to the VM instead.
        if is_local and ssh_port and not _tcp_open(connect_host, ssh_port):
            _pip = str(private_ip or '').split('(')[0].strip().split('/')[0]
            try:
                ipaddress.IPv4Address(_pip)
            except Exception:
                _pip = ''
            if _pip and _tcp_open(_pip, 22, 2.5):
                logger.info(f"Console connect VPS {vps_id}: forward {connect_host}:{ssh_port} not reachable "
                            f"locally, using {_pip}:22 directly")
                connect_host, ssh_port = _pip, 22

        log_activity(current_user.id, 'console_connect', 'vps', str(vps_id))

        is_default_password = password in ('root', 'toor', '123456', 'password')

        return jsonify({
            'success': True,
            'connection': {
                'host': connect_host,
                'port': ssh_port,
                'username': 'root',
                'password': password,
                'private_ip': private_ip,
                'container_name': vps['container_name'],
                'vps_status': status
            },
            'port_created': port_created,
            'is_local_node': is_local,
            'ssh_command': f"ssh root@{connect_host} -p {ssh_port}",
            'message': 'SSH connection ready' + (' (new port forward created)' if port_created else ''),
            'is_default_password': is_default_password,
            'password_source': 'database'
        })

    except Exception as e:
        logger.error(f"Console connect error for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500


@app.route('/vps/<int:vps_id>/console/password', methods=['GET'])
@login_required
def vps_console_password(vps_id):
    """Get real-time VPS root password from database"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    try:
        password = get_vps_password(vps_id)
        logger.info(f"Console password retrieved for VPS {vps_id} (length: {len(password)} chars)")
        return jsonify({
            'success': True,
            'password': password,
            'username': 'root',
            'is_default': password == "root"
        })
    except Exception as e:
        logger.error(f"Error retrieving password for VPS {vps_id}: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500


# ============================================================================
# Web console (xterm.js + Socket.IO / WebSocket)
#
#  local node  → `lxc exec <vps> -- bash` through a PTY on the panel host.
#                No SSH server, password, port-forward or firewall rule needed.
#                (falls back to SSH to the VPS's private IP)
#  remote node → SSH to the node's public address on the VPS's SSH port forward.
#
# The target is ALWAYS decided on the server from the VPS id. The browser never
# chooses the host/port, so a user can't use the console to reach other machines.
# ============================================================================
try:
    import pty as _pty, fcntl as _fcntl, termios as _termios, select as _select, struct as _struct
    PTY_AVAILABLE = True
except Exception:          # Windows panel host → SSH only
    PTY_AVAILABLE = False


class PtyChannel:
    """paramiko-Channel-like wrapper around a local process running on a PTY."""

    def __init__(self, argv, cols=80, rows=24):
        self.master, slave = _pty.openpty()
        self._closed = False
        self.resize_pty(cols, rows)

        def _controlling_tty():
            try:
                _fcntl.ioctl(0, _termios.TIOCSCTTY, 0)
            except Exception:
                pass

        env = dict(os.environ, TERM='xterm-256color')
        self.proc = subprocess.Popen(
            argv, stdin=slave, stdout=slave, stderr=slave, env=env,
            close_fds=True, start_new_session=True, preexec_fn=_controlling_tty)
        os.close(slave)

    def recv_ready(self):
        try:
            r, _, _ = _select.select([self.master], [], [], 0)
            return bool(r)
        except Exception:
            return False

    def recv(self, n=4096):
        try:
            return os.read(self.master, n)
        except OSError:
            self._closed = True
            return b''

    def send(self, data):
        if isinstance(data, str):
            data = data.encode('utf-8')
        os.write(self.master, data)

    def resize_pty(self, width=80, height=24):
        try:
            _fcntl.ioctl(self.master, _termios.TIOCSWINSZ,
                         _struct.pack('HHHH', int(height), int(width), 0, 0))
        except Exception:
            pass

    @property
    def closed(self):
        if self._closed:
            return True
        return self.proc.poll() is not None and not self.recv_ready()

    def close(self):
        self._closed = True
        try:
            if self.proc.poll() is None:
                os.killpg(os.getpgid(self.proc.pid), 15)
        except Exception:
            try:
                self.proc.kill()
            except Exception:
                pass
        try:
            os.close(self.master)
        except Exception:
            pass


def _tcp_open(host: str, port, timeout: float = 1.5) -> bool:
    """Can the panel itself open a TCP connection to host:port right now?"""
    try:
        with socket.create_connection((host, int(port)), timeout=timeout):
            return True
    except Exception:
        return False


def _console_open_exec(container_name, cols, rows):
    """Interactive shell inside the container/VM through `lxc exec`."""
    if not PTY_AVAILABLE:
        raise RuntimeError('PTY not available on this panel host')
    shell = "command -v bash >/dev/null 2>&1 && exec bash -l || exec sh -l"
    ch = PtyChannel(['lxc', 'exec', container_name, '--env', 'TERM=xterm-256color',
                     '--env', 'HOME=/root', '--', 'sh', '-c', shell], cols, rows)
    # An immediate exit means lxc refused (stopped VPS, no VM agent, ...)
    deadline = time.time() + 2.0
    out = b''
    while time.time() < deadline:
        if ch.recv_ready():
            out += ch.recv(4096)
            if out.strip():
                time.sleep(0.25)          # give a failing `lxc exec` time to exit
                if ch.proc.poll() is None:
                    break                 # alive and talking → it is the real shell
        if ch.proc.poll() is not None:
            while ch.recv_ready():
                chunk = ch.recv(4096)
                if not chunk:
                    break
                out += chunk
            rc = ch.proc.returncode
            ch.close()
            msg = out.decode('utf-8', 'replace').strip().splitlines()
            raise RuntimeError(msg[-1].strip() if msg else f'lxc exec exited ({rc})')
        time.sleep(0.05)
    ch._first_output = out
    return ch


def _console_open_ssh(vps, node, cols, rows):
    """SSH console (password from the panel DB). Returns (client, channel, label)."""
    if not SSH_AVAILABLE:
        raise RuntimeError('SSH support is not installed on the panel (pip install paramiko)')
    password = get_vps_password(vps['id'])
    if not password:
        raise RuntimeError('VPS password not found. Reset the password from the VPS page.')

    if is_proxmox_node(node):
        host = pve_guest_ip(node, vps['container_name'])
        if not host or host == 'N/A':
            raise RuntimeError('Proxmox VPS has no IP yet (is it running?)')
        port = 22
        try:
            socket.create_connection((host, 22), timeout=6).close()
        except Exception:
            raise RuntimeError(f'Panel cannot reach {host}:22. On the panel server run: '
                               f'ip route add {host.rsplit(".",1)[0]}.0/24 via <PROXMOX_HOST_IP>')
    elif node.get('is_local'):
        host = run_sync(get_container_private_ip(vps['container_name'], vps['node_id'], vps.get('ip_address')))
        if not host:
            raise RuntimeError('VPS has no IP address yet (is it running?)')
        port = 22
    else:
        from urllib.parse import urlparse
        host = urlparse(node['url']).hostname
        if not host:
            raise RuntimeError('Node address is not configured')
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute("""SELECT host_port FROM port_forwards
                           WHERE vps_container = ? AND vps_port = 22
                           ORDER BY created_at DESC LIMIT 1""", (vps['container_name'],))
            row = cur.fetchone()
        if row:
            port = row['host_port']
        else:
            port = run_sync(create_port_forward(
                user_id=vps['user_id'], container=vps['container_name'], vps_port=22,
                node_id=vps['node_id'], protocol='tcp,udp',
                description='SSH (auto-created for console)'))
            if not port:
                raise RuntimeError('No free port for the SSH forward')

    client = paramiko.SSHClient()
    client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    client.connect(hostname=host, port=int(port), username='root', password=password,
                   timeout=10, banner_timeout=10, auth_timeout=10,
                   allow_agent=False, look_for_keys=False)
    channel = client.invoke_shell(term='xterm-256color', width=cols, height=rows)
    channel.settimeout(0.1)
    return client, channel, f'SSH root@{host}:{port}'


def _console_open_manual(vps, node, data, cols, rows):
    """SSH with the host/port/user/password from the form. The host may only be an
    address that belongs to THIS VPS or its node, so the console can't be used to
    reach other machines."""
    if not SSH_AVAILABLE:
        raise RuntimeError('SSH support is not installed on the panel (pip install paramiko)')
    from urllib.parse import urlparse
    host = str(data.get('host') or '').strip()
    if not host:
        raise RuntimeError('Host is required')
    allowed = {'127.0.0.1', 'localhost'} if node.get('is_local') else set()
    for v in (vps.get('ip_address'), vps.get('ip_alias'), urlparse(node.get('url') or '').hostname):
        if v:
            allowed.add(str(v).strip())
    try:
        priv = run_sync(get_container_private_ip(vps['container_name'], vps['node_id'], vps.get('ip_address')))
        if priv:
            allowed.add(priv)
    except Exception:
        pass
    for v in list(node.get('ip_addresses') or []) + list(node.get('ip_aliases') or []):
        allowed.add(str(v).strip())
    if host not in allowed:
        raise RuntimeError('This address does not belong to the VPS or its node')
    try:
        port = int(data.get('port') or 22)
        if not 1 <= port <= 65535:
            raise ValueError
    except Exception:
        raise RuntimeError('Invalid port')
    # local node + a forward that cannot be reached from the panel itself (KVM VM DNAT):
    # connect to the VM's own address instead
    if node.get('is_local') and host in ('127.0.0.1', 'localhost') and not _tcp_open(host, port):
        try:
            priv = run_sync(get_container_private_ip(vps['container_name'], vps['node_id'], vps.get('ip_address')))
        except Exception:
            priv = None
        if priv and _tcp_open(priv, 22, 2.5):
            host, port = priv, 22
    username = str(data.get('username') or 'root')[:32]
    password = data.get('password') or get_vps_password(vps['id'])
    if not password:
        raise RuntimeError('Password is required')
    client = paramiko.SSHClient()
    client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    try:
        client.connect(hostname=host, port=port, username=username, password=password,
                       timeout=10, banner_timeout=10, auth_timeout=10,
                       allow_agent=False, look_for_keys=False)
    except paramiko.AuthenticationException:
        raise RuntimeError('Authentication failed. Check the password.')
    except socket.timeout:
        raise RuntimeError('Connection timeout. Check that SSH is running on the VPS.')
    channel = client.invoke_shell(term='xterm-256color', width=cols, height=rows)
    channel.settimeout(0.1)
    return client, channel, f'SSH {username}@{host}:{port}'


def _console_close(info):
    if not info:
        return
    for key in ('channel', 'ssh_client'):
        try:
            obj = info.get(key)
            if obj:
                obj.close()
        except Exception:
            pass


if socketio:
    @socketio.on('ssh_connect')
    def handle_ssh_connect(data):
        data = data or {}
        sid = request.sid
        try:
            vps_id = int(data.get('vps_id'))
        except Exception:
            emit('ssh_error', {'error': 'Invalid VPS'}, room=sid)
            return
        cols = max(20, min(int(data.get('cols') or 80), 500))
        rows = max(5, min(int(data.get('rows') or 24), 200))

        if not current_user.is_authenticated:
            emit('ssh_error', {'error': 'Please log in again'}, room=sid)
            return
        vps = get_vps_by_id(vps_id)
        if not vps:
            emit('ssh_error', {'error': 'VPS not found'}, room=sid)
            return
        if vps['user_id'] != current_user.id and not current_user.is_admin:
            emit('ssh_error', {'error': 'Access denied'}, room=sid)
            return
        if is_vps_suspended(vps) and not current_user.is_admin:
            emit('ssh_error', {'error': 'VPS is suspended'}, room=sid)
            return
        node = get_node(vps['node_id'])
        if not node:
            emit('ssh_error', {'error': 'Node not found'}, room=sid)
            return
        manual = (data.get('mode') != 'node')

        with active_consoles_lock:
            _console_close(active_consoles.pop(vps_id, None))

        channel = ssh_client = None
        label = ''
        errors = []
        user_id = current_user.id

        if manual:
            # classic SSH form: IPv4 / port / user / password typed (or pre-filled) by the user
            try:
                ssh_client, channel, label = _console_open_manual(vps, node, data, cols, rows)
            except Exception as e:
                errors.append(str(e))
                logger.warning(f"Manual SSH failed for VPS {vps_id}: {e}")
        else:
            if node.get('is_local'):
                try:
                    channel = _console_open_exec(vps['container_name'], cols, rows)
                    label = 'node console (direct)'
                except Exception as e:
                    errors.append(str(e))
                    logger.info(f"Console exec failed for {vps['container_name']}: {e}")
            if channel is None:
                try:
                    ssh_client, channel, label = _console_open_ssh(vps, node, cols, rows)
                except Exception as e:
                    errors.append(str(e))
                    logger.warning(f"Console SSH failed for VPS {vps_id}: {e}")

        if channel is None:
            status = ''
            try:
                status = run_sync(get_container_status(vps['container_name'], vps['node_id']))
            except Exception:
                pass
            if status and status != 'running':
                msg = f'VPS is {status}. Start it first, then open the console.'
            else:
                msg = errors[-1] if errors else 'Could not open a console'
                if len(errors) > 1:
                    msg = f'{errors[0]} | {msg}'
            emit('ssh_error', {'error': msg}, room=sid)
            return

        with active_consoles_lock:
            active_consoles[vps_id] = {'ssh_client': ssh_client, 'channel': channel,
                                       'sid': sid, 'label': label, 'user_id': user_id}

        def reader():
            try:
                first = getattr(channel, '_first_output', b'')
                if first:
                    socketio.emit('ssh_output', first.decode('utf-8', errors='replace'), room=sid)
                while not channel.closed:
                    try:
                        if channel.recv_ready():
                            output = channel.recv(8192)
                            if not output:
                                break
                            socketio.emit('ssh_output', output.decode('utf-8', errors='replace'), room=sid)
                        else:
                            time.sleep(0.01)
                    except socket.timeout:
                        continue
                    except Exception as e:
                        logger.debug(f"Console read ended for VPS {vps_id}: {e}")
                        break
            finally:
                with active_consoles_lock:
                    cur = active_consoles.get(vps_id)
                    if cur and cur.get('channel') is channel:
                        active_consoles.pop(vps_id, None)
                _console_close({'channel': channel, 'ssh_client': ssh_client})
                socketio.emit('ssh_disconnected', {}, room=sid)

        # tell the browser first, so the first prompt is never wiped by its term.clear()
        emit('ssh_connected', {'status': 'connected', 'host': label, 'port': '', 'username': 'root'}, room=sid)
        threading.Thread(target=reader, daemon=True).start()
        try:
            log_activity(user_id, 'console_connect', 'vps', str(vps_id))
        except Exception:
            pass

    @socketio.on('ssh_input')
    def handle_ssh_input(data):
        vps_id = (data or {}).get('vps_id')
        input_data = (data or {}).get('input', '')
        with active_consoles_lock:
            info = active_consoles.get(vps_id)
        if not info or info.get('sid') != request.sid:
            emit('ssh_error', {'error': 'Console not connected'}, room=request.sid)
            return
        try:
            channel = info.get('channel')
            if channel and not channel.closed:
                if isinstance(input_data, str):
                    input_data = input_data.encode('utf-8')
                channel.send(input_data)
        except Exception as e:
            logger.debug(f"Console input error for VPS {vps_id}: {e}")
            emit('ssh_error', {'error': str(e)}, room=request.sid)

    @socketio.on('ssh_resize')
    def handle_ssh_resize(data):
        vps_id = (data or {}).get('vps_id')
        cols = int((data or {}).get('cols') or 80)
        rows = int((data or {}).get('rows') or 24)
        with active_consoles_lock:
            info = active_consoles.get(vps_id)
        if info and info.get('sid') == request.sid:
            try:
                info['channel'].resize_pty(width=cols, height=rows)
            except Exception as e:
                logger.debug(f"Console resize error for VPS {vps_id}: {e}")

    @socketio.on('ssh_disconnect')
    def handle_ssh_disconnect(data):
        vps_id = (data or {}).get('vps_id')
        with active_consoles_lock:
            info = active_consoles.get(vps_id)
            if info and info.get('sid') == request.sid:
                active_consoles.pop(vps_id, None)
            else:
                info = None
        _console_close(info)

# ── Node host console (root shell of the node itself) ─────────────────────────
node_shells = {}
node_shells_lock = threading.Lock()


class RemoteLineShell:
    """Shell for REMOTE nodes: the node agent only runs one-shot commands
    (/api/host_exec), so each typed line is executed there and the working
    directory is carried over. Full-screen programs (vim, top) are not possible."""

    def __init__(self, node):
        import queue
        self.node = node
        self.cwd = '~'
        self.buf = ''
        self.out = queue.Queue()
        self.busy = False
        self._closed = False
        self._esc = False
        self._name = (node.get('name') or 'node')
        self.proc = None
        self._prompt()

    def _prompt(self):
        self.out.put(f"\x1b[1;32mroot@{self._name}\x1b[0m:\x1b[1;34m{self.cwd}\x1b[0m# ".encode())

    def _run(self, line):
        marker = '__HVMCWD__'
        script = (f"cd {shlex.quote(self.cwd) if self.cwd != '~' else '~'} 2>/dev/null\n"
                  f"{line}\n__rc=$?\nprintf '\\n{marker}%s\\n' \"$(pwd)\"\nexit $__rc")
        try:
            out, err, rc = node_shell(self.node, script, 120, False)
        except Exception as e:
            out, err, rc = '', str(e), 1
        text = out or ''
        if marker in text:
            text, _, tail = text.rpartition(marker)
            new_cwd = tail.strip().splitlines()[0] if tail.strip() else ''
            if new_cwd:
                self.cwd = new_cwd
            text = text.rstrip('\n') + ('\n' if text.strip() else '')
        if err:
            text += err.rstrip('\n') + '\n'
        if text:
            self.out.put(text.replace('\r\n', '\n').replace('\n', '\r\n').encode('utf-8', 'replace'))
        self.busy = False
        self._prompt()

    def _submit(self):
        line, self.buf = self.buf, ''
        self.out.put(b'\r\n')
        if not line.strip():
            self._prompt()
            return
        if line.strip() in ('exit', 'logout'):
            self._closed = True
            return
        if line.strip() == 'clear':
            self.out.put(b'\x1b[2J\x1b[H')
            self._prompt()
            return
        self.busy = True
        threading.Thread(target=self._run, args=(line,), daemon=True).start()

    def send(self, data):
        if isinstance(data, bytes):
            data = data.decode('utf-8', 'replace')
        for ch in data:
            if self._esc:                      # swallow arrow keys / escape sequences
                if ch.isalpha() or ch == '~':
                    self._esc = False
                continue
            if ch == '\x1b':
                self._esc = True
            elif self.busy:
                continue
            elif ch in '\r\n':
                self._submit()
            elif ch in '\x7f\x08':
                if self.buf:
                    self.buf = self.buf[:-1]
                    self.out.put(b'\b \b')
            elif ch == '\x03':
                self.buf = ''
                self.out.put(b'^C\r\n')
                self._prompt()
            elif ch == '\x15':
                self.out.put(b'\b \b' * len(self.buf))
                self.buf = ''
            elif ch >= ' ':
                self.buf += ch
                self.out.put(ch.encode('utf-8'))

    def recv_ready(self):
        return not self.out.empty()

    def recv(self, n=4096):
        data = b''
        while not self.out.empty() and len(data) < n:
            data += self.out.get_nowait()
        return data

    def resize_pty(self, width=80, height=24):
        pass

    @property
    def closed(self):
        return self._closed and self.out.empty()

    def close(self):
        self._closed = True


def _node_banner(node, backend, shell):
    G, Y, R = '\x1b[1;32m', '\x1b[33m', '\x1b[0m'
    title = '  CONNECTED - ROOT SHELL ON NODE HOST  '
    line = '=' * (len(title) + 2)
    return (f"{G}+{line}+\r\n|{title.center(len(line))}|\r\n+{line}+{R}\r\n\r\n"
            f"{Y}Node    :{R} {node.get('name')}\r\n"
            f"{Y}Backend :{R} {backend}\r\n"
            f"{Y}Shell   :{R} {shell}\r\n\r\n").encode()


if socketio:
    @socketio.on('nshell_connect')
    def handle_nshell_connect(data):
        data = data or {}
        sid = request.sid
        if not current_user.is_authenticated or not current_user.is_admin:
            emit('nshell_error', {'error': 'Admin access required'}, room=sid)
            return
        try:
            node = get_node(int(data.get('node_id')))
        except Exception:
            node = None
        if not node:
            emit('nshell_error', {'error': 'Node not found'}, room=sid)
            return
        if is_proxmox_node(node):
            emit('nshell_error', {'error': 'This is a Proxmox node: use the Proxmox console.'}, room=sid)
            return
        cols = max(20, min(int(data.get('cols') or 80), 500))
        rows = max(5, min(int(data.get('rows') or 24), 200))
        with node_shells_lock:
            old = node_shells.pop(sid, None)
        if old:
            try: old.close()
            except Exception: pass

        try:
            if node.get('is_local'):
                if not PTY_AVAILABLE:
                    raise RuntimeError('PTY is not available on this panel host')
                shell = '/bin/bash' if os.path.exists('/bin/bash') else '/bin/sh'
                channel = PtyChannel([shell, '-l'], cols, rows)
                banner = _node_banner(node, 'Local Node (POSIX PTY)', shell)
                label = f"{node.get('name')} · root @ PTY"
            else:
                channel = RemoteLineShell(node)
                banner = _node_banner(node, 'Remote node agent (line mode)', '/bin/sh via /api/host_exec')
                label = f"{node.get('name')} · root @ agent"
        except Exception as e:
            logger.warning(f"Node shell failed for node {node.get('id')}: {e}")
            emit('nshell_error', {'error': str(e)}, room=sid)
            return

        with node_shells_lock:
            node_shells[sid] = channel
        user_id = current_user.id

        def reader():
            try:
                socketio.emit('nshell_output', banner.decode('utf-8', 'replace'), room=sid)
                while not channel.closed:
                    try:
                        if channel.recv_ready():
                            out = channel.recv(8192)
                            if not out:
                                break
                            socketio.emit('nshell_output', out.decode('utf-8', 'replace'), room=sid)
                        else:
                            time.sleep(0.01)
                    except Exception:
                        break
            finally:
                with node_shells_lock:
                    if node_shells.get(sid) is channel:
                        node_shells.pop(sid, None)
                try: channel.close()
                except Exception: pass
                socketio.emit('nshell_closed', {}, room=sid)

        emit('nshell_connected', {'label': label, 'remote': not node.get('is_local')}, room=sid)
        threading.Thread(target=reader, daemon=True).start()
        try:
            log_activity(user_id, 'node_console_connect', 'node', str(node.get('id')))
        except Exception:
            pass

    @socketio.on('nshell_input')
    def handle_nshell_input(data):
        with node_shells_lock:
            ch = node_shells.get(request.sid)
        if not ch or not current_user.is_authenticated or not current_user.is_admin:
            return
        try:
            if not ch.closed:
                ch.send((data or {}).get('input', ''))
        except Exception as e:
            logger.debug(f"nshell input error: {e}")

    @socketio.on('nshell_resize')
    def handle_nshell_resize(data):
        with node_shells_lock:
            ch = node_shells.get(request.sid)
        if ch:
            try:
                ch.resize_pty(width=int((data or {}).get('cols') or 80), height=int((data or {}).get('rows') or 24))
            except Exception:
                pass

    @socketio.on('nshell_disconnect')
    def handle_nshell_disconnect(data=None):
        with node_shells_lock:
            ch = node_shells.pop(request.sid, None)
        if ch:
            try: ch.close()
            except Exception: pass


@app.route('/docs')
@login_required
def docs_page():
    """Documentation of everything the panel can (and cannot) do."""
    return render_template('docs.html', panel_name=get_setting('site_name', 'HVM PANEL'))



# ── Node speed tuning (LXC / KVM / LXD VM) ───────────────────────────────────
_HOST_SPEED_SH = r"""#!/bin/bash
# HVM host speed tuning - safe to run many times
cat > /usr/local/sbin/hvm-speed.sh <<'EOS'
#!/bin/bash
# CPU governor -> performance (big win on AMD Threadripper / EPYC / Ryzen bare metal)
for g in /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor; do [ -w "$g" ] && echo performance > "$g" 2>/dev/null; done
for p in /sys/devices/system/cpu/cpu*/cpufreq/energy_performance_preference; do [ -w "$p" ] && echo performance > "$p" 2>/dev/null; done
[ -w /sys/devices/system/cpu/amd_pstate/status ] && echo active > /sys/devices/system/cpu/amd_pstate/status 2>/dev/null
command -v cpupower >/dev/null 2>&1 && cpupower frequency-set -g performance >/dev/null 2>&1
# memory: transparent hugepages for VM RAM, no KSM scanning, no NUMA auto-balancing
[ -w /sys/kernel/mm/transparent_hugepage/enabled ] && echo always > /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null
[ -w /sys/kernel/mm/transparent_hugepage/defrag ] && echo defer+madvise > /sys/kernel/mm/transparent_hugepage/defrag 2>/dev/null
[ -w /sys/kernel/mm/ksm/run ] && echo 0 > /sys/kernel/mm/ksm/run 2>/dev/null
sysctl -qw kernel.numa_balancing=0 vm.swappiness=10 vm.dirty_ratio=20 vm.dirty_background_ratio=5 \
  kernel.nmi_watchdog=0 net.core.somaxconn=4096 net.ipv4.ip_forward=1 >/dev/null 2>&1
# disk: no read-ahead waste, fast scheduler for NVMe/SSD
for q in /sys/block/*/queue; do
  d=$(basename $(dirname $q)); case "$d" in loop*|ram*) continue;; esac
  [ "$(cat $q/rotational 2>/dev/null)" = "0" ] && [ -w $q/scheduler ] && echo none > $q/scheduler 2>/dev/null
done
exit 0
EOS
chmod +x /usr/local/sbin/hvm-speed.sh
cat > /etc/systemd/system/hvm-speed.service <<'EOS'
[Unit]
Description=HVM host speed tuning
After=multi-user.target

[Service]
Type=oneshot
ExecStart=/usr/local/sbin/hvm-speed.sh
RemainAfterExit=yes

[Install]
WantedBy=multi-user.target
EOS
systemctl daemon-reload; systemctl enable hvm-speed.service >/dev/null 2>&1
/usr/local/sbin/hvm-speed.sh
echo "governor=$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo n/a) thp=$(cat /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null | grep -o '\[.*\]')"
"""


def tune_node_for_speed(node_id) -> str:
    """Make every LXC / KVM / LXD VM on this node faster. Returns a one-line report."""
    node = get_node(node_id) if node_id else None
    if node and is_proxmox_node(node):
        return 'Proxmox node - skipped'
    out, err, rc = node_shell(node, _HOST_SPEED_SH, 60, False)
    logger.info(f"[SPEED] node {node_id}: rc={rc} {out[-160:]} {err[-120:]}")
    return out.strip().splitlines()[-1] if out.strip() else (err or f'rc={rc}')[:160]


async def tune_vm_for_speed(container_name: str, node_id: int, is_vm: bool):
    """Per-VPS speed settings (VM disk/CPU pinning-free, safe on every host)."""
    try:
        await asyncio.to_thread(tune_node_for_speed, node_id)
    except Exception as e:
        logger.warning(f"[SPEED] host tuning skipped: {e}")
    if is_vm:
        for cmd in (f"config device override {container_name} root",
                    f"config set {container_name} limits.cpu.priority=10",
                    f"config device set {container_name} root io.cache=writeback"):
            try:
                await execute_lxc(container_name, cmd, node_id=node_id, operation_type="config")
            except Exception:
                pass


@app.route('/admin/nodes/<int:node_id>/speed-tune', methods=['POST'])
@login_required
@admin_required
def admin_node_speed_tune(node_id):
    if not get_node(node_id):
        return jsonify({'success': False, 'error': 'Node not found'}), 404
    return jsonify({'success': True, 'message': tune_node_for_speed(node_id)})


@app.route('/admin/nodes/<int:node_id>/kvm-support')
@login_required
@admin_required
def admin_node_kvm_support(node_id):
    """Can this node run KVM VMs? (/dev/kvm present + CPU virtualisation flag)"""
    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404
    if is_proxmox_node(node):
        return jsonify({'success': True, 'supported': True, 'detail': 'Proxmox'})
    cmd = ("echo dev=$(test -c /dev/kvm && echo 1 || echo 0); "
           "echo cpu=$(grep -cE 'vmx|svm' /proc/cpuinfo 2>/dev/null); "
           "echo virt=$(systemd-detect-virt 2>/dev/null || echo none)")
    out, err, rc = node_shell(node, cmd, 15, False)
    if rc != 0 and not out:
        return jsonify({'success': False, 'error': err or 'node unreachable'}), 502
    kv = dict(l.split('=', 1) for l in out.splitlines() if '=' in l)
    dev = kv.get('dev') == '1'
    cpu = int(kv.get('cpu') or 0) > 0
    detail = 'KVM ready' if dev else ('CPU supports it, /dev/kvm missing' if cpu
             else 'No hardware virtualisation (VMs run slow via emulation)')
    return jsonify({'success': True, 'supported': dev, 'cpu_flag': cpu,
                    'virt': kv.get('virt', ''), 'detail': detail})


@app.route('/admin/nodes/<int:node_id>/console')
@login_required
@admin_required
def admin_node_console(node_id):
    node = get_node(node_id)
    if not node:
        flash('Node not found', 'danger')
        return redirect(url_for('admin_nodes'))
    return render_template('admin/node_console.html',
                           panel_name=get_setting('site_name', 'HVM PANEL'), node=node,
                           is_proxmox=bool(is_proxmox_node(node)))


@app.route('/vps/<int:vps_id>/ssh', methods=['POST'])
@login_required
def vps_ssh(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    try:
        container_name = vps['container_name']
        node_id = vps['node_id']
        session_name = f"hvm-sshx-{datetime.now().strftime('%Y%m%d%H%M%S')}"
        node_ = get_node(node_id)
        _pve = bool(node_ and is_proxmox_node(node_))
        _ssh = None
        if _pve:   # Proxmox guest: run the commands over SSH (root + stored password)
            _c, _ch, _l = _console_open_ssh(vps, node_, 80, 24)
            _ch.close(); _ssh = _c
        def _x(cmd, t=180):
            if _ssh is not None:
                _i, _o, _e = _ssh.exec_command(cmd, timeout=t)
                return _o.read().decode(errors='replace')
            return run_sync(execute_lxc(container_name, f"exec {container_name} -- sh -c {shlex.quote(cmd)}",
                                        node_id=node_id, operation_type="config", timeout=t))
        try:
            _x("command -v sshx >/dev/null 2>&1 || { (command -v curl >/dev/null 2>&1 || "
               "(apt-get update -y >/dev/null 2>&1 && apt-get install -y curl >/dev/null 2>&1) || apk add curl >/dev/null 2>&1); "
               "curl -sSf https://sshx.io/get | sh >/dev/null 2>&1; }; command -v sshx")
        except Exception as e:
            return jsonify({'success': False, 'error': f'Could not install sshx: {e}'}), 500
        log = f"/tmp/{session_name}.log"
        _x(f"pkill -x sshx >/dev/null 2>&1; rm -f {log}; (setsid nohup sshx -q < /dev/null > {log} 2>&1 &) ; sleep 1; true", 30)
        ssh_url = ''
        for _ in range(12):
            run_sync(asyncio.sleep(1))
            try:
                out = _x(f"cat {log} 2>/dev/null", 20)
            except Exception:
                out = ''
            m = re.search(r'https://sshx\.io/s/\S+', out or '')
            if m:
                ssh_url = m.group(0).strip()
                break
        web_url = ssh_url

        if ssh_url:
            log_activity(current_user.id, 'generate_ssh', 'vps', str(vps_id))
            create_notification(current_user.id, 'info', 'SSH Session Created', f'SSH session created for {container_name}')
            return jsonify({
                'success': True,
                'ssh_url': ssh_url,
                'web_url': web_url,
                'session': session_name
            })
        else:
            return jsonify({'success': False, 'error': 'Could not generate SSH URL'}), 500
    except Exception as e:
        logger.error(f"SSH generation error: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/vps/<int:vps_id>/stats')
@login_required
def vps_stats(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    try:
        # Use shorter timeout for stats requests to prevent hanging
        stats = run_sync(get_container_stats(vps['container_name'], vps['node_id']))

        if not stats:
            logger.warning(f"No stats returned for VPS {vps_id}")
            return jsonify({
                'success': True,
                'stats': {
                    'status': vps.get('status', 'stopped').lower(),
                    'cpu': 0.0,
                    'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                    'disk': {'use_percent': '0%'},
                    'uptime': 'Unknown',
                    'processes': 0,
                    'network': {},
                    'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                    'private_ip': 'N/A',
                    'connection_issue': True
                }
            })

        # Clean up cached/error statuses for display
        raw_status = stats.get('status', 'unknown')
        connection_issue = False
        display_status = raw_status

        if raw_status and ('_cached' in raw_status or raw_status in ('timeout', 'error', 'unknown', 'server_error', 'circuit_open', 'connection_error')):
            connection_issue = True
            # Use database status for display
            display_status = vps.get('status', 'stopped').lower()
            logger.debug(f"VPS {vps_id} has connection issue: '{raw_status}', using display status: '{display_status}'")

        stats['status'] = display_status
        stats['connection_issue'] = connection_issue
        stats['raw_status'] = raw_status  # Keep original for debugging
        try:   # make disk / ram usable by every page: pct + total always present
            _d = stats.get('disk') if isinstance(stats.get('disk'), dict) else {}
            if _d:
                if _d.get('pct') is None:
                    try: _d['pct'] = float(str(_d.get('use_percent', '')).replace('%', ''))
                    except Exception: pass
                if not _d.get('total') and _d.get('size'):
                    _d['total'] = _d['size']
                stats['disk'] = _d
            _r = stats.get('ram') if isinstance(stats.get('ram'), dict) else {}
            if _r and _r.get('pct') is None and _r.get('total'):
                _r['pct'] = round(float(_r.get('used') or 0) * 100 / float(_r['total']), 1)
        except Exception:
            pass

        # Keep DB status in sync with the real container state (the detail
        # page renders from the DB first, then corrects itself via AJAX)
        if (not connection_issue and raw_status in ('running', 'stopped', 'frozen')
                and (vps.get('status') or '') not in BUSY_STATUSES
                and not is_vps_suspended(vps)
                and raw_status != (vps.get('status') or '')):
            try:
                update_vps(vps_id, status=raw_status)
            except Exception as e:
                logger.debug(f"status sync failed for VPS {vps_id}: {e}")

        # Get private IP if VPS is running (with timeout protection)
        private_ip = "N/A"
        if display_status == 'running' and not connection_issue:
            try:
                # Use asyncio.wait_for to add timeout protection
                private_ip = run_sync(
                    asyncio.wait_for(
                        get_container_private_ip(vps['container_name'], vps['node_id'], vps.get('ip_address')),
                        timeout=10.0  # 10 second timeout
                    )
                )
            except asyncio.TimeoutError:
                logger.warning(f"Timeout getting private IP for VPS {vps_id}")
                private_ip = "N/A"
            except Exception as e:
                logger.warning(f"Error getting private IP for VPS {vps_id}: {e}")
                private_ip = "N/A"
        elif raw_status.endswith('_cached'):
            # For cached statuses, use cached private IP if available
            cached_stats = get_cached_vps_stats(vps['container_name'])
            if cached_stats and 'private_ip' in cached_stats:
                private_ip = cached_stats['private_ip']
                logger.debug(f"Using cached private IP for VPS {vps_id}: {private_ip}")

        stats['private_ip'] = private_ip

        # The list/detail pages draw a disk bar from disk.pct
        try:
            _d = stats.get('disk')
            if isinstance(_d, dict) and 'pct' not in _d:
                _d['pct'] = float(str(_d.get('use_percent', '0')).replace('%', '').strip() or 0)
        except Exception:
            pass

        # Store metrics in database asynchronously (non-blocking) - only for real running status
        if display_status == 'running' and not connection_issue:
            try:
                # Run metrics storage in background thread to avoid blocking
                import threading
                metrics_thread = threading.Thread(
                    target=store_vps_metrics_safe,
                    args=(vps_id, stats.copy()),
                    daemon=True
                )
                metrics_thread.start()
            except Exception as e:
                logger.warning(f"Error starting metrics storage thread for VPS {vps_id}: {e}")

        return jsonify({'success': True, 'stats': stats})

    except asyncio.TimeoutError:
        logger.warning(f"Timeout getting stats for VPS {vps_id}")
        return jsonify({
            'success': True,
            'stats': {
                'status': vps.get('status', 'stopped').lower(),
                'cpu': 0.0,
                'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                'disk': {'use_percent': '0%'},
                'uptime': 'Connection Timeout',
                'processes': 0,
                'network': {},
                'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                'private_ip': 'N/A',
                'connection_issue': True,
                'raw_status': 'timeout'
            }
        }), 200  # Return 200 so frontend doesn't treat as error

    except Exception as e:
        logger.error(f"Error getting stats for VPS {vps_id}: {e}")
        return jsonify({
            'success': True,
            'stats': {
                'status': vps.get('status', 'stopped').lower(),
                'cpu': 0.0,
                'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                'disk': {'use_percent': '0%'},
                'uptime': 'Error',
                'processes': 0,
                'network': {},
                'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                'private_ip': 'N/A',
                'connection_issue': True,
                'raw_status': 'error'
            }
        }), 200  # Return 200 so frontend doesn't treat as error


@app.route('/dashboard/stats')
@login_required
def dashboard_stats():
    """Bulk stats endpoint for dashboard - all VPS are checked in parallel."""
    try:
        vps_list = get_vps_for_user(current_user.id)
        bad = ('timeout', 'error', 'unknown', 'server_error', 'circuit_open', 'connection_error')

        def one(vps):
            db_status = (vps.get('status') or 'unknown').lower()
            if is_vps_suspended(vps):
                return vps['id'], {'status': 'suspended', 'cpu': 0, 'ram': {'pct': 0}}
            if db_status in BUSY_STATUSES:
                return vps['id'], {'status': db_status, 'cpu': 0, 'ram': {'pct': 0}}
            try:
                stats = run_sync(asyncio.wait_for(
                    get_container_stats(vps['container_name'], vps['node_id']), timeout=6.0))
            except Exception:
                stats = None
            if not stats or not stats.get('status'):
                return vps['id'], {'status': db_status, 'cpu': 0, 'ram': {'pct': 0}}
            raw = stats['status']
            status = db_status if ('_cached' in raw or raw in bad) else raw.lower()
            return vps['id'], {'status': status, 'cpu': stats.get('cpu', 0),
                               'ram': stats.get('ram', {'pct': 0}), 'disk': stats.get('disk')}

        stats_data = dict(_parallel_map(one, vps_list))
        return jsonify({'success': True, 'stats': stats_data})
    except Exception as e:
        logger.error(f"Error getting bulk dashboard stats: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/vps/<int:vps_id>/metrics/history')
@login_required
def vps_metrics_history(vps_id):
    """Get historical performance metrics for charts"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    try:
        # Get time range from query parameters
        time_range = request.args.get('range', '1h')  # 1m, 5m, 10m, 30m, 1h, 6h, 24h
        limit = get_limit_for_range(time_range)

        # Get historical metrics from database
        metrics = get_vps_metrics_history(vps_id, time_range, limit)

        return jsonify({
            'success': True,
            'metrics': metrics,
            'range': time_range,
            'count': len(metrics)
        })
    except Exception as e:
        logger.error(f"Error getting metrics history for VPS {vps_id}: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/vps/<int:vps_id>/metrics/live')
@login_required
def vps_metrics_live(vps_id):
    """Get live performance metrics with enhanced error handling and stability"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    try:
        # Check if circuit breaker is open before attempting to get stats
        if vps['node_id'] and is_node_circuit_open(vps['node_id']):
            logger.info(f"Circuit breaker open for node {vps['node_id']}, returning cached stats for VPS {vps_id}")
            return jsonify({
                'success': True,
                'stats': {
                    'status': 'circuit_open',
                    'cpu': 0.0,
                    'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                    'disk': {'use_percent': '0%'},
                    'uptime': 'Circuit Breaker Open',
                    'processes': 0,
                    'network': {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0},
                    'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                    'disk_io': {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}
                },
                'timestamp': datetime.now().isoformat(),
                'node_health': get_node_health_status(vps['node_id'])
            })

        # Get basic stats with timeout protection
        stats = run_sync(
            asyncio.wait_for(
                get_container_stats(vps['container_name'], vps['node_id']),
                timeout=8.0  # Increased timeout slightly for better reliability
            )
        )

        if not stats:
            # Return minimal stats if no data available
            stats = {
                'status': 'unknown',
                'cpu': 0.0,
                'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                'disk': {'use_percent': '0%'},
                'uptime': 'Unknown',
                'processes': 0,
                'network': {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0},
                'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                'disk_io': {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}
            }

        # Only try to get enhanced stats if container is running and basic stats worked
        # Skip enhanced stats for error states to prevent cascading failures
        if stats.get('status') == 'running':
            try:
                # Try to get enhanced network stats with timeout
                network_stats = run_sync(
                    asyncio.wait_for(
                        get_enhanced_network_stats_safe(vps['container_name'], vps['node_id']),
                        timeout=3.0
                    )
                )
                if network_stats:
                    stats['network'] = network_stats
            except (asyncio.TimeoutError, Exception) as e:
                logger.debug(f"Failed to get enhanced network stats for VPS {vps_id}: {e}")
                stats['network'] = {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0}

            try:
                # Try to get disk I/O stats with timeout
                disk_io = run_sync(
                    asyncio.wait_for(
                        get_disk_io_stats_safe(vps['container_name'], vps['node_id']),
                        timeout=3.0
                    )
                )
                if disk_io:
                    stats['disk_io'] = disk_io
            except (asyncio.TimeoutError, Exception) as e:
                logger.debug(f"Failed to get disk I/O stats for VPS {vps_id}: {e}")
                stats['disk_io'] = {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}

            try:
                # Try to get system info with timeout
                system_info = run_sync(
                    asyncio.wait_for(
                        get_system_info_safe(vps['container_name'], vps['node_id']),
                        timeout=3.0
                    )
                )
                if system_info:
                    stats.update(system_info)
            except (asyncio.TimeoutError, Exception) as e:
                logger.debug(f"Failed to get system info for VPS {vps_id}: {e}")
                # Ensure these fields exist
                if 'processes' not in stats:
                    stats['processes'] = 0
                if 'load_average' not in stats:
                    stats['load_average'] = {'1min': 0.0, '5min': 0.0, '15min': 0.0}

            # Store metrics in background only for running containers (non-blocking)
            try:
                import threading
                metrics_thread = threading.Thread(
                    target=store_vps_metrics_safe,
                    args=(vps_id, stats.copy()),
                    daemon=True
                )
                metrics_thread.start()
            except Exception as e:
                logger.debug(f"Error starting metrics storage thread for VPS {vps_id}: {e}")
        else:
            # For non-running containers, ensure all required fields exist
            if 'network' not in stats:
                stats['network'] = {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0}
            if 'disk_io' not in stats:
                stats['disk_io'] = {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}
            if 'processes' not in stats:
                stats['processes'] = 0
            if 'load_average' not in stats:
                stats['load_average'] = {'1min': 0.0, '5min': 0.0, '15min': 0.0}

        return jsonify({
            'success': True,
            'stats': stats,
            'timestamp': datetime.now().isoformat(),
            'node_health': get_node_health_status(vps['node_id']) if vps['node_id'] else None
        })

    except asyncio.TimeoutError:
        logger.warning(f"Timeout getting live metrics for VPS {vps_id}")
        return jsonify({
            'success': False,
            'error': 'Timeout getting metrics',
            'stats': {
                'status': 'timeout',
                'cpu': 0.0,
                'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                'disk': {'use_percent': '0%'},
                'uptime': 'Timeout',
                'processes': 0,
                'network': {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0},
                'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                'disk_io': {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}
            },
            'timestamp': datetime.now().isoformat(),
            'node_health': get_node_health_status(vps['node_id']) if vps['node_id'] else None
        }), 200  # Return 200 so frontend doesn't treat as error

    except Exception as e:
        logger.error(f"Error getting live metrics for VPS {vps_id}: {e}")
        return jsonify({
            'success': False,
            'error': 'Failed to get metrics',
            'stats': {
                'status': 'error',
                'cpu': 0.0,
                'ram': {'used': 0, 'total': 0, 'pct': 0.0},
                'disk': {'use_percent': '0%'},
                'uptime': 'Error',
                'processes': 0,
                'network': {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0},
                'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0},
                'disk_io': {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}
            },
            'timestamp': datetime.now().isoformat(),
            'node_health': get_node_health_status(vps['node_id']) if vps['node_id'] else None
        }), 200  # Return 200 so frontend doesn't treat as error

def _remove_vps_ip(vps, private_ip=None):
    """Remove the public IPv4 of a VPS (direct + AWS NAT). Returns (ok, message_or_error, http_code).

    Works whether the VPS is running or stopped: it clears host routes /
    iptables / LXD devices, then always clears the IP in the database.
    """
    vps_id = vps['id']
    old_ip = (vps.get('ip_address') or '').strip()
    private_ip = (private_ip or vps.get('aws_private_ip') or '').strip() or None
    container_name, node_id = vps['container_name'], vps['node_id']

    if not old_ip and not private_ip:
        return False, 'No IP address is assigned to this VPS', 400

    cleanup_warning = None
    try:
        if old_ip:
            run_sync(remove_routed_ip(container_name, old_ip, node_id,
                                      aws_private_ip=private_ip))
        elif private_ip:
            run_sync(remove_routed_ip_aws(container_name, private_ip, private_ip, node_id))
    except Exception as e:
        # The host may already be clean (rules removed manually, container
        # re-created, ...). Don't leave the panel stuck on an IP that can
        # never be removed: log it, clear the DB and report a warning.
        cleanup_warning = str(e)
        logger.warning(f"IP cleanup for VPS {vps_id} ({old_ip}) reported: {e}")

    db_fields = {'ip_address': None}
    if 'aws_private_ip' in vps:
        db_fields['aws_private_ip'] = None
    update_vps(vps_id, **db_fields)

    # Put the container back on its default bridge NIC if it lost eth0
    try:
        node = get_node(node_id)
        if not is_proxmox_node(node):  # local AND remote LXD nodes
            cq = shlex.quote(container_name)
            _, _, has_nic = node_shell(node,
                f"lxc config show {cq} --expanded < /dev/null | grep -qE '^  eth0:'", 30)
            if has_nic == 1:  # grep ran fine but found no eth0
                node_shell(node, f"lxc config device add {cq} eth0 nic nictype=bridged "
                           f"parent={CONTAINER_BRIDGE} name=eth0 < /dev/null", 60)
    except Exception as e:
        logger.debug(f"eth0 restore check skipped for {container_name}: {e}")

    log_activity(current_user.id, 'remove_ip', 'vps', str(vps_id), {
        'old_ip': old_ip, 'private_ip': private_ip, 'container': container_name,
        'warning': cleanup_warning})
    try:
        create_notification(vps['user_id'], 'info', 'IP Address Removed',
                            f'IP address {old_ip or private_ip} was removed from VPS {container_name}.')
    except Exception:
        pass

    msg = f'IP address {old_ip or private_ip} removed'
    if cleanup_warning:
        msg += ' (some host rules were already gone)'
    return True, msg, 200


@app.route('/vps/<int:vps_id>/ip/remove', methods=['POST'])
@login_required
def vps_remove_ip(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403
    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json(silent=True) or {}
    private_ip = (data.get('private_ip') or '').strip() or None
    if private_ip:
        try:
            ipaddress.IPv4Address(private_ip)
        except ValueError:
            private_ip = None

    try:
        ok, msg, code = _remove_vps_ip(vps, private_ip)
    except Exception as e:
        logger.error(f"Error removing IP for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500
    if not ok:
        return jsonify({'success': False, 'error': msg}), code
    return jsonify({'success': True, 'message': msg, 'old_ip': vps.get('ip_address')})


@app.route('/vps/<int:vps_id>/ip', methods=['POST'])
@login_required
def vps_change_ip(vps_id):
    """Add / change / remove VPS IP address (direct-routed or AWS NAT)"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json(silent=True) or {}
    new_ip = (data.get('ip_address') or '').strip()
    ip_type = (data.get('ip_type') or 'direct').strip().lower()
    if ip_type in ('oracle', 'azure'):
        ip_type = 'aws'        # same secondary-private-IP NAT method as AWS
    private_ip = (data.get('private_ip') or '').strip() or None

    # Empty IP = remove. Removal does not need the VPS to be running.
    if not new_ip:
        try:
            ok, msg, code = _remove_vps_ip(vps, private_ip)
        except Exception as e:
            logger.error(f"Error removing IP for VPS {vps_id}: {e}", exc_info=True)
            return jsonify({'success': False, 'error': str(e)}), 500
        if not ok:
            return jsonify({'success': False, 'error': msg}), code
        return jsonify({'success': True, 'message': msg,
                        'old_ip': vps.get('ip_address'), 'new_ip': None})

    try:
        ipaddress.IPv4Address(new_ip)
        if private_ip:
            ipaddress.IPv4Address(private_ip)
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid IPv4 address format'}), 400
    if ip_type != 'aws':
        private_ip = None

    try:
        old_ip = vps.get('ip_address')
        container_name = vps['container_name']
        node_id = vps['node_id']

        status = run_sync(get_container_status(container_name, node_id))
        if status != 'running':
            return jsonify({'success': False, 'error': 'VPS must be running to change IP address'}), 400

        if old_ip:
            run_sync(update_routed_ip(container_name, old_ip, new_ip, node_id,
                                      new_aws_private_ip=private_ip))
            message = f'IP address changed from {old_ip} to {new_ip}'
        else:
            run_sync(configure_routed_ip(container_name, new_ip, node_id,
                                         aws_private_ip=private_ip))
            message = f'IP address {new_ip} added'

        update_vps(vps_id, ip_address=new_ip)
        threading.Thread(target=reconcile_nat_rules_all, daemon=True).start()

        log_activity(current_user.id, 'change_ip', 'vps', str(vps_id), {
            'old_ip': old_ip, 'new_ip': new_ip, 'ip_type': ip_type,
            'private_ip': private_ip, 'container': container_name
        })
        create_notification(
            vps['user_id'], 'info', 'IP Address Changed',
            f'IP address for VPS {container_name} has been updated. {message}'
        )
        return jsonify({'success': True, 'message': message,
                        'old_ip': old_ip, 'new_ip': new_ip})

    except Exception as e:
        logger.error(f"Error changing IP for VPS {vps_id}: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/vps/<int:vps_id>/rename', methods=['POST'])
@login_required
def vps_rename(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    # Allow VPS owner or admin
    if vps['user_id'] != current_user.id and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    data = request.get_json()
    new_name = data.get('hostname')

    if not new_name or len(new_name) < 3 or len(new_name) > 63:
        return jsonify({'success': False, 'error': 'Invalid hostname'}), 400

    if not re.match(r'^[a-zA-Z0-9][a-zA-Z0-9\-]*[a-zA-Z0-9]$', new_name):
        return jsonify({'success': False, 'error': 'Invalid hostname format'}), 400

    try:
        run_sync(execute_lxc(vps['container_name'], f"exec {vps['container_name']} -- hostnamectl set-hostname {new_name}", node_id=vps['node_id']))
        update_vps(vps_id, hostname=new_name)
        log_activity(current_user.id, 'rename_vps', 'vps', str(vps_id), {'new_name': new_name})

        # Log if admin renamed someone else's VPS
        if current_user.is_admin and current_user.id != vps['user_id']:
            log_activity(current_user.id, 'admin_rename_vps', 'vps', str(vps_id),
                        {'new_name': new_name, 'owner_id': vps['user_id']})

        create_notification(current_user.id, 'success', 'VPS Renamed', f'VPS renamed to {new_name}')
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/vps/<int:vps_id>/notes', methods=['POST'])
@login_required
def vps_notes(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps or vps['user_id'] != current_user.id:
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    data = request.get_json()
    notes = data.get('notes', '')

    update_vps(vps_id, notes=notes)
    return jsonify({'success': True})

@app.route('/vps/<int:vps_id>/password', methods=['GET'])
@login_required
def vps_get_password(vps_id):
    """Get current VPS password"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        # Check access permissions
        if vps['user_id'] != current_user.id and not current_user.is_admin:
            return jsonify({'success': False, 'error': 'Access denied'}), 403

        # Get password from database metadata
        password = get_vps_password(vps_id)
        container_name = vps['container_name']
        node_id = vps['node_id']
        password_source = 'database'

        # Try to get container status
        try:
            status = run_sync(get_container_status(container_name, node_id))
        except:
            status = 'unknown'

        return jsonify({
            'success': True,
            'password': password,
            'source': password_source,
            'container_status': status,
            'password_length': len(password)
        })

    except Exception as e:
        logger.error(f"Error getting password for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': 'Internal server error'}), 500

@app.route('/vps/<int:vps_id>/password/generate', methods=['POST'])
@login_required
def vps_generate_password(vps_id):
    """Generate a secure password for VPS"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        # Check access permissions
        if vps['user_id'] != current_user.id and not current_user.is_admin:
            return jsonify({'success': False, 'error': 'Access denied'}), 403

        # Use our strong password generator
        password = generate_strong_vps_password()

        return jsonify({
            'success': True,
            'password': password,
            'length': len(password)
        })

    except Exception as e:
        logger.error(f"Error generating password for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': 'Internal server error'}), 500

@app.route('/vps/<int:vps_id>/password/refresh', methods=['POST'])
@login_required
def vps_refresh_password(vps_id):
    """Refresh password from VPS (re-read from container or database)"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        if vps['user_id'] != current_user.id and not current_user.is_admin:
            return jsonify({'success': False, 'error': 'Access denied'}), 403

        container_name = vps['container_name']
        node_id = vps['node_id']
        password = vps.get('root_password', 'root')
        note = None

        try:
            status = run_sync(get_container_status(container_name, node_id))
            logger.info(f"Container {container_name} status: {status}")

            if status.upper() == 'RUNNING':
                password_files = ['/root/.hvm_password', '/etc/hvm/password', '/root/.ssh/root_password']
                synced = False

                for pwd_file in password_files:
                    try:
                        # FIX 1: correct lxc exec format
                        result = run_sync(execute_lxc(container_name, f"exec {container_name} -- cat {pwd_file}", node_id=node_id, timeout=5))

                        if result and result.strip():
                            password = result.strip()
                            update_vps(vps_id, root_password=password)
                            note = f'Password synced from container ({pwd_file})'
                            logger.info(f"Password synced from {pwd_file} for VPS {vps_id}")
                            synced = True
                            break
                    except Exception as e:
                        logger.warning(f"Failed to read {pwd_file} from {container_name}: {e}")
                        continue

                if not synced:
                    logger.info(f"Password file not found, creating .hvm_password in {container_name}")

                    # FIX 2: use printf to safely handle special characters in password
                    escaped_password = password.replace("'", "'\\''")  # escape single quotes

                    create_cmds = [
                        f"exec {container_name} -- bash -c \"printf '%s' '{escaped_password}' > /root/.hvm_password && chmod 600 /root/.hvm_password\"",
                        f"exec {container_name} -- bash -c \"mkdir -p /etc/hvm && printf '%s' '{escaped_password}' > /etc/hvm/password && chmod 600 /etc/hvm/password\"",
                    ]
                    for cmd in create_cmds:
                        try:
                            run_sync(execute_lxc(container_name, cmd, node_id=node_id, timeout=5))
                        except Exception as e:
                            logger.warning(f"Failed to create password file: {e}")

                    note = 'Password file created in container from database'
            else:
                note = f'VPS is {status.lower()}. Showing stored password.'
                logger.info(f"Container not running, returning database password for VPS {vps_id}")

        except Exception as e:
            logger.error(f"Container sync failed for VPS {vps_id}: {e}", exc_info=True)
            note = 'Showing stored password (container sync failed)'

        # FIX 3: remove ip_address — log_activity() doesn't support it
        log_activity(
            user_id=current_user.id,
            action='vps_password_refresh',
            resource_type='vps',
            resource_id=str(vps_id),
            details=f'Refreshed password for VPS {vps["hostname"]}'
        )

        return jsonify({
            'success': True,
            'password': password,
            'note': note
        })

    except Exception as e:
        logger.error(f"Error in password refresh endpoint: {e}", exc_info=True)
        return jsonify({'success': False, 'error': 'Internal server error'}), 500

def _set_guest_root_password(vps, new_password):
    """Set root's password inside the guest and verify. Returns True if changed, False if the
    VPS is stopped (then only the stored password is updated). Raises on real failures."""
    container_name, node_id = vps['container_name'], vps['node_id']
    node = get_node(node_id)
    b64 = base64.b64encode(f"root:{new_password}\n".encode()).decode()
    cmd = f"echo {b64} | base64 -d | chpasswd"

    if node and is_proxmox_node(node):
        st = (pve_guest_status(node, container_name) or {}).get('status')
        if st != 'running':
            return False
        api = ProxmoxAPI.for_node(node, timeout=20)
        vmid, kind, pn = _pve_vps_ref(container_name, node)
        errs = []
        if kind == 'qemu':      # guest agent can set it without any login
            try:
                api.post(f"/nodes/{pn}/qemu/{vmid}/agent/set-user-password",
                         username='root', password=new_password)
                return True
            except Exception as e:
                errs.append(f'agent: {e}')
        elif not (node.get('pve_agent_url') or '').strip():
            errs.append('no HVM host agent on the Proxmox node (pct exec unavailable), using SSH')
        else:                   # LXC: run chpasswd on the Proxmox host via pct exec (host agent)
            try:
                inner = (cmd + " && "
                         "(sed -i -E 's/^#?\\s*PermitRootLogin.*/PermitRootLogin yes/;s/^#?\\s*PasswordAuthentication.*/PasswordAuthentication yes/' /etc/ssh/sshd_config 2>/dev/null; "
                         "mkdir -p /etc/ssh/sshd_config.d 2>/dev/null; "
                         "printf 'PermitRootLogin yes\\nPasswordAuthentication yes\\n' > /etc/ssh/sshd_config.d/00-hvm.conf 2>/dev/null; "
                         "(systemctl restart ssh || systemctl restart sshd || service ssh restart || service sshd restart) >/dev/null 2>&1; true)")
                out, err, rc = node_shell(node, f"pct exec {int(vmid)} -- sh -c {shlex.quote(inner)}", 40)
                if rc == 0:
                    chk, _e, _rc = node_shell(node, f"pct exec {int(vmid)} -- sh -c 'passwd -S root 2>/dev/null || grep \"^root:\" /etc/shadow | cut -c1-12'", 15)
                    if not re.search(r"\broot\s+(L|NP)\b", chk or '') and not re.search(r"^root:[!*]", chk or ''):
                        return True
                    errs.append('pct exec: root still locked')
                else:
                    errs.append(f'pct exec rc={rc}: {(err or out or "").strip()[:200]}')
            except Exception as e:
                errs.append(f'pct exec: {e}')
        # Last resort: SSH into the guest with the stored password
        try:
            if not SSH_AVAILABLE:
                raise RuntimeError('paramiko is not installed on the panel')
            host = pve_guest_ip(node, container_name)
            if not host or host == 'N/A':
                raise RuntimeError('guest has no IP yet')
            old = get_vps_password(vps['id']) or ''
            c = paramiko.SSHClient()
            c.set_missing_host_key_policy(paramiko.AutoAddPolicy())
            c.connect(host, 22, 'root', old, timeout=10, banner_timeout=10, auth_timeout=10,
                      allow_agent=False, look_for_keys=False)
            try:
                _i, o, e = c.exec_command(cmd, timeout=20)
                if o.channel.recv_exit_status() != 0:
                    raise RuntimeError((e.read().decode() or 'chpasswd failed').strip())
            finally:
                c.close()
            return True
        except Exception as e:
            errs.append(f'ssh: {e}')
        raise RuntimeError('; '.join(errs))

    status = (run_sync(get_container_status(container_name, node_id)) or '').lower()
    if status != 'running':
        return False
    run_sync(execute_lxc(container_name, f"exec {container_name} -- sh -c {shlex.quote(cmd)}",
                         node_id=node_id, operation_type="config", timeout=30))
    state = run_sync(execute_lxc(container_name, f"exec {container_name} -- sh -c {shlex.quote('passwd -S root 2>/dev/null || true')}",
                                 node_id=node_id, operation_type="config", timeout=15))
    if isinstance(state, str) and re.search(r"\broot\s+(L|NP)\b", state):
        raise RuntimeError('root account is still locked after chpasswd')
    return True


@app.route('/vps/<int:vps_id>/password/change', methods=['POST'])
@login_required
def vps_change_password(vps_id):
    """Change VPS root password"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        # Check access permissions
        if vps['user_id'] != current_user.id and not current_user.is_admin:
            return jsonify({'success': False, 'error': 'Access denied'}), 403

        # Check if VPS is suspended
        if is_vps_suspended(vps) and not current_user.is_admin:
            return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

        data = request.get_json()
        new_password = data.get('password', '').strip()

        # Enhanced password validation
        if not new_password:
            return jsonify({'success': False, 'error': 'Password is required'}), 400

        if len(new_password) < 8:
            return jsonify({'success': False, 'error': 'Password must be at least 8 characters'}), 400

        if len(new_password) > 128:
            return jsonify({'success': False, 'error': 'Password must be less than 128 characters'}), 400

        # Check for common weak passwords
        weak_passwords = ['password', '12345678', 'qwerty123', 'admin123', 'root1234']
        if new_password.lower() in weak_passwords:
            return jsonify({'success': False, 'error': 'Password is too weak. Please choose a stronger password'}), 400

        container_name = vps['container_name']
        node_id = vps['node_id']
        password_changed_in_container = False

        logger.info(f"Changing password for VPS {vps_id} ({container_name})")

        # Really change it inside the guest (LXD container, KVM VM, Proxmox LXC/QEMU)
        try:
            password_changed_in_container = _set_guest_root_password(vps, new_password)
        except Exception as e:
            logger.error(f"Password change failed for {container_name}: {e}")
            return jsonify({'success': False, 'error': f'Could not change the password inside the VPS: {e}'}), 500

        # Update password in database
        try:
            update_vps(vps_id, root_password=new_password)
            logger.info(f"Password updated in database for VPS {vps_id}")
        except Exception as e:
            logger.error(f"Failed to update password in database for VPS {vps_id}: {e}")
            return jsonify({'success': False, 'error': 'Failed to update password in database'}), 500

        # Log activity
        log_activity(
            user_id=current_user.id,
            action='vps_password_change',
            resource_type='vps',
            resource_id=str(vps_id),
            details={'container_name': container_name, 'changed_in_container': password_changed_in_container}
        )

        # Send notification
        create_notification(
            user_id=vps['user_id'],
            title='VPS Password Changed',
            message=f'Password for VPS {vps["hostname"]} has been changed successfully.',
            type='success'
        )

        # Emit socket event if available
        if socketio:
            socketio.emit('vps_password_changed', {
                'vps_id': vps_id,
                'container_name': container_name,
                'changed_in_container': password_changed_in_container
            }, room=f'vps_{vps_id}')

        response_message = 'Password changed successfully'
        if not password_changed_in_container:
            response_message += ' (VPS was not running - password will be applied when VPS starts)'

        return jsonify({
            'success': True,
            'message': response_message,
            'changed_in_container': password_changed_in_container,
            'container_status': status if 'status' in locals() else 'unknown'
        })

    except Exception as e:
        logger.error(f"Password change error for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': 'Internal server error'}), 500

@app.route('/vps/<int:vps_id>/bandwidth-usage')
@login_required
def vps_get_bandwidth_usage(vps_id):
    """Get current bandwidth usage for a VPS"""
    vps = get_vps_by_id(vps_id)
    if not vps or (vps['user_id'] != current_user.id and not current_user.is_admin):
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    try:
        # Check if VPS is actually running (not just cached status)
        vps_status = vps.get('status', '').lower()

        # Only get bandwidth usage if VPS is running and has bandwidth quota
        if vps_status == 'running' and vps.get('bandwidth_quota_gb', 0) > 0:
            try:
                logger.debug(f"Fetching bandwidth usage for VPS {vps_id} ({vps['container_name']})")

                # Use timeout to prevent hanging
                usage_data = run_sync(
                    asyncio.wait_for(
                        get_bandwidth_usage(vps['container_name'], vps['node_id']),
                        timeout=10.0  # 10 second timeout
                    )
                )

                if usage_data and usage_data.get('total_gb', 0) >= 0:
                    # Update database with current usage
                    new_usage = usage_data['total_gb']
                    update_vps(vps_id, bandwidth_used_gb=new_usage)

                    return jsonify({
                        'success': True,
                        'usage': {
                            'total_gb': usage_data['total_gb'],
                            'rx_bytes': usage_data['rx_bytes'],
                            'tx_bytes': usage_data['tx_bytes'],
                            'quota_gb': vps.get('bandwidth_quota_gb', 0),
                            'quota_exceeded': usage_data.get('quota_exceeded', False),
                            'percentage': (usage_data['total_gb'] / max(vps.get('bandwidth_quota_gb', 1), 1)) * 100 if vps.get('bandwidth_quota_gb', 0) > 0 else 0
                        }
                    })
                else:
                    logger.debug(f"VPS {vps_id} bandwidth usage: no valid data returned")

            except asyncio.TimeoutError:
                logger.warning(f"Timeout getting bandwidth usage for VPS {vps_id}")
                # Return stored usage on timeout
                return jsonify({
                    'success': True,
                    'usage': {
                        'total_gb': vps.get('bandwidth_used_gb', 0),
                        'rx_bytes': 0,
                        'tx_bytes': 0,
                        'quota_gb': vps.get('bandwidth_quota_gb', 0),
                        'quota_exceeded': False,
                        'percentage': (vps.get('bandwidth_used_gb', 0) / max(vps.get('bandwidth_quota_gb', 1), 1)) * 100 if vps.get('bandwidth_quota_gb', 0) > 0 else 0
                    }
                })
            except Exception as e:
                logger.error(f"Error getting live bandwidth usage for VPS {vps_id}: {e}")
                # Fall through to return stored usage

        # VPS is not running or no quota, return stored usage
        return jsonify({
            'success': True,
            'usage': {
                'total_gb': vps.get('bandwidth_used_gb', 0),
                'rx_bytes': 0,
                'tx_bytes': 0,
                'quota_gb': vps.get('bandwidth_quota_gb', 0),
                'quota_exceeded': False,
                'percentage': (vps.get('bandwidth_used_gb', 0) / max(vps.get('bandwidth_quota_gb', 1), 1)) * 100 if vps.get('bandwidth_quota_gb', 0) > 0 else 0
            }
        })

    except Exception as e:
        logger.error(f"Error getting bandwidth usage for VPS {vps_id}: {e}")
        return jsonify({
            'success': False,
            'error': 'Failed to get bandwidth usage',
            'usage': {
                'total_gb': vps.get('bandwidth_used_gb', 0),
                'rx_bytes': 0,
                'tx_bytes': 0,
                'quota_gb': vps.get('bandwidth_quota_gb', 0),
                'quota_exceeded': False,
                'percentage': 0
            }
        }), 200  # Return 200 so frontend doesn't treat as error

@app.route('/vps/<int:vps_id>/bandwidth-quota', methods=['POST'])
@login_required
def vps_update_bandwidth_quota(vps_id):
    """Update bandwidth quota for a VPS"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        # Check permissions
        if not current_user.is_admin and vps['user_id'] != current_user.id:
            return jsonify({'success': False, 'error': 'Access denied'}), 403

        data = request.get_json()
        if not data:
            return jsonify({'success': False, 'error': 'No data provided'}), 400

        quota_gb = int(data.get('quota_gb', 0))
        reset_usage = bool(data.get('reset_usage', False))

        # Validate inputs
        if quota_gb < 0 or quota_gb > 10000:
            return jsonify({'success': False, 'error': 'Bandwidth quota must be between 0 and 10000 GB'}), 400

        container_name = vps['container_name']
        node_id = vps['node_id']

        logger.info(f"Updating bandwidth quota for VPS {vps_id} ({container_name}): {quota_gb}GB")

        # Apply bandwidth quota to running container
        try:
            status = run_sync(get_container_status(container_name, node_id))
            if status.upper() == 'RUNNING':
                run_sync(configure_bandwidth_quota(container_name, quota_gb, node_id))
                logger.info(f"Bandwidth quota applied to running container {container_name}")

                # Reset usage if requested
                if reset_usage:
                    run_sync(reset_bandwidth_usage(container_name, node_id))
                    logger.info(f"Bandwidth usage reset for {container_name}")
            else:
                logger.info(f"Container {container_name} is not running (status: {status}). Quota will be applied when started.")
        except Exception as e:
            logger.error(f"Failed to apply bandwidth quota to container {container_name}: {e}")
            return jsonify({'success': False, 'error': f'Failed to apply bandwidth quota: {str(e)}'}), 500

        # Update database
        try:
            with get_db() as conn:
                cur = conn.cursor()
                update_fields = ['bandwidth_quota_gb = ?', 'updated_at = ?']
                update_values = [quota_gb, datetime.now().isoformat()]

                if reset_usage:
                    update_fields.extend(['bandwidth_used_gb = ?', 'bandwidth_reset_date = ?'])
                    update_values.extend([0.0, datetime.now().isoformat()])

                update_values.append(vps_id)

                cur.execute(f'''UPDATE vps SET {', '.join(update_fields)} WHERE id = ?''', update_values)
                conn.commit()
                logger.info(f"Bandwidth quota updated in database for VPS {vps_id}")
        except Exception as e:
            logger.error(f"Failed to update bandwidth quota in database for VPS {vps_id}: {e}")
            return jsonify({'success': False, 'error': 'Failed to update database'}), 500

        # Update config string to include bandwidth quota
        try:
            config_parts = []
            if vps['ram']:
                config_parts.append(vps['ram'] + ' RAM')
            if vps['cpu']:
                config_parts.append(vps['cpu'] + ' CPU')
            if vps['storage']:
                config_parts.append(vps['storage'] + ' Disk')

            if quota_gb > 0:
                config_parts.append(f"{format_bandwidth_quota(quota_gb)} Quota")

            new_config = ' / '.join(config_parts)

            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('UPDATE vps SET config = ? WHERE id = ?', (new_config, vps_id))
                conn.commit()
        except Exception as e:
            logger.warning(f"Failed to update config string for VPS {vps_id}: {e}")

        # Log activity
        log_activity(
            user_id=current_user.id,
            action='vps_bandwidth_quota_update',
            resource_type='vps',
            resource_id=str(vps_id),
            details={
                'container_name': container_name,
                'quota_gb': quota_gb,
                'reset_usage': reset_usage
            }
        )

        # Send notification
        create_notification(
            user_id=vps['user_id'],
            title='Bandwidth Quota Updated',
            message=f'Bandwidth quota for VPS {vps["hostname"]} has been updated to {format_bandwidth_quota(quota_gb)}.',
            type='success'
        )

        return jsonify({
            'success': True,
            'message': 'Bandwidth quota updated successfully',
            'quota': {
                'quota_gb': quota_gb,
                'reset_usage': reset_usage
            }
        })

    except Exception as e:
        logger.error(f"Bandwidth quota update error for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': 'Internal server error'}), 500

@app.route('/vps/<int:vps_id>/suspended')
@login_required
def vps_suspended_page(vps_id):
    vps = get_vps_by_id(vps_id)

    if not vps:
        abort(404)

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        flash('VPS not found or access denied', 'danger')
        return redirect(url_for('vps_list'))

    # If VPS is not suspended, redirect to detail page
    if not is_vps_suspended(vps):
        return redirect(url_for('vps_detail', vps_id=vps_id))

    return render_template(
        "vps_suspended.html",
        vps=vps,
        panel_name=get_setting('site_name', 'HVM PANEL')
    )

@app.route('/vps/<int:vps_id>/installing')
@login_required
def vps_installing(vps_id):
    """VPS installation progress page"""
    vps = get_vps_by_id(vps_id)

    if not vps:
        abort(404)

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        flash('VPS not found or access denied', 'danger')
        return redirect(url_for('vps_list'))

    # If VPS is not installing, redirect to detail page
    if vps.get('status') != 'installing':
        return redirect(url_for('vps_detail', vps_id=vps_id))

    # Get installation progress from metadata
    metadata = vps.get('metadata', {})
    if isinstance(metadata, str):
        import json
        try:
            metadata = json.loads(metadata)
        except:
            metadata = {}

    progress = metadata.get('installation_progress', 0)
    message = metadata.get('installation_message', 'Starting installation...')
    started_at = metadata.get('installation_started')

    return render_template(
        "vps_installing.html",
        vps=vps,
        progress=progress,
        message=message,
        started_at=started_at,
        vps_type=(metadata.get('vps_type') or _vps_kind(vps) or 'lxc'),
        panel_name=get_setting('site_name', 'HVM PANEL')
    )

@app.route('/vps/<int:vps_id>/installation-progress')
@login_required
def vps_installation_progress(vps_id):
    """API endpoint for real-time installation progress updates"""
    vps = get_vps_by_id(vps_id)

    if not vps:
        return jsonify({'error': 'VPS not found'}), 404

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        return jsonify({'error': 'Access denied'}), 403

    # Get installation progress from metadata
    metadata = vps.get('metadata', {})
    if isinstance(metadata, str):
        import json
        try:
            metadata = json.loads(metadata)
        except:
            metadata = {}

    progress = metadata.get('installation_progress', 0)
    message = metadata.get('installation_message', 'Starting installation...')
    status = vps.get('status', 'unknown')

    return jsonify({
        'success': True,
        'progress': progress,
        'message': message,
        'status': status,
        'completed': progress >= 100 or status != 'installing'
    })

@app.route('/vps/<int:vps_id>/migrating')
@login_required
def vps_migrating_page(vps_id):
    """VPS migration progress page"""
    vps = get_vps_by_id(vps_id)

    if not vps:
        abort(404)

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        flash('VPS not found or access denied', 'danger')
        return redirect(url_for('vps_list'))

    # If VPS is not transferring, redirect to detail page
    if vps.get('status') != 'transferring':
        return redirect(url_for('vps_detail', vps_id=vps_id))

    # Get migration progress from metadata
    metadata = vps.get('metadata', {})
    if isinstance(metadata, str):
        import json
        try:
            metadata = json.loads(metadata)
        except:
            metadata = {}

    progress = metadata.get('migration_progress', 0)
    message = metadata.get('migration_message', 'Starting migration...')
    migrated_from = metadata.get('migrated_from_node')
    migrated_to = metadata.get('migrated_to_node')

    # Get node names
    source_node_name = None
    target_node_name = None
    if migrated_from:
        source_node = get_node(migrated_from)
        if source_node:
            source_node_name = source_node['name']
    if migrated_to:
        target_node = get_node(migrated_to)
        if target_node:
            target_node_name = target_node['name']

    return render_template(
        "vps_migrating.html",
        vps=vps,
        progress=progress,
        message=message,
        source_node_name=source_node_name,
        target_node_name=target_node_name,
        panel_name=get_setting('site_name', 'HVM PANEL')
    )

@app.route('/vps/<int:vps_id>/migration-progress')
@login_required
def vps_migration_progress_api(vps_id):
    """API endpoint for real-time migration progress updates"""
    vps = get_vps_by_id(vps_id)

    if not vps:
        return jsonify({'error': 'VPS not found'}), 404

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        return jsonify({'error': 'Access denied'}), 403

    # Get migration progress from metadata
    metadata = vps.get('metadata', {})
    if isinstance(metadata, str):
        import json
        try:
            metadata = json.loads(metadata)
        except:
            metadata = {}

    progress = metadata.get('migration_progress', 0)
    message = metadata.get('migration_message', 'Starting migration...')
    status = vps.get('status', 'unknown')

    return jsonify({
        'progress': progress,
        'message': message,
        'status': status,
        'completed': progress >= 100 or status != 'transferring'
    })

@app.route('/vps/<int:vps_id>/installation-progress')
@login_required
def vps_installation_progress_api(vps_id):
    """API endpoint to get VPS installation progress"""
    vps = get_vps_by_id(vps_id)

    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    # Check access permissions
    shared_with = vps.get('shared_with', []) or []
    allowed = (
        vps['user_id'] == current_user.id
        or str(current_user.id) in [str(uid) for uid in shared_with]
        or current_user.is_admin
    )

    if not allowed:
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    # Parse metadata
    metadata = vps.get('metadata', {})
    if isinstance(metadata, str):
        import json
        try:
            metadata = json.loads(metadata)
        except:
            metadata = {}

    status   = vps.get('status', 'unknown')
    progress = metadata.get('installation_progress', 0)
    message  = metadata.get('installation_message', 'Starting installation...')

    # vps_type — DB column থেকে নাও, fallback metadata, fallback 'lxc'
    vps_type = metadata.get('vps_type') or vps.get('vps_type') or 'lxc'

    # failed হলে progress -1 আসতে পারে — frontend এ 0 দেখাও
    if progress < 0:
        progress = 0

    return jsonify({
        'success':   True,
        'status':    status,
        'progress':  progress,
        'message':   message,
        'vps_type':  vps_type,
        'completed': status == 'running',
        'failed':    status == 'failed',
        'bios_enabled': bool(metadata.get('bios_enabled') or metadata.get('hw_profile')),
        'hw_profile':   metadata.get('hw_profile'),
    })

@app.route('/vps/<int:vps_id>/expiration')
@login_required
@vps_owner_or_admin_required
def vps_expiration_info(vps_id):
    """Get VPS expiration information for users"""
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    expires_info = {
        'vps_id': vps_id,
        'container_name': vps['container_name'],
        'hostname': vps['hostname'],
        'auto_suspend_enabled': bool(vps.get('auto_suspend_enabled', 0)),
        'expiration_days': vps.get('expiration_days', 0),
        'expires_at': vps.get('expires_at'),
        'last_renewed_at': vps.get('last_renewed_at'),
        'renewal_count': vps.get('renewal_count', 0),
        'is_expired': False,
        'days_remaining': None,
        'hours_remaining': None
    }

    if vps.get('expires_at'):
        expires_dt = datetime.fromisoformat(vps['expires_at'])
        now = datetime.now()
        time_diff = expires_dt - now

        expires_info['is_expired'] = expires_dt < now
        expires_info['days_remaining'] = time_diff.days if not expires_info['is_expired'] else 0
        expires_info['hours_remaining'] = int(time_diff.total_seconds() / 3600) if not expires_info['is_expired'] else 0
        expires_info['expires_at_formatted'] = expires_dt.strftime("%Y-%m-%d %H:%M")

    return jsonify({'success': True, 'data': expires_info})

# ============================================================================
# Port Forwarding Routes
# ============================================================================
@app.route('/ports')
@login_required
def ports_list():
    allocated = get_user_allocation(current_user.id)
    used = get_user_used_ports(current_user.id)
    forwards = get_user_forwards(current_user.id)
    vps_list = get_vps_for_user(current_user.id)
    all_vps = get_all_vps() if current_user.is_admin else []

    for forward in forwards:
        vps = get_vps_by_container(forward['vps_container'])
        if vps:
            forward['display_ip'] = get_vps_display_ip(vps) or YOUR_SERVER_IP
        else:
            forward['display_ip'] = YOUR_SERVER_IP

    return render_template('ports.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          allocated=allocated,
                          used=used,
                          available=allocated - used,
                          forwards=forwards,
                          vps_list=vps_list,
                          all_vps=all_vps,
                          YOUR_SERVER_IP=YOUR_SERVER_IP,
                          socketio_available=SOCKETIO_AVAILABLE)

@app.route('/ports/add', methods=['POST'])
@login_required
def ports_add():
    data = request.get_json()
    vps_id = data.get('vps_id')
    vps_port = data.get('vps_port')
    protocol = data.get('protocol', 'tcp,udp')
    description = data.get('description', '')

    if not vps_id or not vps_port:
        return jsonify({'success': False, 'error': 'Missing parameters'}), 400

    try:
        vps_port = int(vps_port)
        if vps_port < 1 or vps_port > 65535:
            raise ValueError
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid port number'}), 400

    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    # Allow VPS owner or admin
    if vps['user_id'] != current_user.id and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'Access denied'}), 403

    if is_vps_suspended(vps) and not current_user.is_admin:
        return jsonify({'success': False, 'error': 'VPS is suspended'}), 403

    # Use VPS owner's account for port allocation (even if admin is creating it)
    owner_id = vps['user_id']
    allocated = get_user_allocation(owner_id)
    used = get_user_used_ports(owner_id)

    if used >= allocated:
        return jsonify({'success': False, 'error': f'Port quota exceeded for VPS owner (used {used}/{allocated})'}), 400

    # Create port forward under VPS owner's account
    host_port = run_sync(create_port_forward(owner_id, vps['container_name'], vps_port, vps['node_id'], protocol, description))

    if host_port:
        display_ip = get_vps_display_ip(vps) or YOUR_SERVER_IP

        # Log who actually created it
        if current_user.is_admin and current_user.id != owner_id:
            log_activity(current_user.id, 'admin_create_port_forward', 'port', str(host_port),
                        {'vps_id': vps_id, 'owner_id': owner_id, 'vps_port': vps_port, 'host_port': host_port})

        return jsonify({
            'success': True,
            'host_port': host_port,
            'message': f'Port {vps_port} forwarded to {display_ip}:{host_port}',
            'display_ip': display_ip
        })
    else:
        return jsonify({'success': False, 'error': 'Could not assign host port'}), 500

@app.route('/admin/ports/bulk', methods=['POST'])
@login_required
@admin_required
def admin_ports_bulk():
    """Admin: forward a whole range of ports (e.g. Minecraft 25565-25575) in one go."""
    data = request.get_json(silent=True) or {}
    try:
        vps_id = int(data.get('vps_id'))
        start = int(data.get('start_port'))
        end = int(data.get('end_port') or start)
        host_start = data.get('host_start')
        host_start = int(host_start) if str(host_start or '').strip() else start
    except (TypeError, ValueError):
        return jsonify({'success': False, 'error': 'Invalid numbers'}), 400
    protocol = data.get('protocol', 'tcp,udp')
    if protocol not in ('tcp', 'udp', 'tcp,udp'):
        return jsonify({'success': False, 'error': 'Invalid protocol'}), 400
    description = (data.get('description') or 'Bulk')[:100]
    if not (1 <= start <= end <= 65535) or not (1 <= host_start <= 65535):
        return jsonify({'success': False, 'error': 'Invalid port range'}), 400
    count = end - start + 1
    if count > 500:
        return jsonify({'success': False, 'error': 'Maximum 500 ports at once'}), 400
    if host_start + count - 1 > 65535:
        return jsonify({'success': False, 'error': 'Host port range goes past 65535'}), 400
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    async def _run():
        created, skipped = [], []
        with get_db() as conn:
            used = set(r[0] for r in conn.execute('SELECT host_port FROM port_forwards').fetchall())
        for i in range(count):
            vp, hp = start + i, host_start + i
            if hp in used or not _host_port_free(hp):
                skipped.append({'port': vp, 'host_port': hp, 'reason': 'host port in use'})
                continue
            try:
                got = await create_port_forward(vps['user_id'], vps['container_name'], vp,
                                                vps['node_id'], protocol, description, host_port=hp)
            except Exception as e:
                got = None
                logger.warning(f"bulk port {vp}->{hp} failed: {e}")
            if got:
                used.add(got)
                created.append({'port': vp, 'host_port': got})
            else:
                skipped.append({'port': vp, 'host_port': hp, 'reason': 'failed'})
        return created, skipped

    created, skipped = run_sync(_run())
    log_activity(current_user.id, 'admin_bulk_port_forward', 'vps', str(vps_id),
                 {'range': f'{start}-{end}', 'host_start': host_start,
                  'created': len(created), 'skipped': len(skipped)})
    return jsonify({'success': bool(created), 'created': len(created), 'skipped': skipped[:50],
                    'skipped_count': len(skipped),
                    'message': f'{len(created)} port(s) forwarded, {len(skipped)} skipped'})


@app.route('/ports/remove/<int:forward_id>', methods=['POST'])
@login_required
def ports_remove(forward_id):
    success, user_id = run_sync(remove_port_forward(forward_id))

    # Allow if user owns the forward OR if current user is admin
    if success and (user_id == current_user.id or current_user.is_admin):
        # Log if admin removed someone else's forward
        if current_user.is_admin and user_id != current_user.id:
            log_activity(current_user.id, 'admin_remove_port_forward', 'port', str(forward_id),
                        {'owner_id': user_id})
        return jsonify({'success': True})
    else:
        return jsonify({'success': False, 'error': 'Forward not found or access denied'}), 404

@app.route('/ports/hit/<int:host_port>', methods=['POST'])
def port_hit(host_port):
    run_sync(update_port_forward_hit(host_port))
    return jsonify({'success': True})

# ============================================================================
# Admin Routes
# ============================================================================
@app.route('/admin')
@login_required
@admin_required
def admin_dashboard():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT COUNT(*) FROM users')
        total_users = cur.fetchone()[0]

        cur.execute('SELECT COUNT(*) FROM vps')
        total_vps = cur.fetchone()[0]

        cur.execute('SELECT COUNT(*) FROM vps WHERE status = "running"')
        running_vps = cur.fetchone()[0]

        cur.execute('SELECT COUNT(*) FROM vps WHERE suspended = 1')
        suspended_vps = cur.fetchone()[0]

        cur.execute('SELECT COUNT(*) FROM nodes')
        total_nodes = cur.fetchone()[0]

        cur.execute('SELECT SUM(allocated_ports) FROM port_allocations')
        total_ports = cur.fetchone()[0] or 0

        cur.execute('SELECT COUNT(*) FROM port_forwards')
        used_ports = cur.fetchone()[0] or 0

        cur.execute('''SELECT a.*, u.username FROM activity_logs a
                       LEFT JOIN users u ON a.user_id = u.id
                       ORDER BY a.created_at DESC LIMIT 20''')
        recent_activity = [dict(row) for row in cur.fetchall()]

    # Fast load: live node / host stats come from /admin/dashboard/live (AJAX)
    node_status = []
    online_nodes = 0
    for node in get_nodes():
        if node.get('status') == 'online':
            online_nodes += 1
        node_status.append({
            'id': node['id'],
            'name': node['name'],
            'location': node['location'],
            'status': node.get('status') or 'unknown',
            'online': node.get('status') == 'online',
            'vps_count': get_current_vps_count(node['id']),
            'total_vps': node['total_vps'],
            'is_local': node['is_local'],
            'node_type': node.get('node_type') or 'lxd',
            'stats': {}
        })
    host_stats = None

    return render_template('admin/dashboard.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          total_users=total_users,
                          total_vps=total_vps,
                          running_vps=running_vps,
                          suspended_vps=suspended_vps,
                          total_nodes=total_nodes,
                          online_nodes=online_nodes,  # Use dynamically counted value
                          total_ports=total_ports,
                          used_ports=used_ports,
                          node_status=node_status,
                          recent_activity=recent_activity,
                          host_stats=host_stats,
                          main_node_id=next((n['id'] for n in get_nodes() if n.get('is_local')), None),
                          socketio_available=SOCKETIO_AVAILABLE)

def _parallel_map(fn, items, workers=8):
    """Run fn over items in threads; results in the same order."""
    import concurrent.futures
    if not items:
        return []
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, len(items))) as ex:
        return list(ex.map(fn, items))


@app.route('/admin/dashboard/live')
@login_required
@admin_required
def admin_dashboard_live():
    """Live node + host stats for the admin dashboard (all nodes checked in parallel)."""
    def check(node):
        try:
            st = run_sync(asyncio.wait_for(get_node_status(node['id']), timeout=12))
        except Exception as e:
            st = {'status': 'Timeout' if isinstance(e, asyncio.TimeoutError) else 'Error', 'online': False}
        stats = st.get('stats') or {}
        return {'id': node['id'], 'online': bool(st.get('online')), 'status': st.get('status'),
                'cpu': stats.get('cpu'), 'ram': (stats.get('ram') or {}).get('percent'),
                'disk': (stats.get('disk') or {}).get('percent'), 'uptime': stats.get('uptime'),
                'vps_count': get_current_vps_count(node['id'])}
    nodes = get_nodes()
    results = _parallel_map(check, nodes)
    try:
        local = next((n for n in nodes if n.get('is_local')), None)
        host = run_sync(get_host_stats(local['id'])) if local else None
    except Exception:
        host = None
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT COUNT(*) FROM vps WHERE status = "running"')
        running = cur.fetchone()[0]
    return jsonify({'success': True, 'nodes': results, 'host': host,
                    'online_nodes': sum(1 for r in results if r['online']),
                    'total_nodes': len(results), 'running_vps': running})


@app.route('/admin/users')
@login_required
@admin_required
def admin_users():
    search_query = request.args.get('search', '')
    page = int(request.args.get('page', 1))
    per_page = 20
    offset = (page - 1) * per_page

    with get_db() as conn:
        cur = conn.cursor()
        if search_query:
            cur.execute('''SELECT u.*,
                           (SELECT COUNT(*) FROM vps WHERE user_id = u.id) as vps_count,
                           (SELECT allocated_ports FROM port_allocations WHERE user_id = u.id) as port_quota,
                           (SELECT used_ports FROM port_allocations WHERE user_id = u.id) as used_ports
                           FROM users u
                           WHERE u.username LIKE ? OR u.email LIKE ?
                           ORDER BY u.id
                           LIMIT ? OFFSET ?''',
                       (f'%{search_query}%', f'%{search_query}%', per_page, offset))
        else:
            cur.execute('''SELECT u.*,
                           (SELECT COUNT(*) FROM vps WHERE user_id = u.id) as vps_count,
                           (SELECT allocated_ports FROM port_allocations WHERE user_id = u.id) as port_quota,
                           (SELECT used_ports FROM port_allocations WHERE user_id = u.id) as used_ports
                           FROM users u
                           ORDER BY u.id
                           LIMIT ? OFFSET ?''',
                       (per_page, offset))
        users = [dict(row) for row in cur.fetchall()]

        if search_query:
            cur.execute('SELECT COUNT(*) FROM users WHERE username LIKE ? OR email LIKE ?',
                       (f'%{search_query}%', f'%{search_query}%'))
        else:
            cur.execute('SELECT COUNT(*) FROM users')
        total_users = cur.fetchone()[0]

    return render_template('admin/users.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          users=users,
                          search_query=search_query,
                          page=page,
                          total_pages=(total_users + per_page - 1) // per_page)

@app.route('/admin/users/<int:user_id>')
@login_required
@admin_required
def admin_user_detail(user_id):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM users WHERE id = ?', (user_id,))
        user = dict(cur.fetchone())

        cur.execute('SELECT * FROM vps WHERE user_id = ? ORDER BY created_at DESC', (user_id,))
        vps_list = []
        for row in cur.fetchall():
            vps = dict(row)
            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except:
                vps['shared_with'] = []
            vps_list.append(vps)

        cur.execute('SELECT * FROM port_allocations WHERE user_id = ?', (user_id,))
        port_alloc = cur.fetchone()
        allocated_ports = port_alloc[1] if port_alloc else 0
        used_ports = port_alloc[2] if port_alloc else 0

        cur.execute('SELECT * FROM port_forwards WHERE user_id = ? ORDER BY created_at DESC', (user_id,))
        forwards = [dict(row) for row in cur.fetchall()]

        cur.execute('SELECT * FROM activity_logs WHERE user_id = ? ORDER BY created_at DESC LIMIT 50', (user_id,))
        activities = [dict(row) for row in cur.fetchall()]

    return render_template('admin/user_detail.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          user=user,
                          vps_list=vps_list,
                          allocated_ports=allocated_ports,
                          used_ports=used_ports,
                          forwards=forwards,
                          activities=activities)

@app.route('/admin/users/create', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_users_create():
    # GET - Render the create user form
    if request.method == 'GET':
        return render_template('admin/users_create.html',
                              panel_name=get_setting('site_name', 'HVM PANEL'))

    # POST - Process the form submission
    data = request.get_json() or request.form.to_dict()

    username = (data.get("username") or "").strip()
    email = (data.get("email") or "").strip()
    password = data.get("password") or ""
    is_admin = bool(data.get("is_admin", False))
    port_quota = int(data.get("port_quota", 10))

    if not username or not email or not password:
        return jsonify({"success": False, "error": "username, email and password are required"}), 400

    if len(password) < 8:
        return jsonify({"success": False, "error": "Password must be at least 8 characters"}), 400

    if len(username) < 3 or len(username) > 32:
        return jsonify({"success": False, "error": "Username must be 3–32 characters"}), 400

    if "@" not in email or "." not in email.split("@")[-1]:
        return jsonify({"success": False, "error": "Invalid email format"}), 400

    if port_quota < 0:
        return jsonify({"success": False, "error": "Port quota cannot be negative"}), 400

    now = datetime.now().isoformat()

    with get_db() as conn:
        cur = conn.cursor()

        cur.execute(
            "SELECT id FROM users WHERE username = ? OR email = ?",
            (username, email)
        )
        if cur.fetchone():
            return jsonify({"success": False, "error": "Username or email already exists"}), 409

        password_hash = generate_password_hash(password)

        try:
            cur.execute("""
                INSERT INTO users (
                    username, email, password_hash, is_admin, created_at, last_active
                ) VALUES (?, ?, ?, ?, ?, ?)
            """, (
                username,
                email,
                password_hash,
                1 if is_admin else 0,
                now,
                now
            ))

            user_id = cur.lastrowid

            if port_quota > 0:
                cur.execute("""
                    INSERT OR REPLACE INTO port_allocations
                    (user_id, allocated_ports, used_ports, updated_at)
                    VALUES (?, ?, 0, ?)
                """, (user_id, port_quota, now))

            conn.commit()

        except Exception as e:
            conn.rollback()
            return jsonify({
                "success": False,
                "error": "Database error while creating user"
            }), 500

    try:
        log_activity(
            current_user.id,
            'create_user',
            'user',
            str(user_id),
            {"username": username, "is_admin": is_admin}
        )

        create_notification(
            user_id=user_id,
            type='info',
            title='Welcome!',
            message='Your account has been created by an administrator. Welcome aboard!'
        )
    except Exception:
        pass

    return jsonify({
        "success": True,
        "message": "User created successfully",
        "user_id": user_id
    }), 201

@app.route('/admin/users/<int:user_id>/edit', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_user_edit(user_id):
    logger.info(f"admin_user_edit called: user_id={user_id}, method={request.method}, is_json={request.is_json}")

    try:
        # Get user data
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE id = ?', (user_id,))
            user_row = cur.fetchone()

            if not user_row:
                logger.warning(f"User {user_id} not found")
                if request.method == 'GET':
                    flash('User not found', 'danger')
                    return redirect(url_for('admin_users'))
                return jsonify({'success': False, 'error': 'User not found'}), 404

            user = dict(user_row)

            # Get port allocation
            cur.execute('SELECT * FROM port_allocations WHERE user_id = ?', (user_id,))
            port_row = cur.fetchone()
            port_allocation = dict(port_row) if port_row else {'allocated_ports': 0, 'used_ports': 0}

            # Get VPS count
            cur.execute('SELECT COUNT(*) FROM vps WHERE user_id = ?', (user_id,))
            vps_count = cur.fetchone()[0]

        # GET - Render edit form
        if request.method == 'GET':
            logger.info(f"Rendering edit form for user {user_id}")
            return render_template('admin/users_edit.html',
                                  panel_name=get_setting('site_name', 'HVM PANEL'),
                                  user=user,
                                  port_allocation=port_allocation,
                                  vps_count=vps_count)

        # POST - Process form submission
        logger.info(f"Processing POST request for user {user_id}")
        data = request.get_json() or request.form.to_dict()
        logger.info(f"Received data: {data}")

        with get_db() as conn:
            cur = conn.cursor()

            if 'is_admin' in data:
                cur.execute('UPDATE users SET is_admin = ? WHERE id = ?', (1 if data['is_admin'] else 0, user_id))
                logger.info(f"Updated is_admin for user {user_id}")

            if 'port_quota' in data:
                quota = int(data['port_quota'])
                now = datetime.now().isoformat()
                cur.execute('''INSERT OR REPLACE INTO port_allocations (user_id, allocated_ports, used_ports, updated_at)
                               VALUES (?, ?, COALESCE((SELECT used_ports FROM port_allocations WHERE user_id = ?), 0), ?)''',
                            (user_id, quota, user_id, now))
                logger.info(f"Updated port quota for user {user_id}: {quota}")

            conn.commit()

        log_activity(current_user.id, 'edit_user', 'user', str(user_id), data)
        create_notification(user_id, 'info', 'Account Updated', 'Your account has been updated by an administrator.')

        logger.info(f"Successfully updated user {user_id}")
        return jsonify({'success': True})

    except Exception as e:
        logger.error(f"Error in admin_user_edit for user {user_id}: {e}", exc_info=True)
        if request.method == 'GET':
            flash(f'Error: {str(e)}', 'danger')
            return redirect(url_for('admin_users'))
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/users/<int:user_id>/delete', methods=['POST'])
@login_required
@admin_required
def admin_user_delete(user_id):
    if user_id == current_user.id:
        return jsonify({'success': False, 'error': 'Cannot delete yourself'}), 400

    vps_list = get_vps_for_user(user_id)
    for vps in vps_list:
        try:
            run_sync(execute_lxc(vps['container_name'], f"delete {vps['container_name']} --force", node_id=vps['node_id']))
        except:
            pass

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('DELETE FROM port_allocations WHERE user_id = ?', (user_id,))
        cur.execute('DELETE FROM port_forwards WHERE user_id = ?', (user_id,))
        cur.execute('DELETE FROM vps WHERE user_id = ?', (user_id,))
        cur.execute('DELETE FROM users WHERE id = ?', (user_id,))
        conn.commit()

    log_activity(current_user.id, 'delete_user', 'user', str(user_id))
    return jsonify({'success': True})

def get_all_users():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id, username, email FROM users ORDER BY username')
        return [dict(row) for row in cur.fetchall()]

@app.route('/admin/vps')
@login_required
@admin_required
def admin_vps():
    """Admin VPS list with fast loading - stats loaded via AJAX"""
    search_query = request.args.get('search', '')
    node_id = request.args.get('node_id', type=int)
    status_filter = request.args.get('status', '')
    page = int(request.args.get('page', 1))
    per_page = 20
    offset = (page - 1) * per_page

    vps_list = []

    query = '''SELECT v.*, u.username, n.name as node_name
               FROM vps v
               JOIN users u ON v.user_id = u.id
               JOIN nodes n ON v.node_id = n.id'''

    params = []
    conditions = []

    if search_query:
        conditions.append('(v.container_name LIKE ? OR u.username LIKE ?)')
        params.extend([f'%{search_query}%', f'%{search_query}%'])

    if node_id:
        conditions.append('v.node_id = ?')
        params.append(node_id)

    if status_filter:
        conditions.append('v.status = ?')
        params.append(status_filter)

    if conditions:
        query += ' WHERE ' + ' AND '.join(conditions)

    query += ' ORDER BY v.created_at DESC LIMIT ? OFFSET ?'
    params.extend([per_page, offset])

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute(query, params)
        rows = cur.fetchall()

        for row in rows:
            vps = dict(row)

            try:
                vps['shared_with'] = json.loads(vps['shared_with']) if vps['shared_with'] else []
            except Exception:
                vps['shared_with'] = []

            # Convert suspended and whitelisted to boolean for consistency
            vps['suspended'] = bool(vps.get('suspended', 0))
            vps['whitelisted'] = bool(vps.get('whitelisted', 0))
            try:
                vps['vps_type'] = _vps_kind(vps)
            except Exception:
                vps['vps_type'] = 'lxc'

            # Fast loading: Use database status and set default live stats
            if is_vps_suspended(vps):
                vps['live_status'] = 'suspended'
            else:
                vps['live_status'] = vps.get('status', 'unknown').lower()

            # Set default values for live stats (will be updated via AJAX)
            vps['live_cpu'] = 0.0
            vps['live_ram'] = {'used': 0, 'total': 0, 'pct': 0.0}
            vps['live_disk'] = {'use_percent': '0%', 'pct': 0.0}

            vps_list.append(vps)

        count_query = '''
            SELECT COUNT(*)
            FROM vps v
            JOIN users u ON v.user_id = u.id
        '''

        count_params = params[:-2]

        if conditions:
            count_query += ' WHERE ' + ' AND '.join(conditions)

        cur.execute(count_query, count_params)
        total_vps = cur.fetchone()[0]

    nodes = get_nodes()

    return render_template(
        'admin/vps.html',
        panel_name=get_setting('site_name', 'HVM PANEL'),
        vps_list=vps_list,
        search_query=search_query,
        node_id=node_id,
        status_filter=status_filter,
        nodes=nodes,
        page=page,
        total_pages=(total_vps + per_page - 1) // per_page,
        socketio_available=SOCKETIO_AVAILABLE
    )

@app.route('/admin/vps/expiring')
@login_required
@admin_required
def admin_vps_expiring():
    """List all VPS that are expiring soon or already expired"""
    days_ahead = int(request.args.get('days', 7))  # Default: show VPS expiring in next 7 days

    # If it's an AJAX request, return JSON
    if request.headers.get('X-Requested-With') == 'XMLHttpRequest':
        with get_db() as conn:
            cur = conn.cursor()
            now = datetime.now().isoformat()
            future_date = (datetime.now() + timedelta(days=days_ahead)).isoformat()

            # Get expiring VPS
            cur.execute('''SELECT v.*, u.username, u.email, n.name as node_name
                          FROM vps v
                          JOIN users u ON v.user_id = u.id
                          JOIN nodes n ON v.node_id = n.id
                          WHERE v.auto_suspend_enabled = 1
                          AND v.expires_at IS NOT NULL
                          AND v.expires_at <= ?
                          ORDER BY v.expires_at ASC''', (future_date,))

            vps_list = []
            for row in cur.fetchall():
                vps = dict(row)
                expires_dt = datetime.fromisoformat(vps['expires_at'])
                time_diff = expires_dt - datetime.now()

                vps['is_expired'] = expires_dt < datetime.now()
                vps['days_remaining'] = time_diff.days if not vps['is_expired'] else 0
                vps['hours_remaining'] = int(time_diff.total_seconds() / 3600) if not vps['is_expired'] else 0
                vps['expires_at_formatted'] = expires_dt.strftime("%Y-%m-%d %H:%M")
                vps['suspended'] = bool(vps.get('suspended', 0))

                vps_list.append(vps)

        return jsonify({
            'success': True,
            'data': vps_list,
            'count': len(vps_list),
            'days_ahead': days_ahead
        })

    # Regular page view
    with get_db() as conn:
        cur = conn.cursor()

        # Get statistics
        cur.execute('''SELECT COUNT(*) FROM vps
                      WHERE auto_suspend_enabled = 1
                      AND expires_at IS NOT NULL
                      AND expires_at < ?''', (datetime.now().isoformat(),))
        expired_count = cur.fetchone()[0]

        cur.execute('''SELECT COUNT(*) FROM vps
                      WHERE auto_suspend_enabled = 1
                      AND expires_at IS NOT NULL
                      AND expires_at >= ?
                      AND expires_at <= ?''',
                   (datetime.now().isoformat(),
                    (datetime.now() + timedelta(days=7)).isoformat()))
        expiring_soon_count = cur.fetchone()[0]

        cur.execute('''SELECT COUNT(*) FROM vps
                      WHERE auto_suspend_enabled = 1
                      AND expires_at IS NOT NULL''')
        total_with_expiration = cur.fetchone()[0]

    return render_template('admin/vps_expiring.html',
                         panel_name=get_setting('site_name', 'HVM PANEL'),
                         expired_count=expired_count,
                         expiring_soon_count=expiring_soon_count,
                         total_with_expiration=total_with_expiration,
                         days_ahead=days_ahead)

@app.route('/admin/vps/<int:vps_id>/delete', methods=['POST'])
@login_required
@admin_required
def admin_vps_delete(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    try:
        run_sync(execute_lxc(vps['container_name'], f"delete {vps['container_name']} --force", node_id=vps['node_id']))
    except:
        pass

    delete_vps(vps_id)
    log_activity(current_user.id, 'admin_delete_vps', 'vps', str(vps_id))
    return jsonify({'success': True})

@app.route('/admin/vps/<int:vps_id>/suspend', methods=['POST'])
@login_required
@admin_required
def admin_vps_suspend(vps_id):
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            logger.error(f"Suspend failed: VPS {vps_id} not found")
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        if is_vps_whitelisted(vps):
            logger.warning(f"Suspend failed: VPS {vps_id} is whitelisted")
            return jsonify({
                'success': False,
                'error': 'Whitelisted VPS cannot be suspended'
            }), 403

        data = request.get_json(silent=True) or {}
        reason = data.get('reason', 'Admin action')

        container = vps['container_name']

        logger.info(f"Suspending VPS {vps_id} ({container}): {reason}")

        # Stop the container
        try:
            run_sync(
                execute_lxc(
                    container,
                    f"stop {container} --force",
                    node_id=vps['node_id']
                )
            )
            logger.info(f"Container {container} stopped successfully")
        except Exception as e:
            logger.warning(f"Failed to stop container {container}: {e}")
            # Continue anyway - container might already be stopped

        history = vps.get('suspension_history', [])
        if not isinstance(history, list):
            history = []

        history.append({
            'time': datetime.now().isoformat(),
            'reason': reason,
            'by': current_user.username
        })

        # Update VPS with suspended flag - use integer 1, not boolean
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps
                          SET suspended = 1,
                              suspended_reason = ?,
                              suspension_history = ?,
                              updated_at = ?
                          WHERE id = ?''',
                       (reason, json.dumps(history), datetime.now().isoformat(), vps_id))
            conn.commit()
            logger.info(f"VPS {vps_id} suspended flag set in database (rows affected: {cur.rowcount})")

        # Verify the update
        updated_vps = get_vps_by_id(vps_id)
        logger.info(f"VPS {vps_id} suspended status after update: {updated_vps.get('suspended')} (type: {type(updated_vps.get('suspended'))})")

        log_activity(current_user.id, 'suspend_vps', 'vps', str(vps_id), {'reason': reason})

        create_notification(
            vps['user_id'],
            'warning',
            'VPS Suspended',
            f'{container} suspended: {reason}'
        )

        if socketio:
            socketio.emit('vps_suspended', {
                'vps_id': vps_id,
                'reason': reason
            }, room=f'vps_{vps_id}')
            socketio.emit('vps_status_change', {
                'vps_id': vps_id,
                'status': 'suspended'
            }, room=f'user_{vps["user_id"]}')

        return jsonify({'success': True, 'message': f'VPS {container} has been suspended'})

    except Exception as e:
        logger.error(f"Error suspending VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/unsuspend', methods=['POST'])
@login_required
@admin_required
def admin_vps_unsuspend(vps_id):
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            logger.error(f"Unsuspend failed: VPS {vps_id} not found")
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        logger.info(f"Unsuspending VPS {vps_id} ({vps['container_name']})")

        history = vps.get('suspension_history', [])
        if not isinstance(history, list):
            history = []

        history.append({
            'time': datetime.now().isoformat(),
            'reason': 'Unsuspended by admin',
            'by': current_user.username
        })

        # Update database directly with integer 0
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps
                          SET suspended = 0,
                              status = 'stopped',
                              suspended_reason = NULL,
                              suspension_history = ?,
                              updated_at = ?
                          WHERE id = ?''',
                       (json.dumps(history), datetime.now().isoformat(), vps_id))
            conn.commit()
            logger.info(f"VPS {vps_id} unsuspended in database (rows affected: {cur.rowcount})")

        # Verify the update
        updated_vps = get_vps_by_id(vps_id)
        logger.info(f"VPS {vps_id} suspended status after unsuspend: {updated_vps.get('suspended')} (type: {type(updated_vps.get('suspended'))})")

        log_activity(current_user.id, 'unsuspend_vps', 'vps', str(vps_id))

        create_notification(
            vps['user_id'],
            'success',
            'VPS Unsuspended',
            f'{vps["container_name"]} is now active.'
        )

        if socketio:
            socketio.emit('vps_unsuspended', {
                'vps_id': vps_id
            }, room=f'vps_{vps_id}')
            socketio.emit('vps_status_change', {
                'vps_id': vps_id,
                'status': 'stopped'
            }, room=f'user_{vps["user_id"]}')

        return jsonify({'success': True, 'message': f'VPS {vps["container_name"]} has been unsuspended'})

    except Exception as e:
        logger.error(f"Error unsuspending VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/renew', methods=['POST'])
@login_required
@admin_required
def admin_vps_renew(vps_id):
    """Renew VPS expiration date"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        data = request.get_json() or {}
        additional_days = int(data.get('days', vps.get('expiration_days', 30)))

        if additional_days <= 0:
            return jsonify({'success': False, 'error': 'Days must be greater than 0'}), 400

        now = datetime.now()

        # Calculate new expiration date
        if vps.get('expires_at'):
            # If already has expiration, extend from that date
            current_expires = datetime.fromisoformat(vps['expires_at'])
            # If already expired, start from now
            if current_expires < now:
                new_expires = now + timedelta(days=additional_days)
            else:
                new_expires = current_expires + timedelta(days=additional_days)
        else:
            # No previous expiration, start from now
            new_expires = now + timedelta(days=additional_days)

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps
                          SET expires_at = ?,
                              last_renewed_at = ?,
                              renewal_count = renewal_count + 1,
                              auto_suspend_enabled = 1,
                              expiration_days = ?,
                              updated_at = ?
                          WHERE id = ?''',
                       (new_expires.isoformat(), now.isoformat(), additional_days, now.isoformat(), vps_id))
            conn.commit()

        log_activity(current_user.id, 'renew_vps', 'vps', str(vps_id),
                    {'days': additional_days, 'new_expires': new_expires.isoformat()})

        create_notification(vps['user_id'], 'success', 'VPS Renewed',
                          f'Your VPS {vps["hostname"]} has been renewed for {additional_days} days. New expiration: {new_expires.strftime("%Y-%m-%d %H:%M")}')

        if socketio:
            socketio.emit('vps_renewed', {
                'vps_id': vps_id,
                'expires_at': new_expires.isoformat(),
                'days': additional_days
            }, room=f'user_{vps["user_id"]}')

        return jsonify({
            'success': True,
            'message': f'VPS renewed for {additional_days} days',
            'expires_at': new_expires.isoformat(),
            'expires_at_formatted': new_expires.strftime("%Y-%m-%d %H:%M")
        })

    except Exception as e:
        logger.error(f"Error renewing VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/expiration', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_vps_expiration(vps_id):
    """Get or update VPS expiration settings"""
    vps = get_vps_by_id(vps_id)
    if not vps:
        if request.method == 'GET' and not request.is_json:
            flash('VPS not found', 'danger')
            return redirect(url_for('admin_vps'))
        return jsonify({'success': False, 'error': 'VPS not found'}), 404

    if request.method == 'GET':
        # Get user info
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT username, email FROM users WHERE id = ?', (vps['user_id'],))
            user_row = cur.fetchone()
            user = dict(user_row) if user_row else {'username': 'Unknown', 'email': ''}

        expires_info = {
            'vps_id': vps_id,
            'auto_suspend_enabled': bool(vps.get('auto_suspend_enabled', 0)),
            'expiration_days': vps.get('expiration_days', 0),
            'expires_at': vps.get('expires_at'),
            'last_renewed_at': vps.get('last_renewed_at'),
            'renewal_count': vps.get('renewal_count', 0),
            'is_expired': False,
            'days_remaining': None,
            'hours_remaining': None
        }

        if vps.get('expires_at'):
            expires_dt = datetime.fromisoformat(vps['expires_at'])
            now = datetime.now()
            time_diff = expires_dt - now
            expires_info['is_expired'] = expires_dt < now
            expires_info['days_remaining'] = time_diff.days if not expires_info['is_expired'] else 0
            expires_info['hours_remaining'] = int(time_diff.total_seconds() / 3600) if not expires_info['is_expired'] else 0
            expires_info['expires_at_formatted'] = expires_dt.strftime("%Y-%m-%d %H:%M")

        # Check if JSON request (API call)
        if request.is_json or request.args.get('format') == 'json':
            return jsonify({'success': True, 'data': expires_info})

        # Render HTML page
        return render_template('admin/vps_expiration.html',
                              panel_name=get_setting('site_name', 'HVM PANEL'),
                              vps=vps,
                              user=user,
                              expires_info=expires_info)

    # POST - Update expiration settings
    try:
        data = request.get_json() or {}
        auto_suspend_enabled = bool(data.get('auto_suspend_enabled', False))
        expiration_days = int(data.get('expiration_days', 0))

        if expiration_days < 0:
            return jsonify({'success': False, 'error': 'Expiration days cannot be negative'}), 400

        now = datetime.now()
        expires_at = None

        if auto_suspend_enabled and expiration_days > 0:
            expires_at = (now + timedelta(days=expiration_days)).isoformat()

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps
                          SET auto_suspend_enabled = ?,
                              expiration_days = ?,
                              expires_at = ?,
                              updated_at = ?
                          WHERE id = ?''',
                       (1 if auto_suspend_enabled else 0, expiration_days, expires_at, now.isoformat(), vps_id))
            conn.commit()

        log_activity(current_user.id, 'update_vps_expiration', 'vps', str(vps_id),
                    {'auto_suspend_enabled': auto_suspend_enabled, 'expiration_days': expiration_days})

        return jsonify({
            'success': True,
            'message': 'Expiration settings updated',
            'expires_at': expires_at
        })

    except Exception as e:
        logger.error(f"Error updating VPS expiration {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/whitelist', methods=['POST'])
@login_required
@admin_required
def admin_vps_whitelist(vps_id):
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            logger.error(f"Whitelist failed: VPS {vps_id} not found")
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        data = request.get_json(silent=True) or {}
        whitelist = bool(data.get('whitelist', False))

        logger.info(f"Setting whitelist for VPS {vps_id} to {whitelist}")

        # Update database directly with integer value
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps
                          SET whitelisted = ?,
                              updated_at = ?
                          WHERE id = ?''',
                       (1 if whitelist else 0, datetime.now().isoformat(), vps_id))
            conn.commit()
            logger.info(f"VPS {vps_id} whitelisted flag set in database (rows affected: {cur.rowcount})")

        # Verify the update
        updated_vps = get_vps_by_id(vps_id)
        logger.info(f"VPS {vps_id} whitelisted status after update: {updated_vps.get('whitelisted')} (type: {type(updated_vps.get('whitelisted'))})")

        log_activity(
            current_user.id,
            'whitelist_vps',
            'vps',
            str(vps_id),
            {'whitelisted': whitelist}
        )

        action = "whitelisted" if whitelist else "removed from whitelist"
        create_notification(
            vps['user_id'],
            'info',
            'VPS Whitelist Updated',
            f'Your VPS {vps["container_name"]} has been {action}.'
        )

        return jsonify({'success': True, 'whitelisted': whitelist, 'message': f'VPS {action} successfully'})

    except Exception as e:
        logger.error(f"Error whitelisting VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/edit', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_vps_edit(vps_id):
    vps = get_vps_by_id(vps_id)
    if not vps:
        return "VPS not found", 404

    if request.method == 'GET':
        users = get_all_users()
        nodes = get_nodes()

        # Get current port forwards for this VPS
        forwards = get_user_forwards(vps['user_id'])
        vps_forwards = [f for f in forwards if f['vps_container'] == vps['container_name']]

        # Get current user's port allocation
        current_user_allocation = get_user_allocation(vps['user_id'])
        current_user_used = get_user_used_ports(vps['user_id'])

        return render_template(
            'admin/vps_edit.html',
            vps=vps,
            users=users,
            nodes=nodes,
            os_options=OS_OPTIONS,
            vps_kind=_vps_kind(vps),
            panel_name=get_setting('site_name', 'HVM PANEL'),
            vps_forwards=vps_forwards,
            current_user_allocation=current_user_allocation,
            current_user_used=current_user_used
        )

    data = request.form

    new_user_id = data.get('user_id')
    node_id = data.get('node_id')
    ram = data.get('ram')
    cpu = data.get('cpu')
    disk = data.get('disk')
    hostname = data.get('hostname')
    ip_address = data.get('ip_address')
    ip_alias = data.get('ip_alias')
    os_version = data.get('os_version')
    additional_ports = data.get('additional_ports', '0')
    bandwidth_quota_gb = int(data.get('bandwidth_quota_gb', 0))

    # Validate bandwidth quota
    if bandwidth_quota_gb < 0 or bandwidth_quota_gb > 10000:
        flash('Bandwidth quota must be between 0 and 10000 GB', 'danger')
        return redirect(request.url)

    if ram and (int(ram) < 1 or int(ram) > 128):
        flash('RAM must be between 1 and 128 GB', 'danger')
        return redirect(request.url)

    if cpu and (int(cpu) < 1 or int(cpu) > 64):
        flash('CPU must be between 1 and 64 cores', 'danger')
        return redirect(request.url)

    if disk and (int(disk) < 5 or int(disk) > 2000):
        flash('Disk must be between 5 and 2000 GB', 'danger')
        return redirect(request.url)

    was_running = vps['status'] == 'running' and not is_vps_suspended(vps)

    # KVM (shared kernel) checkbox: adds / removes /dev/kvm for LXC VPS
    _cur_type = _vps_kind(vps)
    kvm_change = None          # 'enable' / 'disable' / None
    if data.get('kvm_form') == '1' and _cur_type in ('lxc', 'kvm'):
        _want = data.get('kvm_enabled') in ('on', '1', 'true')
        if _want and _cur_type != 'kvm':
            kvm_change = 'enable'
        elif not _want and _cur_type == 'kvm':
            kvm_change = 'disable'

    if was_running and (ram or cpu or disk or ip_address or os_version or kvm_change or (node_id and node_id != str(vps['node_id']))):
        try:
            run_sync(execute_lxc(
                vps['container_name'],
                f"stop {vps['container_name']}",
                node_id=vps['node_id']
            ))
            update_vps(vps_id, status='stopped')
        except Exception as e:
            flash(f"Failed to stop VPS: {e}", "danger")
            return redirect(request.url)

    try:
        if ram:
            ram_mb = int(ram) * 1024
            run_sync(execute_lxc(
                vps['container_name'],
                f"config set {vps['container_name']} limits.memory {ram_mb}MB",
                node_id=vps['node_id']
            ))

        if cpu:
            run_sync(execute_lxc(
                vps['container_name'],
                f"config set {vps['container_name']} limits.cpu {int(cpu)}",
                node_id=vps['node_id']
            ))

        if disk:
            run_sync(execute_lxc(
                vps['container_name'],
                f"config device set {vps['container_name']} root size={int(disk)}GB",
                node_id=vps['node_id']
            ))

        if ip_address:
            # Handle IP address change with routed IP system
            old_ip = vps.get('ip_address')
            if old_ip != ip_address:
                run_sync(update_routed_ip(vps['container_name'], old_ip, ip_address, vps['node_id']))

        if kvm_change:
            _c, _n = vps['container_name'], vps['node_id']
            if kvm_change == 'enable':
                for _cmd in (f"config set {_c} security.privileged true",
                             f"config set {_c} security.nesting true"):
                    run_sync(execute_lxc(_c, _cmd, node_id=_n))
                try:
                    run_sync(execute_lxc(_c, f"config device remove {_c} kvm", node_id=_n))
                except Exception:
                    pass
                run_sync(execute_lxc(_c, f"config device add {_c} kvm unix-char path=/dev/kvm", node_id=_n))
            else:
                try:
                    run_sync(execute_lxc(_c, f"config device remove {_c} kvm", node_id=_n))
                except Exception:
                    pass
                for _cmd in (f"config set {_c} security.nesting false",
                             f"config set {_c} security.privileged false"):
                    try:
                        run_sync(execute_lxc(_c, _cmd, node_id=_n))
                    except Exception as _e:
                        logger.warning(f"KVM disable: {_e}")
            with get_db() as conn:
                conn.execute("""UPDATE vps SET metadata = json_set(COALESCE(metadata, '{}'), '$.vps_type', ?)
                                WHERE id = ?""", ('kvm' if kvm_change == 'enable' else 'lxc', vps_id))
                conn.commit()
            flash('KVM (/dev/kvm) ' + ('added to' if kvm_change == 'enable' else 'removed from') + ' this VPS', 'success')

        updates = {}
        old_user_id = vps['user_id']
        owner_changed = False

        if new_user_id and new_user_id != str(vps['user_id']):
            updates['user_id'] = int(new_user_id)
            owner_changed = True
            logger.info(f"Changing VPS {vps_id} owner from {vps['user_id']} to {new_user_id}")

        if node_id and node_id != str(vps['node_id']):
            updates['node_id'] = int(node_id)
            logger.info(f"Moving VPS {vps_id} from node {vps['node_id']} to {node_id}")

        if ram:
            updates['ram'] = f"{ram}GB"
        if cpu:
            updates['cpu'] = str(cpu)
        if disk:
            updates['storage'] = f"{disk}GB"
        if hostname:
            updates['hostname'] = hostname
            try:
                run_sync(execute_lxc(
                    vps['container_name'],
                    f"exec {vps['container_name']} -- hostnamectl set-hostname {hostname}",
                    node_id=vps['node_id']
                ))
            except:
                pass

        if ip_address:
            updates['ip_address'] = ip_address
        if ip_alias:
            updates['ip_alias'] = ip_alias
        if os_version:
            updates['os_version'] = os_version

        # Add bandwidth quota to updates
        if bandwidth_quota_gb != vps.get('bandwidth_quota_gb', 0):
            updates['bandwidth_quota_gb'] = bandwidth_quota_gb

        if updates:
            config_str = f"{updates.get('ram', vps['ram'])} RAM / {updates.get('cpu', vps['cpu'])} CPU / {updates.get('storage', vps['storage'])} Disk"

            # Add bandwidth quota to config string if it exists
            quota_gb = updates.get('bandwidth_quota_gb', vps.get('bandwidth_quota_gb', 0))
            if quota_gb > 0:
                config_str += f" / {format_bandwidth_quota(quota_gb)} Quota"

            updates['config'] = config_str
            updates['updated_at'] = datetime.now().isoformat()

            # Use direct SQL for critical updates
            with get_db() as conn:
                cur = conn.cursor()
                set_clauses = []
                values = []
                for key, value in updates.items():
                    set_clauses.append(f"{key} = ?")
                    values.append(value)
                values.append(vps_id)

                sql = f"UPDATE vps SET {', '.join(set_clauses)} WHERE id = ?"
                cur.execute(sql, values)
                conn.commit()
                logger.info(f"VPS {vps_id} updated in database (rows affected: {cur.rowcount})")
                logger.info(f"Updates applied: {updates}")

        # Handle ownership transfer
        if owner_changed:
            new_owner_id = int(new_user_id)

            # Transfer all port forwards to new owner
            with get_db() as conn:
                cur = conn.cursor()

                # Get all port forwards for this VPS
                cur.execute('''
                    SELECT id, vps_port FROM port_forwards
                    WHERE vps_container = ?
                ''', (vps['container_name'],))
                port_forwards = cur.fetchall()

                if port_forwards:
                    # Count ports to transfer
                    ports_to_transfer = len(port_forwards)

                    # Deallocate ports from old owner
                    deallocate_ports(old_user_id, ports_to_transfer)

                    # Allocate ports to new owner
                    allocate_ports(new_owner_id, ports_to_transfer)

                    # Update port forward ownership
                    cur.execute('''
                        UPDATE port_forwards
                        SET user_id = ?
                        WHERE vps_container = ?
                    ''', (new_owner_id, vps['container_name']))
                    conn.commit()

                    logger.info(f"Transferred {ports_to_transfer} port forwards from user {old_user_id} to {new_owner_id}")
                    flash(f"Transferred {ports_to_transfer} port forwards to new owner", "info")

            # Add additional ports if requested
            if additional_ports and int(additional_ports) > 0:
                allocate_ports(new_owner_id, int(additional_ports))
                logger.info(f"Allocated {additional_ports} additional ports to user {new_owner_id}")
                flash(f"Allocated {additional_ports} additional ports to new owner", "success")

            # Notify old owner
            create_notification(
                old_user_id,
                'warning',
                'VPS Ownership Transferred',
                f'VPS {vps["container_name"]} has been transferred to another user by an administrator.'
            )

            # Notify new owner
            create_notification(
                new_owner_id,
                'success',
                'VPS Transferred to You',
                f'VPS {vps["container_name"]} has been transferred to your account. All port forwards have been transferred as well.'
            )

        if was_running:
            run_sync(execute_lxc(
                vps['container_name'],
                f"start {vps['container_name']}",
                node_id=updates.get('node_id', vps['node_id'])
            ))
            run_sync(apply_internal_permissions(vps['container_name'], updates.get('node_id', vps['node_id'])))
            run_sync(recreate_port_forwards(vps['container_name']))

            # Apply bandwidth quota if it was updated
            if 'bandwidth_quota_gb' in updates:
                try:
                    final_quota_gb = updates.get('bandwidth_quota_gb', vps.get('bandwidth_quota_gb', 0))

                    run_sync(configure_bandwidth_quota(
                        vps['container_name'],
                        final_quota_gb,
                        updates.get('node_id', vps['node_id'])
                    ))
                    logger.info(f"Applied updated bandwidth quota to {vps['container_name']}")
                except Exception as e:
                    logger.error(f"Failed to apply bandwidth quota to {vps['container_name']} after edit: {e}")

            # Update status to running
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('UPDATE vps SET status = ? WHERE id = ?', ('running', vps_id))
                conn.commit()

        log_activity(current_user.id, 'edit_vps', 'vps', str(vps_id), updates)

        # Send notification to current owner
        target_user_id = updates.get('user_id', vps['user_id'])
        if not owner_changed:
            create_notification(
                target_user_id,
                'info',
                'VPS Updated',
                f'VPS {vps["container_name"]} has been updated by an administrator.'
            )

        flash("VPS updated successfully!", "success")
        return redirect(url_for('admin_vps'))

    except Exception as e:
        if was_running:
            try:
                run_sync(execute_lxc(
                    vps['container_name'],
                    f"start {vps['container_name']}",
                    node_id=vps['node_id']
                ))
            except:
                pass

        flash(str(e), "danger")
        return redirect(request.url)

@app.route('/admin/vps/<int:vps_id>/migrate', methods=['POST'])
@login_required
@admin_required
def admin_vps_migrate(vps_id):
    """Initiate live migration of VPS to another node"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        data = request.get_json()
        target_node_id = data.get('target_node_id')

        if not target_node_id:
            return jsonify({'success': False, 'error': 'Target node ID is required'}), 400

        target_node_id = int(target_node_id)
        source_node_id = vps['node_id']

        if source_node_id == target_node_id:
            return jsonify({'success': False, 'error': 'Source and target nodes are the same'}), 400

        # Check if target node exists
        target_node = get_node(target_node_id)
        if not target_node:
            return jsonify({'success': False, 'error': 'Target node not found'}), 404
        if is_proxmox_node(target_node) or is_proxmox_node(get_node(source_node_id)):
            return jsonify({'success': False, 'error': 'Migration to/from Proxmox nodes is not supported'}), 400
        if vps.get('status') in BUSY_STATUSES:
            return jsonify({'success': False, 'error': f"VPS is busy ({vps.get('status')})"}), 409

        # Check if target node has capacity
        if target_node['used_vps'] >= target_node['total_vps']:
            return jsonify({'success': False, 'error': 'Target node is at full capacity'}), 400

        container_name = vps['container_name']

        logger.info(f"Admin {current_user.username} initiating migration of VPS {vps_id} ({container_name}) from node {source_node_id} to node {target_node_id}")

        # Set VPS status to migrating
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET
                          status = 'migrating',
                          metadata = json_set(COALESCE(metadata, '{}'), '$.migration_started', ?)
                          WHERE id = ?''', (datetime.now().isoformat(), vps_id))
            conn.commit()

        # Start migration in background thread
        import threading
        def run_migration():
            import asyncio
            try:
                loop = asyncio.new_event_loop()
                asyncio.set_event_loop(loop)
                loop.run_until_complete(
                    live_migrate_vps(vps_id, source_node_id, target_node_id, container_name)
                )
                loop.close()
            except Exception as e:
                logger.error(f"Background migration thread error: {e}", exc_info=True)

        migration_thread = threading.Thread(target=run_migration, daemon=True)
        migration_thread.start()

        log_activity(current_user.id, 'migrate_vps', 'vps', str(vps_id),
                    {'source_node': source_node_id, 'target_node': target_node_id})

        return jsonify({
            'success': True,
            'message': f'Migration started for VPS {container_name}',
            'vps_id': vps_id,
            'status': 'migrating'
        })

    except Exception as e:
        logger.error(f"Error initiating migration for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/vps/<int:vps_id>/migration-progress', methods=['GET'])
@login_required
@admin_required
def admin_vps_migration_progress(vps_id):
    """Get VPS migration progress"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        # Get migration progress from metadata
        metadata = vps.get('metadata', {})
        if isinstance(metadata, str):
            import json
            try:
                metadata = json.loads(metadata)
            except:
                metadata = {}

        status = vps.get('status', 'unknown')
        progress = metadata.get('migration_progress', 0)
        message = metadata.get('migration_message', 'Preparing migration...')

        return jsonify({
            'success': True,
            'status': status,
            'progress': progress,
            'message': message,
            'completed': status != 'migrating'
        })

    except Exception as e:
        logger.error(f"Error getting migration progress for VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

# ============================================================================
# Proxmox admin routes
# ============================================================================
def _pve_node_payload(data):
    """Validate the Proxmox fields of the node form."""
    host = (data.get('pve_host') or '').strip()
    host = re.sub(r'^https?://', '', host).strip('/')
    port = data.get('pve_port') or PVE_DEFAULT_PORT
    if ':' in host and host.count(':') == 1:
        host, p = host.split(':', 1)
        if p.isdigit():
            port = p
    try:
        port = int(port)
        assert 1 <= port <= 65535
    except Exception:
        raise ValueError('Invalid Proxmox port')
    token_id = (data.get('pve_token_id') or '').strip()
    token_secret = (data.get('pve_token_secret') or '').strip()
    if not host:
        raise ValueError('Proxmox IP / hostname is required')
    if not re.match(r'^[^@\s]+@[^!\s]+![^\s]+$', token_id):
        raise ValueError('Token ID must look like root@pam!hvm')
    if not token_secret:
        raise ValueError('Token secret is required')
    return {
        'pve_host': host, 'pve_port': port, 'pve_token_id': token_id,
        'pve_token_secret': token_secret,
        'pve_node': (data.get('pve_node') or '').strip() or None,
        'pve_storage': (data.get('pve_storage') or '').strip() or None,
        'pve_bridge': (data.get('pve_bridge') or '').strip() or 'vmbr0',
        'pve_agent_url': (data.get('pve_agent_url') or '').strip().rstrip('/'),
        'agent_key': (data.get('pve_agent_key') or '').strip(),
        'verify_ssl': 1 if str(data.get('verify_ssl', '')).lower() in ('1', 'true', 'on', 'yes') else 0,
    }


@app.route('/admin/proxmox/test', methods=['POST'])
@login_required
@admin_required
def admin_proxmox_test():
    """Test a Proxmox connection before saving the node."""
    data = request.get_json(silent=True) or {}
    try:
        f = _pve_node_payload(data)
        api = ProxmoxAPI(f['pve_host'], f['pve_port'], f['pve_token_id'], f['pve_token_secret'],
                         verify_ssl=bool(f['verify_ssl']), timeout=10)
        ver = api.version() or {}
        members = api.nodes()
        nodes = [{'node': n.get('node'), 'status': n.get('status'),
                  'cpu': round(float(n.get('cpu') or 0) * 100, 1),
                  'maxcpu': n.get('maxcpu'),
                  'mem_gb': round(int(n.get('maxmem') or 0) / 1073741824, 1)} for n in members]
        storages, bridges = [], []
        pick = f['pve_node'] or next((n['node'] for n in nodes if n['status'] == 'online'), None)
        if pick:
            try:
                for s_ in api.get(f"/nodes/{pick}/storage", enabled=1) or []:
                    if 'images' in s_.get('content', '') or 'rootdir' in s_.get('content', ''):
                        storages.append(s_['storage'])
                for n_ in api.get(f"/nodes/{pick}/network") or []:
                    if n_.get('type') in ('bridge', 'OVSBridge'):
                        bridges.append(n_['iface'])
            except ProxmoxError:
                pass
        return jsonify({'success': True, 'version': ver.get('version'), 'release': ver.get('release'),
                        'nodes': nodes, 'storages': storages, 'bridges': bridges})
    except (ValueError, ProxmoxError) as e:
        return jsonify({'success': False, 'error': str(e)}), 400
    except Exception as e:
        logger.error(f"[PVE] test failed: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500


def _admin_pve_node_or_404(node_id):
    node = get_node(node_id)
    if not is_proxmox_node(node):
        return None, (jsonify({'success': False, 'error': 'Not a Proxmox node'}), 404)
    return node, None


@app.route('/admin/nodes/<int:node_id>/proxmox/options')
@login_required
@admin_required
def admin_proxmox_options(node_id):
    node, err = _admin_pve_node_or_404(node_id)
    if err:
        return err
    try:
        return jsonify({'success': True, **pve_create_options(node)})
    except ProxmoxError as e:
        return jsonify({'success': False, 'error': str(e)}), 502


@app.route('/admin/nodes/<int:node_id>/proxmox/guests')
@login_required
@admin_required
def admin_proxmox_guests(node_id):
    node, err = _admin_pve_node_or_404(node_id)
    if err:
        return err
    try:
        pnode, guests = pve_list_guests(node)
        return jsonify({'success': True, 'pve_node': pnode, 'guests': guests})
    except ProxmoxError as e:
        return jsonify({'success': False, 'error': str(e)}), 502


@app.route('/admin/nodes/<int:node_id>/proxmox/guest/<kind>/<int:vmid>/<action>', methods=['POST'])
@login_required
@admin_required
def admin_proxmox_guest_action(node_id, kind, vmid, action):
    node, err = _admin_pve_node_or_404(node_id)
    if err:
        return err
    if kind not in ('lxc', 'qemu') or action not in ('start', 'shutdown', 'stop', 'reboot'):
        return jsonify({'success': False, 'error': 'Invalid action'}), 400
    try:
        api = ProxmoxAPI.for_node(node, timeout=30)
        pnode = pve_node_name(node, api)
        upid = api.post(f"/nodes/{pnode}/{kind}/{vmid}/status/{action}")
        api.wait_task(pnode, upid, timeout=180)
        with get_db() as conn:
            new_status = 'running' if action in ('start', 'reboot') else 'stopped'
            conn.execute('UPDATE vps SET status = ? WHERE node_id = ? AND pve_vmid = ?',
                         (new_status, node_id, vmid))
            conn.commit()
        log_activity(current_user.id, f'pve_{action}', 'node', str(node_id), {'vmid': vmid, 'type': kind})
        return jsonify({'success': True})
    except ProxmoxError as e:
        return jsonify({'success': False, 'error': str(e)}), 502


@app.route('/admin/nodes/<int:node_id>/proxmox/import', methods=['POST'])
@login_required
@admin_required
def admin_proxmox_import(node_id):
    """Bring an existing Proxmox guest under panel management."""
    node, err = _admin_pve_node_or_404(node_id)
    if err:
        return err
    data = request.get_json(silent=True) or {}
    try:
        vmid = int(data.get('vmid'))
        kind = data.get('type')
        user_id = int(data.get('user_id'))
        assert kind in ('lxc', 'qemu')
    except Exception:
        return jsonify({'success': False, 'error': 'vmid, type and user_id are required'}), 400
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id FROM users WHERE id = ?', (user_id,))
        if not cur.fetchone():
            return jsonify({'success': False, 'error': 'User not found'}), 404
        cur.execute('SELECT id FROM vps WHERE node_id = ? AND pve_vmid = ?', (node_id, vmid))
        row = cur.fetchone()
        if row:
            return jsonify({'success': False, 'error': f'Already managed as VPS #{row["id"]}'}), 409
    try:
        api = ProxmoxAPI.for_node(node)
        pnode = pve_node_name(node, api)
        cfg = api.get(f"/nodes/{pnode}/{kind}/{vmid}/config") or {}
        st = api.get(f"/nodes/{pnode}/{kind}/{vmid}/status/current") or {}
    except ProxmoxError as e:
        return jsonify({'success': False, 'error': str(e)}), 502

    name = cfg.get('hostname') or cfg.get('name') or f"{kind}-{vmid}"
    base = re.sub(r'[^a-z0-9\-]', '', name.lower().replace('_', '-')) or f"pve-{vmid}"
    container_name = f"pve-{vmid}-{base}"[:60]
    cores = cfg.get('cores') or 1
    ram_gb = max(1, round(int(cfg.get('memory') or 1024) / 1024))
    disk_gb = max(1, round(int(st.get('maxdisk') or 0) / 1073741824))
    ip = None
    m = re.search(r'ip=([\d.]+)', cfg.get('net0', '') if kind == 'lxc' else cfg.get('ipconfig0', ''))
    if m:
        ip = m.group(1)
    ostype = cfg.get('ostype') or ('linux' if kind == 'qemu' else 'unknown')
    type_label = 'Proxmox LXC' if kind == 'lxc' else 'Proxmox KVM'
    vps_id = create_vps(
        user_id=user_id, node_id=node_id, container_name=container_name, hostname=name,
        ram=f"{ram_gb}GB", cpu=str(cores), storage=f"{disk_gb}GB",
        config=f"{ram_gb}GB RAM / {cores} CPU / {disk_gb}GB Disk / {type_label} (imported)",
        os_version=f"pve:{ostype}", ip_address=ip,
        status=pve_status_to_panel(st))
    update_vps(vps_id, pve_vmid=vmid, pve_type=kind)
    with get_db() as conn:
        conn.execute("UPDATE vps SET metadata = json_set(json_set(COALESCE(metadata,'{}'), '$.pve_node', ?), '$.vps_type', ?) WHERE id = ?",
                     (pnode, f"pve_{kind}", vps_id))
        conn.commit()
    log_activity(current_user.id, 'pve_import', 'vps', str(vps_id), {'vmid': vmid, 'type': kind})
    return jsonify({'success': True, 'vps_id': vps_id, 'container_name': container_name})


def admin_create_proxmox_vps(data, node):
    """POST /admin/vps/create for a Proxmox node."""
    try:
        user_id = int(data.get('user_id'))
        cores = int(data.get('cpu', 2))
        ram = int(data.get('ram', 2))
        disk = int(data.get('disk', 20))
    except Exception:
        return jsonify({'success': False, 'error': 'Invalid CPU / RAM / disk value'}), 400
    kind = data.get('pve_kind') or ('qemu' if data.get('vps_type') == 'kvm_vm' else 'lxc')
    if kind not in ('lxc', 'qemu'):
        return jsonify({'success': False, 'error': 'Invalid Proxmox guest type'}), 400
    if not (1 <= cores <= 128 and 1 <= ram <= 1024 and 1 <= disk <= 10000):
        return jsonify({'success': False, 'error': 'CPU / RAM / disk out of range'}), 400

    ostemplate = (data.get('pve_ostemplate') or '').strip()
    template_vmid = data.get('pve_template_vmid')
    if kind == 'lxc' and not ostemplate:
        return jsonify({'success': False, 'error': 'Select an LXC template'}), 400
    auto_image = None
    if kind == 'qemu':
        if isinstance(template_vmid, str) and template_vmid.startswith('auto:'):
            auto_image = template_vmid.split(':', 1)[1]
            template_vmid = None
        elif template_vmid in (None, '', 0):
            auto_image = 'ubuntu-22.04'            # nothing chosen: build an Ubuntu template automatically
            template_vmid = None
        else:
            try:
                template_vmid = int(template_vmid)
            except Exception:
                return jsonify({'success': False, 'error': 'Select a VM template'}), 400

    ip_cidr = (data.get('pve_ip_cidr') or data.get('ip_address') or '').strip()
    routed = None
    if data.get('routed_enabled'):
        try:
            _pub = str(ipaddress.IPv4Address((data.get('routed_public_ip') or '').strip()))
            _prov = data.get('routed_provider') if data.get('routed_provider') in ('aws', 'oracle', 'azure', 'direct') else 'aws'
            _sec = (data.get('routed_private_ip') or '').strip()
            _sec = str(ipaddress.IPv4Address(_sec)) if _sec else (_pub if _prov == 'direct' else str(ipaddress.IPv4Address(_sec)))
            routed = {'public_ip': _pub, 'private_ip': _sec, 'provider': _prov}
        except Exception:
            return jsonify({'success': False, 'error': 'Routed IPv4: enter a valid public IPv4 and the cloud private (secondary) IPv4'}), 400
    gateway = (data.get('pve_gateway') or '').strip()
    try:
        _pve_net_ip(ip_cidr, gateway)
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid IP/CIDR or gateway'}), 400

    hostname = (data.get('hostname') or '').strip().lower()
    hostname = re.sub(r'[^a-z0-9\-]', '', hostname.replace(' ', '-').replace('_', '-'))
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT COUNT(*) FROM vps WHERE user_id = ?', (user_id,))
        n = cur.fetchone()[0] + 1
    container_name = hostname or f"hvm-vps-{user_id}-{n}"
    if get_vps_by_container(container_name):
        container_name = f"{container_name}-{secrets.token_hex(2)}"
    password = (data.get('root_password') or '').strip() or generate_strong_vps_password()
    expiration_days = int(data.get('expiration_days', 0) or 0)
    type_label = 'Proxmox LXC' if kind == 'lxc' else 'Proxmox KVM'
    os_label = ostemplate.split('/')[-1].split(':')[-1] if kind == 'lxc' else (auto_image or f"template-{template_vmid}")

    vps_id = create_vps(
        user_id=user_id, node_id=node['id'], container_name=container_name,
        hostname=hostname or container_name, ram=f"{ram}GB", cpu=str(cores), storage=f"{disk}GB",
        config=f"{ram}GB RAM / {cores} CPU / {disk}GB Disk / {type_label}",
        os_version=(data.get('os_version') or f"pve:{os_label}"),
        ip_address=(ip_cidr.split('/')[0] if ip_cidr and ip_cidr.lower() != 'dhcp' else None),
        ip_alias=data.get('ip_alias'), expiration_days=expiration_days,
        auto_suspend_enabled=bool(data.get('auto_suspend_enabled', False)),
        bandwidth_quota_gb=int(data.get('bandwidth_quota_gb', 0) or 0),
        status='installing')
    with get_db() as conn:
        conn.execute("UPDATE vps SET metadata = json_set(json_set(COALESCE(metadata,'{}'), "
                     "'$.installation_started', ?), '$.vps_type', ?) WHERE id = ?",
                     (datetime.now().isoformat(), f"pve_{kind}", vps_id))
        if routed:
            conn.execute("UPDATE vps SET metadata = json_set(COALESCE(metadata,'{}'), '$.routed', json(?)), ip_address=? WHERE id=?",
                         (json.dumps(routed), routed['public_ip'], vps_id))
        conn.commit()

    opts = dict(kind=kind, hostname=hostname or container_name, cores=cores, memory_mb=ram * 1024,
                disk_gb=disk, storage=data.get('pve_storage'), bridge=data.get('pve_bridge'),
                vlan=data.get('pve_vlan'), ostemplate=ostemplate, template_vmid=template_vmid, auto_image=auto_image,
                template_storage=data.get('pve_template_storage') or 'local',
                ip_cidr=ip_cidr, gateway=gateway, password=password,
                swap_mb=int(data.get('pve_swap_mb', 512) or 512),
                start=bool(data.get('pve_start', True)))
    threading.Thread(target=pve_install_guest, args=(vps_id, node['id'], opts), daemon=True).start()

    log_activity(current_user.id, 'admin_create_vps', 'vps', str(vps_id),
                 {'user_id': user_id, 'container': container_name, 'vps_type': f'pve_{kind}'})
    create_notification(user_id, 'info', 'VPS Installation Started',
                        f'Your VPS {container_name} ({type_label}) is being created on Proxmox.')
    return jsonify({'success': True, 'vps_id': vps_id, 'container_name': container_name,
                    'status': 'installing', 'vps_type': f'pve_{kind}'})


@app.route('/admin/api/suggest-private-ip')
@login_required
def admin_suggest_private_ip():
    """Random, unused private IPv4 for a routed/AWS-style secondary IP (same /24 as the node NIC)."""
    if not current_user.is_admin:
        return jsonify({'success': False, 'error': 'Admin only'}), 403
    import random
    used = set()
    try:
        db = get_db()
        for r in db.execute("SELECT ip_address, metadata FROM vps").fetchall():
            d = dict(r)
            used.add((d.get('ip_address') or '').strip())
            m = d.get('metadata') or ''
            used.update(re.findall(r'\b\d{1,3}(?:\.\d{1,3}){3}\b', m if isinstance(m, str) else json.dumps(m)))
    except Exception as e:
        logger.warning(f"suggest-private-ip: db scan failed: {e}")
    cidr = (request.args.get('cidr') or '').strip()
    if cidr:   # guest IP inside a Proxmox bridge subnet (e.g. vmbr0 10.10.10.1/24)
        try:
            ifc = ipaddress.ip_interface(cidr)
            hosts = [h for h in ifc.network.hosts() if h != ifc.ip]
            random.shuffle(hosts)
            for h in hosts:
                if str(h) not in used and int(h) - int(ifc.network.network_address) > 1:
                    return jsonify({'success': True, 'ip': str(h), 'cidr': f"{h}/{ifc.network.prefixlen}",
                                    'gateway': str(ifc.ip)})
            return jsonify({'success': False, 'error': 'Bridge subnet is full'}), 500
        except Exception as e:
            return jsonify({'success': False, 'error': f'Bad bridge CIDR: {e}'}), 400
    prefix, host_ip = None, None
    try:
        node = get_node(request.args.get('node_id', type=int)) if request.args.get('node_id') else None
        if node and is_proxmox_node(node):
            out = node_shell(node, "ip -4 -o addr show scope global | awk '{print $4}' | head -1", 15, False)
            out = out[0] if isinstance(out, tuple) else out
        elif node:
            out = node_shell(node, "ip -4 -o addr show scope global | awk '{print $4}' | head -1", 15, False)
            out = out[0] if isinstance(out, tuple) else out
        else:
            out = subprocess.run("ip -4 -o addr show scope global | awk '{print $4}' | head -1",
                                 shell=True, capture_output=True, text=True, timeout=10).stdout
        host_ip = (out or '').strip().split('/')[0]
        if re.match(r'^\d+\.\d+\.\d+\.\d+$', host_ip):
            prefix = host_ip.rsplit('.', 1)[0]
    except Exception as e:
        logger.warning(f"suggest-private-ip: host lookup failed: {e}")
    if not prefix or prefix.startswith(('127.', '169.254.')):
        prefix = '10.0.0'
    for _ in range(300):
        ip = f"{prefix}.{random.randint(100, 250)}"
        if ip not in used and ip != host_ip:
            return jsonify({'success': True, 'ip': ip})
    return jsonify({'success': False, 'error': 'No free IP found'}), 500


@app.route('/admin/vps/create', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_vps_create():
    if request.method == 'GET':
        users = []
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT id, username, email FROM users ORDER BY username')
            users = [dict(row) for row in cur.fetchall()]

        nodes = get_nodes()

        for n in nodes:
            n.pop('pve_token_secret', None)
            n.pop('api_key', None)
        return render_template('admin/vps_create.html',
                               panel_name=get_setting('site_name', 'HVM PANEL'),
                               users=users,
                               nodes=nodes,
                               os_options=OS_OPTIONS,
                               os_icon_map=get_os_icon_map(),
                               preselect_node=request.args.get('node', ''))

    # ── POST: Create VPS ────────────────────────────────
    data = request.get_json()
    user_id              = data.get('user_id')
    node_id              = data.get('node_id')
    ram                  = int(data.get('ram', 2))
    cpu                  = int(data.get('cpu', 2))
    disk                 = int(data.get('disk', 20))
    os_version           = data.get('os_version', 'ubuntu:22.04')
    hostname             = data.get('hostname')
    ip_address           = (data.get('ip_address') or '').strip() or None
    ip_alias             = data.get('ip_alias')
    ip_provider          = (data.get('ip_type') or 'direct').strip().lower()
    ip_type              = 'aws' if ip_provider in ('aws', 'oracle', 'azure') else 'direct'   # all three use the secondary-private-IP NAT method
    aws_private_ip       = (data.get('aws_private_ip') or '').strip() or None
    try:
        if ip_address:
            ip_address = str(ipaddress.IPv4Address(ip_address))
        if ip_type == 'aws':
            if not ip_address or not aws_private_ip:
                return jsonify({'success': False, 'error': 'Cloud mode (AWS / Oracle / Azure) needs both the public IP and the private IPv4 it is attached to'}), 400
            aws_private_ip = str(ipaddress.IPv4Address(aws_private_ip))
        else:
            aws_private_ip = None
    except ValueError:
        return jsonify({'success': False, 'error': 'Invalid IPv4 address'}), 400
    expiration_days      = int(data.get('expiration_days', 0))
    auto_suspend_enabled = bool(data.get('auto_suspend_enabled', False))
    bandwidth_quota_gb   = int(data.get('bandwidth_quota_gb', 0))

    # ── Virtualization type ─────────────────────────────
    # 'lxc'    → normal unprivileged container
    # 'kvm'    → privileged LXC + /dev/kvm passthrough (shared kernel)
    # 'kvm_vm' → real VM via `lxc launch --vm`
    vps_type = data.get('vps_type', 'lxc')
    if vps_type in ('pve_lxc', 'pve_qemu'):
        data['pve_kind'] = vps_type[4:]
        vps_type = 'lxc'
    if vps_type not in ('lxc', 'kvm', 'kvm_vm'):
        return jsonify({'success': False, 'error': 'Invalid vps_type'}), 400
    is_real_vm = bool(data.get('is_real_vm', vps_type == 'kvm_vm'))

    # ── BIOS / Hardware Profile config ──────────────────
    # Frontend sends bios_config dict; default to disabled if absent or invalid
    bios_config = data.get('bios_config', {'enabled': False})
    if not isinstance(bios_config, dict):
        bios_config = {'enabled': False}

    # Safety: LXC / KVM-shared cannot spoof CPU or machine type.
    # Strip those fields server-side even if the frontend somehow sent them.
    if bios_config.get('enabled'):
        if vps_type != 'kvm_vm':      # container types: CPU name + kernel string are cosmetic, no chipset
            bios_config['machine_type'] = None
            bios_config['gpu_name']     = None
        else:                         # a real VM has its own kernel: cannot be changed from here
            bios_config['kernel_version'] = None

    # Clean the hardware-profile values (they end up in QEMU / shell arguments)
    if bios_config.get('enabled'):
        for _k, _n in (('board_name', 64), ('vendor', 48), ('cpu_model', 80), ('gpu_name', 64)):
            _v = bios_config.get(_k)
            bios_config[_k] = (_qemu_arg_clean(_v)[:_n] or None) if _v else None
        _kv = re.sub(r'[^A-Za-z0-9._+\-]', '', str(bios_config.get('kernel_version') or ''))[:48]
        bios_config['kernel_version'] = _kv or None
        if bios_config.get('machine_type') not in ('q35', 'i440fx'):
            bios_config['machine_type'] = None
        bios_config['kvm_enabled'] = bios_config.get('kvm_enabled', True) not in (False, 0, '0', 'false')
        # GPU passthrough flag — kvm এবং kvm_vm উভয় type এর জন্য
        bios_config['gpu_enabled'] = bool(bios_config.get('gpu_enabled', False))

    # Validate bandwidth quota
    if bandwidth_quota_gb < 0 or bandwidth_quota_gb > 10000:
        return jsonify({
            'success': False,
            'error': 'Bandwidth quota must be between 0 and 10000 GB'
        }), 400

    if not all([user_id, node_id]):
        return jsonify({'success': False, 'error': 'Missing parameters'}), 400

    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404

    current_count = get_current_vps_count(node_id)
    if current_count >= node['total_vps']:
        return jsonify({'success': False, 'error': 'Node at full capacity'}), 400

    max_vps = int(get_setting('max_vps_per_user', '10'))
    user_vps_count = len(get_vps_for_user(user_id))
    if user_vps_count >= max_vps:
        return jsonify({
            'success': False,
            'error': f'User has reached maximum VPS limit ({max_vps})'
        }), 400

    if is_proxmox_node(node):
        return admin_create_proxmox_vps(data, node)

    container_name = None
    try:
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT COUNT(*) FROM vps WHERE user_id = ?', (user_id,))
            vps_count = cur.fetchone()[0] + 1

        container_name = f"hvm-vps-{user_id}-{vps_count}"
        if hostname:
            container_name = hostname.lower().replace(' ', '-').replace('_', '-')
            container_name = re.sub(r'[^a-z0-9\-]', '', container_name)

        ram_mb = ram * 1024

        # ── VPS record label ────────────────────────────
        type_label = {
            'lxc':    'LXC Container',
            'kvm':    'KVM (Shared Kernel)',
            'kvm_vm': 'KVM (Virtual Machine)',
        }[vps_type]

        config_str = f"{ram}GB RAM / {cpu} CPU / {disk}GB Disk / {type_label}"
        if bandwidth_quota_gb > 0:
            config_str += f" / {format_bandwidth_quota(bandwidth_quota_gb)} Quota"
        if bios_config.get('enabled'):
            board = bios_config.get('board_name')
            cpu_m = bios_config.get('cpu_model')
            bios_parts = []
            if board: bios_parts.append(f"Board: {board}")
            if cpu_m and vps_type == 'kvm_vm': bios_parts.append(f"CPU: {cpu_m}")
            if bios_parts:
                config_str += f" / HW Profile ({', '.join(bios_parts)})"

        # ── Create VPS DB record ────────────────────────
        vps_id = create_vps(
            user_id=user_id,
            node_id=node_id,
            container_name=container_name,
            hostname=hostname or container_name,
            ram=f"{ram}GB",
            cpu=str(cpu),
            storage=f"{disk}GB",
            config=config_str,
            os_version=os_version,
            ip_address=ip_address,
            ip_alias=ip_alias,
            expiration_days=expiration_days,
            auto_suspend_enabled=auto_suspend_enabled,
            bandwidth_quota_gb=bandwidth_quota_gb,
            status='installing'
        )

        # ── Store installation metadata ─────────────────
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''UPDATE vps SET metadata = json_set(
                               json_set(
                                   json_set(COALESCE(metadata, '{}'),
                                            '$.installation_started', ?),
                                   '$.vps_type', ?),
                               '$.bios_enabled', ?)
                          WHERE id = ?''',
                        (datetime.now().isoformat(),
                         vps_type,
                         1 if bios_config.get('enabled') else 0,
                         vps_id))
            conn.commit()

        # ── Background installation thread ──────────────
        import threading

        def run_installation():
            import asyncio
            try:
                loop = asyncio.new_event_loop()
                asyncio.set_event_loop(loop)
                loop.run_until_complete(
                    install_vps_async(
                        vps_id, container_name, node_id, ram_mb, cpu, disk,
                        os_version, ip_address, bandwidth_quota_gb,
                        vps_type=vps_type,
                        is_real_vm=is_real_vm,
                        bios_config=bios_config,   # ← BIOS config passed here
                        aws_private_ip=aws_private_ip,
                    )
                )
                loop.close()
            except Exception as e:
                logger.error(
                    f"Background installation thread error: {e}", exc_info=True
                )

        installation_thread = threading.Thread(target=run_installation, daemon=True)
        installation_thread.start()

        log_activity(
            current_user.id, 'admin_create_vps', 'vps', str(vps_id),
            {'user_id': user_id, 'container': container_name,
             'vps_type': vps_type,
             'bios_enabled': bios_config.get('enabled', False)}
        )

        bios_note = ''
        if bios_config.get('enabled'):
            if vps_type == 'kvm_vm':
                bios_note = ' Custom hardware profile (CPU + board) will be applied.'
            else:
                bios_note = ' Custom board name will be applied.'

        create_notification(
            user_id, 'info', 'VPS Installation Started',
            f'Your VPS {container_name} ({type_label}) installation has started. '
            f'This may take a few minutes.{bios_note}'
        )

        return jsonify({
            'success':        True,
            'vps_id':         vps_id,
            'container_name': container_name,
            'status':         'installing',
            'vps_type':       vps_type,
            'bios_enabled':   bios_config.get('enabled', False),
        })

    except Exception as e:
        logger.error(f"VPS creation error: {e}")

        error_message = str(e)
        if "Circuit breaker open" in error_message:
            node     = get_node(node_id)
            node_name = node['name'] if node else f"Node {node_id}"
            health_status = get_node_health_status(node_id)
            retry_time    = health_status.get('retry_in_seconds', 0)

            if retry_time > 0:
                error_message = (
                    f"Node '{node_name}' is temporarily unavailable due to recent errors. "
                    f"Please try again in {retry_time} seconds, or contact administrator "
                    f"to reset the node."
                )
            else:
                error_message = (
                    f"Node '{node_name}' is temporarily unavailable. "
                    f"Please try a different node or contact administrator."
                )

        if container_name:
            try:
                run_sync(execute_lxc(
                    container_name, f"delete {container_name} --force",
                    node_id=node_id, operation_type="general"
                ))
            except Exception:
                pass

        return jsonify({'success': False, 'error': error_message}), 500

@app.route('/admin/nodes')
@login_required
@admin_required
def admin_nodes():
    """Admin page to manage nodes"""
    try:
        nodes = get_nodes()

        # Enhance each node with status and VPS count
        for node in nodes:
            try:
                # Get VPS count
                node['vps_count'] = get_current_vps_count(node['id'])

                # Get node status
                status = run_sync(get_node_status(node['id']))
                node['online'] = status.get('online', False)
                node['status'] = status.get('status', 'Unknown')
                node['last_seen'] = status.get('last_seen')
                node['stats'] = status.get('stats')

                # Get circuit breaker status
                health_status = get_node_health_status(node['id'])
                node['circuit_breaker_open'] = health_status['circuit_breaker_open']
                node['health_status'] = health_status['status']

            except Exception as e:
                logger.error(f"Error getting status for node {node['id']}: {e}")
                node['vps_count'] = 0
                node['online'] = False
                node['status'] = 'Error'
                node['circuit_breaker_open'] = False
                node['health_status'] = 'error'

        users = []
        try:
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('SELECT id, username FROM users ORDER BY username')
                users = [dict(r) for r in cur.fetchall()]
        except Exception:
            pass
        return render_template('admin/nodes.html',
                              panel_name=get_setting('site_name', 'HVM PANEL'),
                              nodes=nodes,
                              users=users,
                              socketio_available=SOCKETIO_AVAILABLE)

    except Exception as e:
        logger.error(f"Error in admin_nodes: {e}", exc_info=True)
        flash('Error loading nodes', 'danger')
        return redirect(url_for('admin_dashboard'))

@app.route('/admin/nodes/circuit-breakers')
@login_required
@admin_required
def admin_circuit_breakers():
    """Admin page to view and manage circuit breakers"""
    circuit_status = get_all_circuit_breaker_status()
    nodes = get_nodes()

    return render_template('admin/circuit_breakers.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          circuit_status=circuit_status,
                          nodes=nodes)

@app.route('/admin/nodes/circuit-breakers/reset/<int:node_id>', methods=['POST'])
@login_required
@admin_required
def admin_reset_circuit_breaker(node_id):
    """Manually reset circuit breaker for a specific node"""
    try:
        node = get_node(node_id)
        if not node:
            return jsonify({'success': False, 'error': 'Node not found'}), 404

        # Reset the circuit breaker
        reset_node_circuit_breaker(node_id)

        # Log the action
        log_activity(current_user.id, f"Reset circuit breaker for node {node['name']}", 'node')

        return jsonify({
            'success': True,
            'message': f'Circuit breaker reset for node {node["name"]}'
        })

    except Exception as e:
        logger.error(f"Error resetting circuit breaker for node {node_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/nodes/failures/reset/<int:node_id>', methods=['POST'])
@login_required
@admin_required
def admin_reset_node_failures(node_id):
    """Manually reset all failures for a specific node (including degraded status)"""
    try:
        node = get_node(node_id)
        if not node:
            return jsonify({'success': False, 'error': 'Node not found'}), 404

        # Reset all failures
        if node_id in node_circuit_breakers:
            old_failures = node_circuit_breakers[node_id]['failures']
            old_500_failures = node_circuit_breakers[node_id].get('http_500_failures', 0)

            node_circuit_breakers[node_id]['failures'] = 0
            node_circuit_breakers[node_id]['http_500_failures'] = 0
            node_circuit_breakers[node_id]['last_failure'] = 0
            node_circuit_breakers[node_id]['last_500_failure'] = 0

            logger.info(f"Manually reset all failures for node {node_id}: {old_failures} failures, {old_500_failures} HTTP 500 errors")

        # Log the action
        log_activity(current_user.id, f"Reset all failures for node {node['name']}", 'node')

        return jsonify({
            'success': True,
            'message': f'All failures reset for node {node["name"]}'
        })

    except Exception as e:
        logger.error(f"Error resetting failures for node {node_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/api/nodes/health')
@login_required
@admin_required
def api_nodes_health():
    """API endpoint to get health status of all nodes"""
    try:
        nodes = get_nodes()
        nodes_health = []

        for node in nodes:
            health_info = get_node_availability_info(node['id'])
            vps_count = get_current_vps_count(node['id'])

            if health_info:
                nodes_health.append({
                    'id': node['id'],
                    'name': node['name'],
                    'location': node['location'],
                    'is_local': node['is_local'],
                    'is_available': health_info['is_available'],
                    'health_status': health_info['health_status'],
                    'message': health_info['message'],
                    'retry_in_seconds': health_info['retry_in_seconds'],
                    'used_vps': vps_count,
                    'total_vps': node['total_vps']
                })

        return jsonify({'success': True, 'nodes': nodes_health})

    except Exception as e:
        logger.error(f"Error getting nodes health: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/nodes/test-connection', methods=['POST'])
@login_required
@admin_required
def admin_node_test_connection():
    """Test connection to a remote node"""
    try:
        data = request.get_json()
        url = data.get('url', '').strip()
        verify_ssl = data.get('verify_ssl', True)

        if not url:
            return jsonify({'success': False, 'error': 'URL is required'}), 400

        # Add http:// if no protocol specified
        if not url.startswith(('http://', 'https://')):
            url = f"http://{url}"

        # Remove trailing slash
        url = url.rstrip('/')

        # Try to ping the node using public health endpoint (no auth required)
        import requests
        try:
            # Test with /api/health endpoint (public, no auth required)
            response = requests.get(f"{url}/api/health", timeout=10, verify=verify_ssl)

            if response.status_code == 200:
                try:
                    data = response.json()
                    return jsonify({
                        'success': True,
                        'message': 'Connection successful',
                        'node_info': {
                            'hostname': data.get('hostname', 'Unknown'),
                            'version': data.get('version', 'Unknown'),
                            'status': data.get('status', 'online'),
                            'service': data.get('service', 'Unknown')
                        }
                    })
                except:
                    return jsonify({
                        'success': True,
                        'message': 'Connection successful (basic)',
                        'node_info': None
                    })
            elif response.status_code == 404:
                # Health endpoint not found, try root endpoint
                try:
                    response = requests.get(f"{url}/", timeout=5, verify=verify_ssl)
                    if response.status_code == 200:
                        return jsonify({
                            'success': True,
                            'message': 'Connection successful (server reachable)',
                            'node_info': {
                                'hostname': 'Unknown',
                                'version': 'Unknown',
                                'status': 'online',
                                'note': 'Update node.py to latest version for full health check'
                            }
                        })
                except:
                    pass

                return jsonify({
                    'success': False,
                    'error': 'Node is reachable but /api/health endpoint not found. Please update node.py to the latest version.'
                }), 400
            else:
                return jsonify({
                    'success': False,
                    'error': f'Node returned status code {response.status_code}'
                }), 400

        except requests.exceptions.Timeout:
            return jsonify({
                'success': False,
                'error': 'Connection timeout - node is not responding'
            }), 400

        except requests.exceptions.ConnectionError:
            return jsonify({
                'success': False,
                'error': 'Connection refused - check if node is running and URL is correct'
            }), 400

        except requests.exceptions.SSLError:
            return jsonify({
                'success': False,
                'error': 'SSL certificate error - check HTTPS configuration'
            }), 400

        except Exception as e:
            return jsonify({
                'success': False,
                'error': f'Connection error: {str(e)}'
            }), 400

    except Exception as e:
        logger.error(f"Test connection error: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/nodes/create', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_node_create():
    # GET - Render create form
    if request.method == 'GET':
        return render_template('admin/nodes_create.html',
                              panel_name=get_setting('site_name', 'HVM PANEL'))

    # POST - Process form submission
    data = request.get_json() or request.form.to_dict()

    name = data.get('name')
    location = data.get('location')
    total_vps = int(data.get('total_vps', 50))
    tags = data.get('tags', '').split(',') if data.get('tags') else []
    url = data.get('url', '').strip()
    verify_ssl = 1 if data.get('verify_ssl', True) else 0
    ip_addresses = data.get('ip_addresses', '').split(',') if data.get('ip_addresses') else []
    ip_aliases = data.get('ip_aliases', '').split(',') if data.get('ip_aliases') else []

    if not name or not location:
        return jsonify({'success': False, 'error': 'Name and location required'}), 400

    if (data.get('node_type') or '').lower() == 'proxmox':
        try:
            f = _pve_node_payload(data)
            api = ProxmoxAPI(f['pve_host'], f['pve_port'], f['pve_token_id'], f['pve_token_secret'],
                             verify_ssl=bool(f['verify_ssl']), timeout=10)
            api.version()
        except (ValueError, ProxmoxError) as e:
            return jsonify({'success': False, 'error': str(e)}), 400
        now = datetime.now().isoformat()
        pve_url = f"https://{f['pve_host']}:{f['pve_port']}"
        tags = [t.strip() for t in tags if t.strip()] + ['proxmox']
        ip_addresses = [ip.strip() for ip in ip_addresses if ip.strip()] or [f['pve_host']]
        with get_db() as conn:
            cur = conn.cursor()
            try:
                cur.execute('''INSERT INTO nodes
                    (name, location, total_vps, tags, api_key, url, is_local, verify_ssl,
                     ip_addresses, ip_aliases, status, created_at, updated_at,
                     node_type, pve_host, pve_port, pve_token_id, pve_token_secret,
                     pve_node, pve_storage, pve_bridge, pve_agent_url)
                    VALUES (?, ?, ?, ?, ?, ?, 0, ?, ?, ?, 'online', ?, ?, 'proxmox', ?, ?, ?, ?, ?, ?, ?, ?)''',
                    (name, location, total_vps, json.dumps(sorted(set(tags))), f.get('agent_key') or None, pve_url, f['verify_ssl'],
                     json.dumps(ip_addresses), json.dumps([a.strip() for a in ip_aliases if a.strip()]),
                     now, now, f['pve_host'], f['pve_port'], f['pve_token_id'], f['pve_token_secret'],
                     f['pve_node'], f['pve_storage'], f['pve_bridge'], f.get('pve_agent_url') or None))
                conn.commit()
                node_id = cur.lastrowid
            except sqlite3.IntegrityError:
                return jsonify({'success': False, 'error': 'Node name already exists'}), 400
        log_activity(current_user.id, 'create_node', 'node', str(node_id),
                     {'name': name, 'type': 'proxmox', 'host': f['pve_host']})
        return jsonify({'success': True, 'node_id': node_id, 'node_type': 'proxmox'})

    # Clean and validate URL if provided
    if url:
        # Remove trailing slash
        url = url.rstrip('/')

        # Simple validation - just check if it has http:// or https://
        if not url.startswith(('http://', 'https://')):
            # Add http:// by default for simple IP:port format
            url = f"http://{url}"

        # Validate URL format
        try:
            from urllib.parse import urlparse
            parsed = urlparse(url)

            if parsed.scheme not in ['http', 'https']:
                return jsonify({'success': False, 'error': 'URL must use http:// or https://'}), 400

            if not parsed.netloc:
                return jsonify({'success': False, 'error': 'Invalid URL format'}), 400

            # Reconstruct clean URL (preserve path for Cloudflare tunnels)
            url = f"{parsed.scheme}://{parsed.netloc}{parsed.path}"

        except Exception as e:
            return jsonify({'success': False, 'error': f'Invalid URL: {str(e)}'}), 400

    tags = [t.strip() for t in tags if t.strip()]
    ip_addresses = [ip.strip() for ip in ip_addresses if ip.strip()]
    ip_aliases = [alias.strip() for alias in ip_aliases if alias.strip()]

    tags_json = json.dumps(tags)
    ip_addresses_json = json.dumps(ip_addresses)
    ip_aliases_json = json.dumps(ip_aliases)

    is_local = 1 if not url else 0
    api_key = None if is_local else generate_api_key()
    now = datetime.now().isoformat()

    with get_db() as conn:
        cur = conn.cursor()
        try:
            cur.execute('''INSERT INTO nodes
                (name, location, total_vps, tags, api_key, url, is_local, verify_ssl,
                 ip_addresses, ip_aliases, created_at, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (name, location, total_vps, tags_json, api_key, url, is_local, verify_ssl,
                 ip_addresses_json, ip_aliases_json, now, now))
            conn.commit()
            node_id = cur.lastrowid

            # If creating a local node, clear the deletion flag
            if is_local:
                cur.execute('''INSERT OR REPLACE INTO settings (key, value, updated_at) VALUES (?, ?, ?)''',
                           ('local_node_deleted', '0', datetime.now().isoformat()))
                conn.commit()
                logger.info("Cleared local_node_deleted flag - local node manually created")

            logger.info(f"Node created: {name} (ID: {node_id}) - {'Local' if is_local else f'Remote: {url}'} - SSL Verify: {bool(verify_ssl)}")
        except sqlite3.IntegrityError:
            return jsonify({'success': False, 'error': 'Node name already exists'}), 400

    log_activity(current_user.id, 'create_node', 'node', str(node_id), {'name': name, 'url': url})
    return jsonify({'success': True, 'node_id': node_id, 'api_key': api_key})

@app.route('/admin/nodes/<int:node_id>/edit', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_node_edit(node_id):
    node = get_node(node_id)
    if not node:
        if request.method == 'GET':
            flash('Node not found', 'danger')
            return redirect(url_for('admin_nodes'))
        return jsonify({'success': False, 'error': 'Node not found'}), 404

    # GET - Render edit page
    if request.method == 'GET':
        # Get VPS count for this node
        vps_count = get_current_vps_count(node_id)

        # Get node status
        try:
            status = run_sync(get_node_status(node_id))
        except Exception as e:
            logger.error(f"Error getting node status: {e}")
            status = {'status': 'unknown', 'online': False}

        # Parse tags and IPs for display
        try:
            tags = json.loads(node['tags']) if node['tags'] else []
            tags_str = ', '.join(tags)
        except:
            tags_str = ''

        try:
            ip_addresses = json.loads(node['ip_addresses']) if node['ip_addresses'] else []
            ip_addresses_str = ', '.join(ip_addresses)
            ip_addresses_count = len(ip_addresses)
        except:
            ip_addresses_str = ''
            ip_addresses_count = 0

        try:
            ip_aliases = json.loads(node['ip_aliases']) if node['ip_aliases'] else []
            ip_aliases_str = ', '.join(ip_aliases)
        except:
            ip_aliases_str = ''

        return render_template('admin/node_edit.html',
                              panel_name=get_setting('site_name', 'HVM PANEL'),
                              node=node,
                              status=status,
                              vps_count=vps_count,
                              tags_str=tags_str,
                              ip_addresses_str=ip_addresses_str,
                              ip_addresses_count=ip_addresses_count,
                              ip_aliases_str=ip_aliases_str)

    # POST - Save changes
    data = request.get_json() or request.form.to_dict()

    with get_db() as conn:
        cur = conn.cursor()

        if 'name' in data:
            cur.execute('UPDATE nodes SET name = ? WHERE id = ?', (data['name'], node_id))
        if 'location' in data:
            cur.execute('UPDATE nodes SET location = ? WHERE id = ?', (data['location'], node_id))
        if 'total_vps' in data:
            cur.execute('UPDATE nodes SET total_vps = ? WHERE id = ?', (int(data['total_vps']), node_id))
        if 'tags' in data:
            tags = [t.strip() for t in data['tags'].split(',') if t.strip()]
            cur.execute('UPDATE nodes SET tags = ? WHERE id = ?', (json.dumps(tags), node_id))
        if 'url' in data and not node['is_local']:
            cur.execute('UPDATE nodes SET url = ? WHERE id = ?', (data['url'], node_id))
        if 'verify_ssl' in data and not node['is_local']:
            verify_ssl = 1 if data['verify_ssl'] else 0
            cur.execute('UPDATE nodes SET verify_ssl = ? WHERE id = ?', (verify_ssl, node_id))
        if 'ip_addresses' in data:
            ips = [ip.strip() for ip in data['ip_addresses'].split(',') if ip.strip()]
            cur.execute('UPDATE nodes SET ip_addresses = ? WHERE id = ?', (json.dumps(ips), node_id))
        if 'ip_aliases' in data:
            aliases = [alias.strip() for alias in data['ip_aliases'].split(',') if alias.strip()]
            cur.execute('UPDATE nodes SET ip_aliases = ? WHERE id = ?', (json.dumps(aliases), node_id))

        cur.execute('UPDATE nodes SET updated_at = ? WHERE id = ?', (datetime.now().isoformat(), node_id))
        conn.commit()

    log_activity(current_user.id, 'edit_node', 'node', str(node_id))

    # Return JSON for AJAX requests or redirect for form submissions
    if request.is_json:
        return jsonify({'success': True})
    else:
        flash('Node updated successfully', 'success')
        return redirect(url_for('admin_nodes'))

@app.route('/admin/nodes/<int:node_id>/regenerate-key', methods=['POST'])
@login_required
@admin_required
def admin_node_regenerate_key(node_id):
    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404

    if node['is_local']:
        return jsonify({'success': False, 'error': 'Cannot regenerate key for local node'}), 400

    new_key = generate_api_key()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE nodes SET api_key = ?, updated_at = ? WHERE id = ?',
                   (new_key, datetime.now().isoformat(), node_id))
        conn.commit()

    log_activity(current_user.id, 'regenerate_node_key', 'node', str(node_id))
    return jsonify({'success': True, 'api_key': new_key})

@app.route('/admin/nodes/<int:node_id>/delete', methods=['POST'])
@login_required
@admin_required
def admin_node_delete(node_id):
    try:
        node = get_node(node_id)
        if not node:
            return jsonify({'success': False, 'error': 'Node not found'}), 404

        data = request.get_json() or {}
        force = data.get('force', False)

        # Allow deleting local nodes - just log a warning
        if node['is_local']:
            logger.warning(f"Admin {current_user.username} is deleting LOCAL node {node_id} ({node['name']})")

        vps_count = get_current_vps_count(node_id)
        if not force and vps_count > 0:
            return jsonify({
                'success': False,
                'error': f'Node has {vps_count} VPS. Use force to delete all.',
                'vps_count': vps_count,
                'requires_force': True
            }), 400

        # Delete all VPS on the node if force is enabled
        if force and vps_count > 0:
            logger.info(f"Force deleting {vps_count} VPS from node {node_id}")
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute('SELECT id, container_name FROM vps WHERE node_id = ?', (node_id,))
                vps_list = cur.fetchall()

                for row in vps_list:
                    vps_id, container_name = row[0], row[1]
                    try:
                        # Try to delete the container
                        run_sync(execute_lxc(container_name, f"delete {container_name} --force", node_id=node_id))
                        logger.info(f"Deleted container {container_name} from node {node_id}")
                    except Exception as e:
                        logger.warning(f"Failed to delete container {container_name}: {e}")

                # Delete VPS records from database
                cur.execute('DELETE FROM vps WHERE node_id = ?', (node_id,))

                # Delete port forwards for these VPS
                cur.execute('''DELETE FROM port_forwards
                              WHERE vps_container IN (SELECT container_name FROM vps WHERE node_id = ?)''',
                           (node_id,))

                conn.commit()
                logger.info(f"Deleted {vps_count} VPS records from database")

        # Delete the node from database
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('DELETE FROM nodes WHERE id = ?', (node_id,))

            # If deleting local node, set flag to prevent auto-recreation
            if node['is_local']:
                cur.execute('''INSERT OR REPLACE INTO settings (key, value, updated_at) VALUES (?, ?, ?)''',
                           ('local_node_deleted', '1', datetime.now().isoformat()))
                logger.info("Set local_node_deleted flag to prevent auto-recreation")

            conn.commit()

        log_activity(current_user.id, 'delete_node', 'node', str(node_id),
                    {'name': node['name'], 'is_local': node['is_local'], 'vps_deleted': vps_count if force else 0})

        logger.info(f"Node {node_id} ({node['name']}) deleted successfully by {current_user.username}")

        return jsonify({
            'success': True,
            'message': f"Node '{node['name']}' deleted successfully" + (f" along with {vps_count} VPS" if force and vps_count > 0 else "")
        })
    except Exception as e:
        logger.error(f"Error deleting node {node_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/settings', methods=['GET', 'POST'])
@login_required
@admin_required
def admin_settings():
    if request.method == 'POST':
        data = request.form

        settings = [
            'site_name', 'site_description', 'header_icon', 'favicon',
            'footer_text', 'maintenance_message',
            'cpu_threshold', 'ram_threshold',
            'default_port_quota', 'max_vps_per_user', 'session_timeout',
            'backup_retention', 'theme', 'language', 'timezone',
            'discord_client_id', 'discord_client_secret', 'discord_redirect_uri', 'discord_button_text',
            'video_background_url',
            'smtp_host', 'smtp_port', 'smtp_username', 'smtp_password',
            'smtp_from_email', 'smtp_from_name'
        ]

        for key in settings:
            set_setting(key, data.get(key, ''))

        set_setting('maintenance_mode',
                    '1' if 'maintenance_mode' in data else '0')

        set_setting('registration_enabled',
                    '1' if 'registration_enabled' in data else '0')

        set_setting('backup_enabled',
                    '1' if 'backup_enabled' in data else '0')

        set_setting('discord_auth_enabled',
                    '1' if 'discord_auth_enabled' in data else '0')

        set_setting('discord_auto_register',
                    '1' if 'discord_auto_register' in data else '0')

        set_setting('video_background_enabled',
                    '1' if 'video_background_enabled' in data else '0')

        set_setting('smtp_use_tls',
                    '1' if 'smtp_use_tls' in data else '0')

        set_setting('smtp_use_ssl',
                    '1' if 'smtp_use_ssl' in data else '0')

        log_activity(current_user.id, 'update_settings', 'settings')
        create_notification(
            current_user.id,
            'success',
            'Settings Updated',
            'Panel settings have been updated.'
        )

        flash('Settings updated successfully', 'success')
        return redirect(url_for('admin_settings'))

    settings = {}
    keys = [
        'site_name', 'site_description', 'header_icon', 'favicon',
        'footer_text', 'maintenance_mode', 'maintenance_message',
        'registration_enabled', 'cpu_threshold', 'ram_threshold',
        'default_port_quota', 'max_vps_per_user', 'session_timeout',
        'backup_enabled', 'backup_retention', 'theme', 'language', 'timezone',
        'discord_auth_enabled', 'discord_client_id', 'discord_client_secret',
        'discord_redirect_uri', 'discord_auto_register', 'discord_button_text',
        'video_background_enabled', 'video_background_url',
        'smtp_host', 'smtp_port', 'smtp_username', 'smtp_password',
        'smtp_from_email', 'smtp_from_name', 'smtp_use_tls', 'smtp_use_ssl'
    ]

    for key in keys:
        settings[key] = get_setting(key, '')

    return render_template(
        'admin/settings.html',
        panel_name=get_setting('site_name', 'HVM PANEL'),
        settings=settings
    )


@app.route('/admin/settings/test-smtp', methods=['POST'])
@login_required
@admin_required
def admin_test_smtp():
    """Test SMTP configuration by sending a test email"""
    try:
        data = request.get_json()
        test_email = data.get('email', current_user.email)

        if not test_email:
            return jsonify({'success': False, 'error': 'No email address provided'}), 400

        # Test email content
        site_name = get_setting('site_name', 'HVM Panel')
        subject = f"SMTP Test - {site_name}"

        text_body = f"""Hello,

This is a test email to verify your SMTP configuration for {site_name}.

If you received this email, your SMTP settings are working correctly!

Test Details:
- Sent at: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}
- From: {site_name} Admin Panel
- To: {test_email}

Best regards,
{site_name} Team"""

        html_body = f"""
<!DOCTYPE html>
<html>
<head>
    <meta charset="utf-8">
    <title>SMTP Test</title>
    <style>
        body {{ font-family: Arial, sans-serif; line-height: 1.6; color: #333; }}
        .container {{ max-width: 600px; margin: 0 auto; padding: 20px; }}
        .header {{ background: #10b981; color: white; padding: 20px; text-align: center; border-radius: 8px 8px 0 0; }}
        .content {{ background: #f8f9fa; padding: 30px; border-radius: 0 0 8px 8px; }}
        .success {{ background: #d1fae5; border: 1px solid #10b981; padding: 15px; border-radius: 6px; margin: 20px 0; }}
        .details {{ background: #e5e7eb; padding: 15px; border-radius: 6px; margin: 20px 0; font-family: monospace; }}
    </style>
</head>
<body>
    <div class="container">
        <div class="header">
            <h1>{site_name}</h1>
            <p>SMTP Configuration Test</p>
        </div>
        <div class="content">
            <div class="success">
                <strong>✅ Success!</strong> Your SMTP configuration is working correctly.
            </div>
            <p>This is a test email to verify your SMTP settings for <strong>{site_name}</strong>.</p>
            <p>If you received this email, your SMTP configuration is properly set up and ready to send password reset emails and notifications.</p>

            <div class="details">
                <strong>Test Details:</strong><br>
                Sent at: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}<br>
                From: {site_name} Admin Panel<br>
                To: {test_email}
            </div>

            <p>Best regards,<br>{site_name} Team</p>
        </div>
    </div>
</body>
</html>"""

        # Send test email
        success, error_msg = send_email(test_email, subject, text_body, html_body)

        if success:
            logger.info(f"SMTP test email sent successfully to {test_email} by admin {current_user.username}")
            log_activity(current_user.id, 'test_smtp', 'settings', '', {'test_email': test_email})
            return jsonify({
                'success': True,
                'message': f'Test email sent successfully to {test_email}. Please check your inbox.'
            })
        else:
            logger.error(f"SMTP test failed for {test_email}: {error_msg}")
            return jsonify({
                'success': False,
                'error': f'Failed to send test email: {error_msg}'
            }), 500

    except Exception as e:
        logger.error(f"SMTP test error: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/settings/upload-header-icon', methods=['POST'])
@login_required
@admin_required
def upload_header_icon():
    if 'icon' not in request.files:
        return jsonify({'success': False, 'error': 'No file uploaded'}), 400

    file = request.files['icon']
    if file.filename == '':
        return jsonify({'success': False, 'error': 'No file selected'}), 400

    if not allowed_file(file.filename):
        return jsonify({'success': False, 'error': 'Invalid file type'}), 400

    filename = secure_filename(f"header_icon_{int(time.time())}.{file.filename.rsplit('.', 1)[1].lower()}")
    filepath = os.path.join(app.config['UPLOAD_FOLDER'], 'settings', filename)
    os.makedirs(os.path.dirname(filepath), exist_ok=True)
    file.save(filepath)

    if PIL_AVAILABLE and Image:
        try:
            img = Image.open(filepath)
            img.thumbnail((64, 64), Image.Resampling.LANCZOS)
            img.save(filepath, optimize=True, quality=85)
        except:
            pass

    icon_path = f'/static/uploads/settings/{filename}'

    set_setting('header_icon', icon_path)

    return jsonify({'success': True, 'path': icon_path})

@app.route('/admin/settings/upload-favicon', methods=['POST'])
@login_required
@admin_required
def upload_favicon():
    if 'icon' not in request.files:
        return jsonify({'success': False, 'error': 'No file uploaded'}), 400

    file = request.files['icon']
    if file.filename == '':
        return jsonify({'success': False, 'error': 'No file selected'}), 400

    ext = file.filename.rsplit('.', 1)[1].lower() if '.' in file.filename else ''
    if ext not in ['ico', 'png']:
        return jsonify({'success': False, 'error': 'Invalid file type. Please upload .ico or .png'}), 400

    filename = f"favicon_{int(time.time())}.{ext}"
    filepath = os.path.join(app.config['UPLOAD_FOLDER'], 'settings', filename)
    os.makedirs(os.path.dirname(filepath), exist_ok=True)
    file.save(filepath)

    icon_path = f'/static/uploads/settings/{filename}'

    set_setting('favicon', icon_path)

    return jsonify({'success': True, 'path': icon_path})

@app.route('/admin/maintenance')
@login_required
@main_admin_required
def admin_maintenance():
    return render_template('admin/maintenance.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'))

@app.route('/admin/backup', methods=['POST'])
@login_required
@main_admin_required
def admin_backup():
    backup_name = f"hvm_backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db"

    try:
        os.makedirs('backups', exist_ok=True)
        backup_path = os.path.join('backups', backup_name)

        shutil.copy(DATABASE_PATH, backup_path)

        if os.path.exists(f"{DATABASE_PATH}-wal"):
            shutil.copy(f"{DATABASE_PATH}-wal", f"{backup_path}-wal")
        if os.path.exists(f"{DATABASE_PATH}-shm"):
            shutil.copy(f"{DATABASE_PATH}-shm", f"{backup_path}-shm")

        log_activity(current_user.id, 'create_backup', 'system', None, {'name': backup_name})
        create_notification(current_user.id, 'success', 'Backup Created', f'Database backup {backup_name} created.')
        return send_file(backup_path, as_attachment=True, download_name=backup_name)
    except Exception as e:
        flash(f'Backup failed: {e}', 'danger')
        return redirect(url_for('admin_maintenance'))

@app.route('/admin/backup/list')
@login_required
@main_admin_required
def admin_backup_list():
    backups = []
    backup_dir = 'backups'
    if os.path.exists(backup_dir):
        for file in os.listdir(backup_dir):
            if file.endswith('.db'):
                path = os.path.join(backup_dir, file)
                backups.append({
                    'name': file,
                    'size': os.path.getsize(path),
                    'modified': datetime.fromtimestamp(os.path.getmtime(path)).isoformat()
                })

    backups.sort(key=lambda x: x['modified'], reverse=True)

    return render_template('admin/backup_list.html',
                          panel_name=get_setting('site_name', 'HVM PANEL'),
                          backups=backups)

@app.route('/admin/backup/restore/<filename>', methods=['POST'])
@login_required
@main_admin_required
def admin_backup_restore(filename):
    backup_path = os.path.join('backups', filename)

    if not os.path.exists(backup_path):
        return jsonify({'success': False, 'error': 'Backup not found'}), 404

    try:
        current_backup = f"hvm_pre_restore_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db"
        shutil.copy(DATABASE_PATH, os.path.join('backups', current_backup))

        shutil.copy(backup_path, DATABASE_PATH)

        log_activity(current_user.id, 'restore_backup', 'system', None, {'name': filename})
        create_notification(current_user.id, 'success', 'Backup Restored', f'Database restored from {filename}')
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/backup/download/<filename>')
@login_required
@main_admin_required
def admin_backup_download(filename):
    backup_path = os.path.join('backups', filename)

    if not os.path.exists(backup_path):
        flash('Backup not found', 'danger')
        return redirect(url_for('admin_backup_list'))

    try:
        return send_file(backup_path, as_attachment=True, download_name=filename)
    except Exception as e:
        flash(f'Failed to download backup: {str(e)}', 'danger')
        return redirect(url_for('admin_backup_list'))

@app.route('/admin/backup/delete/<filename>', methods=['POST'])
@login_required
@main_admin_required
def admin_backup_delete(filename):
    backup_path = os.path.join('backups', filename)

    if not os.path.exists(backup_path):
        return jsonify({'success': False, 'error': 'Backup not found'}), 404

    try:
        os.remove(backup_path)
        log_activity(current_user.id, 'delete_backup', 'system', None, {'name': filename})
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/resource-check', methods=['POST'])
@login_required
@admin_required
def admin_resource_check():
    cpu_threshold = int(get_setting('cpu_threshold', 90))
    ram_threshold = int(get_setting('ram_threshold', 90))

    suspended_count = 0
    vps_list = get_all_vps()

    for vps in vps_list:
        if vps['status'] == 'running' and not vps['suspended'] and not vps['whitelisted']:
            try:
                stats = run_sync(get_container_stats(vps['container_name'], vps['node_id']))
                cpu = stats['cpu']
                ram = stats['ram']['pct']

                if cpu > cpu_threshold or ram > ram_threshold:
                    reason = f"High resource usage: CPU {cpu:.1f}%, RAM {ram:.1f}%"

                    run_sync(execute_lxc(vps['container_name'], f"stop {vps['container_name']} --force", node_id=vps['node_id']))

                    history = vps['suspension_history']
                    history.append({
                        'time': datetime.now().isoformat(),
                        'reason': reason,
                        'by': 'Auto Resource Check'
                    })

                    update_vps(vps['id'], suspended=1, status='stopped', suspension_history=history, suspended_reason=reason)
                    suspended_count += 1
                    log_activity(None, 'auto_suspend', 'vps', str(vps['id']), {'reason': reason})
                    create_notification(vps['user_id'], 'warning', 'VPS Auto-Suspended',
                                      f'Your VPS {vps["container_name"]} has been suspended due to high resource usage.')

                    if socketio:
                        socketio.emit('vps_suspended', {
                            'vps_id': vps['id'],
                            'reason': reason
                        }, room=f'vps_{vps["id"]}')

            except Exception as e:
                logger.error(f"Resource check error for {vps['container_name']}: {e}")

    return jsonify({'success': True, 'suspended': suspended_count})

@app.route('/admin/system-info')
@login_required
@main_admin_required
def admin_system_info():
    """Comprehensive system information page"""
    import platform

    try:
        import psutil
        PSUTIL_AVAILABLE = True
    except ImportError:
        PSUTIL_AVAILABLE = False
        psutil = None

    # If it's an AJAX request, return JSON
    if request.headers.get('X-Requested-With') == 'XMLHttpRequest' or request.args.get('format') == 'json':
        return get_system_info_json()

    # Regular page view - get all system info
    system_info = get_system_info_dict()

    return render_template('admin/system_info.html',
                         panel_name=get_setting('site_name', 'HVM PANEL'),
                         system_info=system_info,
                         psutil_available=PSUTIL_AVAILABLE)

def get_system_info_json():
    """Return system info as JSON for AJAX requests"""
    import platform

    try:
        lxc_version = subprocess.run(['lxc', '--version'], capture_output=True, text=True, timeout=5).stdout.strip()
    except:
        lxc_version = None

    try:
        python_version = platform.python_version()
    except:
        python_version = None

    disk_usage = {}
    for path in ['/', '/var', '/home']:
        if os.path.exists(path):
            try:
                usage = shutil.disk_usage(path)
                disk_usage[path] = {
                    'total': usage.total // (1024**3),
                    'used': usage.used // (1024**3),
                    'free': usage.free // (1024**3)
                }
            except:
                pass

    return jsonify({
        'hostname': platform.node(),
        'platform': platform.platform(),
        'python': python_version,
        'uptime': get_host_uptime(),
        'cpu_cores': os.cpu_count(),
        'cpu_percent': get_host_cpu_usage(),
        'memory': get_host_ram_usage(),
        'disk': get_host_disk_usage(),
        'disk_detailed': disk_usage,
        'lxc_version': lxc_version,
        'database_size': os.path.getsize(DATABASE_PATH) // (1024 * 1024) if os.path.exists(DATABASE_PATH) else 0
    })

def get_system_info_dict():
    """Get comprehensive system information as dictionary"""
    import platform

    try:
        import psutil
        PSUTIL_AVAILABLE = True
    except ImportError:
        PSUTIL_AVAILABLE = False
        psutil = None

    system_info = {}

    # Basic system information
    try:
        system_info['hostname'] = platform.node()
        system_info['platform'] = platform.platform()
        system_info['system'] = platform.system()
        system_info['release'] = platform.release()
        system_info['version'] = platform.version()
        system_info['machine'] = platform.machine()
        system_info['processor'] = platform.processor()
        system_info['python_version'] = platform.python_version()
        system_info['python_implementation'] = platform.python_implementation()
    except Exception as e:
        logger.error(f"Error getting basic system info: {e}")

    # Uptime
    try:
        system_info['uptime'] = get_host_uptime()
    except:
        system_info['uptime'] = 'Unknown'

    # CPU information
    try:
        system_info['cpu_count'] = os.cpu_count()
        system_info['cpu_usage'] = get_host_cpu_usage()

        # Try to get detailed CPU info
        if platform.system() == 'Linux':
            try:
                cpu_info_cmd = subprocess.run(['lscpu'], capture_output=True, text=True, timeout=5)
                if cpu_info_cmd.returncode == 0:
                    cpu_lines = cpu_info_cmd.stdout.strip().split('\n')
                    cpu_details = {}
                    for line in cpu_lines:
                        if ':' in line:
                            key, value = line.split(':', 1)
                            cpu_details[key.strip()] = value.strip()
                    system_info['cpu_details'] = cpu_details
            except:
                pass
    except Exception as e:
        logger.error(f"Error getting CPU info: {e}")

    # Memory information
    try:
        ram = get_host_ram_usage()
        system_info['memory'] = ram

        # Get swap info if available
        if PSUTIL_AVAILABLE:
            swap = psutil.swap_memory()
            system_info['swap'] = {
                'total': swap.total // (1024**2),
                'used': swap.used // (1024**2),
                'free': swap.free // (1024**2),
                'percent': swap.percent
            }
    except Exception as e:
        logger.error(f"Error getting memory info: {e}")

    # Disk information
    try:
        system_info['disk'] = get_host_disk_usage()

        # Detailed disk usage for multiple paths
        disk_usage = {}
        for path in ['/', '/var', '/home', '/tmp']:
            if os.path.exists(path):
                try:
                    usage = shutil.disk_usage(path)
                    disk_usage[path] = {
                        'total': usage.total // (1024**3),
                        'used': usage.used // (1024**3),
                        'free': usage.free // (1024**3),
                        'percent': (usage.used / usage.total * 100) if usage.total > 0 else 0
                    }
                except:
                    pass
        system_info['disk_detailed'] = disk_usage

        # Get disk partitions if psutil available
        if PSUTIL_AVAILABLE:
            partitions = []
            for partition in psutil.disk_partitions():
                try:
                    usage = psutil.disk_usage(partition.mountpoint)
                    partitions.append({
                        'device': partition.device,
                        'mountpoint': partition.mountpoint,
                        'fstype': partition.fstype,
                        'total': usage.total // (1024**3),
                        'used': usage.used // (1024**3),
                        'free': usage.free // (1024**3),
                        'percent': usage.percent
                    })
                except:
                    pass
            system_info['partitions'] = partitions
    except Exception as e:
        logger.error(f"Error getting disk info: {e}")

    # Network information
    try:
        if PSUTIL_AVAILABLE:
            net_if_addrs = psutil.net_if_addrs()
            network_interfaces = {}
            for interface, addrs in net_if_addrs.items():
                network_interfaces[interface] = []
                for addr in addrs:
                    network_interfaces[interface].append({
                        'family': str(addr.family),
                        'address': addr.address,
                        'netmask': addr.netmask,
                        'broadcast': addr.broadcast
                    })
            system_info['network_interfaces'] = network_interfaces
    except Exception as e:
        logger.error(f"Error getting network info: {e}")

    # LXC/LXD information
    try:
        lxc_version = subprocess.run(['lxc', '--version'], capture_output=True, text=True, timeout=5)
        system_info['lxc_version'] = lxc_version.stdout.strip() if lxc_version.returncode == 0 else 'Not installed'

        # Get LXC storage pools
        try:
            pools_cmd = subprocess.run(['lxc', 'storage', 'list', '--format', 'json'],
                                      capture_output=True, text=True, timeout=10)
            if pools_cmd.returncode == 0:
                system_info['lxc_pools'] = json.loads(pools_cmd.stdout)
        except:
            pass

        # Get LXC networks
        try:
            networks_cmd = subprocess.run(['lxc', 'network', 'list', '--format', 'json'],
                                         capture_output=True, text=True, timeout=10)
            if networks_cmd.returncode == 0:
                system_info['lxc_networks'] = json.loads(networks_cmd.stdout)
        except:
            pass
    except:
        system_info['lxc_version'] = 'Not installed'

    # OS information
    try:
        if platform.system() == 'Linux' and os.path.exists('/etc/os-release'):
            with open('/etc/os-release', 'r') as f:
                os_release = {}
                for line in f:
                    if '=' in line:
                        key, value = line.strip().split('=', 1)
                        os_release[key] = value.strip('"')
                system_info['os_release'] = os_release
    except Exception as e:
        logger.error(f"Error getting OS info: {e}")

    # Database information
    try:
        db_size = os.path.getsize(DATABASE_PATH) // (1024 * 1024) if os.path.exists(DATABASE_PATH) else 0
        system_info['database'] = {
            'path': DATABASE_PATH,
            'size_mb': db_size,
            'exists': os.path.exists(DATABASE_PATH)
        }

        # Get database stats
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute("SELECT COUNT(*) FROM users")
            user_count = cur.fetchone()[0]
            cur.execute("SELECT COUNT(*) FROM vps")
            vps_count = cur.fetchone()[0]
            cur.execute("SELECT COUNT(*) FROM nodes")
            node_count = cur.fetchone()[0]

            system_info['database']['stats'] = {
                'users': user_count,
                'vps': vps_count,
                'nodes': node_count
            }
    except Exception as e:
        logger.error(f"Error getting database info: {e}")

    # Flask/Application information
    try:
        system_info['app'] = {
            'version': PANEL_VERSION,
            'flask_version': flask.__version__,
            'debug_mode': app.debug,
            'testing_mode': app.testing
        }
    except Exception as e:
        logger.error(f"Error getting app info: {e}")

    # Process information
    try:
        if PSUTIL_AVAILABLE:
            process = psutil.Process()
            system_info['process'] = {
                'pid': process.pid,
                'memory_mb': process.memory_info().rss // (1024**2),
                'cpu_percent': process.cpu_percent(interval=0.1),
                'threads': process.num_threads(),
                'create_time': datetime.fromtimestamp(process.create_time()).strftime('%Y-%m-%d %H:%M:%S')
            }
    except Exception as e:
        logger.error(f"Error getting process info: {e}")

    # Environment Variables
    try:
        env_vars = {
            'PANEL_NAME': PANEL_NAME,
            'PANEL_VERSION': PANEL_VERSION,
            'PANEL_DEVELOPER': PANEL_DEVELOPER,
            'DATABASE_PATH': DATABASE_PATH,
            'HOST': HOST,
            'PORT': PORT,
            'MAIN_ADMIN_USERNAME': os.getenv('MAIN_ADMIN_USERNAME', 'admin'),
            'MAIN_ADMIN_EMAIL': os.getenv('MAIN_ADMIN_EMAIL', 'admin@localhost'),
            'YOUR_SERVER_IP': YOUR_SERVER_IP,
            'DEFAULT_STORAGE_POOL': DEFAULT_STORAGE_POOL,
            'DEBUG_MODE': os.getenv('DEBUG_MODE', 'False'),
            'AUTO_BACKUP_INTERVAL': os.getenv('AUTO_BACKUP_INTERVAL', '3600'),
            'STATS_UPDATE_INTERVAL': os.getenv('STATS_UPDATE_INTERVAL', '5'),
            'PYTHON_VERSION': platform.python_version(),
            'PYTHONPATH': os.getenv('PYTHONPATH', 'Not set'),
            'PATH': os.getenv('PATH', 'Not set')[:200] + '...' if os.getenv('PATH') and len(os.getenv('PATH', '')) > 200 else os.getenv('PATH', 'Not set'),
            'HOME': os.getenv('HOME', 'Not set'),
            'USER': os.getenv('USER', 'Not set'),
            'SHELL': os.getenv('SHELL', 'Not set'),
            'LANG': os.getenv('LANG', 'Not set'),
            'TZ': os.getenv('TZ', 'Not set')
        }

        # Add current working directory
        env_vars['CURRENT_DIRECTORY'] = os.getcwd()

        # Add Python executable path
        env_vars['PYTHON_EXECUTABLE'] = sys.executable

        system_info['environment'] = env_vars
    except Exception as e:
        logger.error(f"Error getting environment variables: {e}")
        system_info['environment'] = {}

    return system_info

@app.route('/admin/vacuum', methods=['POST'])
@login_required
@main_admin_required
def admin_vacuum():
    try:
        with get_db() as conn:
            conn.execute("VACUUM")
        log_activity(current_user.id, 'vacuum_db', 'system')
        create_notification(current_user.id, 'success', 'Database Vacuumed', 'Database has been optimized.')
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/logs')
@login_required
@main_admin_required
def admin_logs():
    """Comprehensive log viewer page"""
    log_type = request.args.get('type', 'hvm')
    lines = int(request.args.get('lines', 100))
    download = request.args.get('download', 'false') == 'true'

    log_files = {
        'hvm': 'hvm.log',
        'lxc': '/var/log/lxc/lxc.log',
        'system': '/var/log/syslog',
        'auth': '/var/log/auth.log',
        'kern': '/var/log/kern.log',
        'panel': 'hvm.log'
    }

    log_file = log_files.get(log_type, 'hvm.log')

    # If it's an AJAX request for log content
    if request.headers.get('X-Requested-With') == 'XMLHttpRequest' or download:
        try:
            if os.path.exists(log_file):
                with open(log_file, 'r', encoding='utf-8', errors='ignore') as f:
                    all_lines = f.readlines()
                    last_lines = all_lines[-lines:] if lines > 0 else all_lines
                    log_content = ''.join(last_lines)

                    if download:
                        from datetime import datetime
                        timestamp = datetime.now().strftime('%Y%m%d_%H%M%S')
                        filename = f"{log_type}_logs_{timestamp}.log"
                        response = make_response(log_content)
                        response.headers['Content-Type'] = 'text/plain'
                        response.headers['Content-Disposition'] = f'attachment; filename={filename}'
                        return response

                    return jsonify({
                        'success': True,
                        'logs': log_content,
                        'file': log_file,
                        'size': os.path.getsize(log_file),
                        'lines_total': len(all_lines),
                        'lines_shown': len(last_lines)
                    })
            else:
                return jsonify({'success': False, 'error': f'Log file not found: {log_file}'})
        except Exception as e:
            logger.error(f"Error reading log file: {e}")
            return jsonify({'success': False, 'error': str(e)})

    # Regular page view
    # Get available log files with their info
    available_logs = []
    for name, path in log_files.items():
        if os.path.exists(path):
            try:
                stat = os.stat(path)
                available_logs.append({
                    'name': name,
                    'path': path,
                    'size': stat.st_size,
                    'size_mb': stat.st_size / (1024 * 1024),
                    'modified': datetime.fromtimestamp(stat.st_mtime).strftime('%Y-%m-%d %H:%M:%S')
                })
            except:
                pass

    return render_template('admin/logs.html',
                         panel_name=get_setting('site_name', 'HVM PANEL'),
                         available_logs=available_logs,
                         current_log=log_type)

# ============================================================================
# Admin - API Management
# ============================================================================

@app.route('/admin/api')
@login_required
@admin_required
def admin_api():
    """API management page"""
    with get_db() as conn:
        cur = conn.cursor()

        # Get all API keys
        if current_user.is_main_admin:
            cur.execute('''SELECT ak.*, u.username, u.email
                          FROM api_keys ak
                          JOIN users u ON ak.user_id = u.id
                          ORDER BY ak.created_at DESC''')
        else:
            cur.execute('''SELECT ak.*, u.username, u.email
                          FROM api_keys ak
                          JOIN users u ON ak.user_id = u.id
                          WHERE ak.user_id = ?
                          ORDER BY ak.created_at DESC''', (current_user.id,))

        api_keys = [dict(row) for row in cur.fetchall()]

        # Get users for dropdown (admin only)
        users = []
        if current_user.is_admin:
            cur.execute('SELECT id, username, email FROM users ORDER BY username')
            users = [dict(row) for row in cur.fetchall()]

    return render_template('admin/api.html',
                         panel_name=get_setting('site_name', 'HVM PANEL'),
                         api_keys=api_keys,
                         users=users)

@app.route('/admin/api/create', methods=['POST'])
@login_required
@admin_required
def admin_api_create():
    """Create new API key"""
    try:
        data = request.get_json() if request.is_json else request.form

        name = data.get('name')
        description = data.get('description', '')
        user_id = int(data.get('user_id', current_user.id))
        expires_days = data.get('expires_days')

        if not name:
            return jsonify({'success': False, 'error': 'API key name is required'}), 400

        # Only admins can create keys for other users
        if not current_user.is_admin and user_id != current_user.id:
            return jsonify({'success': False, 'error': 'Permission denied'}), 403

        # Generate API key
        api_key = f"hvmpanel_{secrets.token_urlsafe(48)}"

        # Calculate expiration
        expires_at = None
        if expires_days:
            expires_at = (datetime.now() + timedelta(days=int(expires_days))).isoformat()

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('''INSERT INTO api_keys
                          (user_id, key, name, description, is_active, created_at, expires_at)
                          VALUES (?, ?, ?, ?, ?, ?, ?)''',
                       (user_id, api_key, name, description, 1, datetime.now().isoformat(), expires_at))
            conn.commit()
            key_id = cur.lastrowid

        log_activity(current_user.id, 'create_api_key', 'api_key', str(key_id), {'name': name})

        return jsonify({
            'success': True,
            'message': 'API key created successfully',
            'api_key': api_key,
            'key_id': key_id
        })
    except Exception as e:
        logger.error(f"Error creating API key: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/api/<int:key_id>/toggle', methods=['POST'])
@login_required
@admin_required
def admin_api_toggle(key_id):
    """Toggle API key active status"""
    try:
        data = request.get_json() if request.is_json else request.form
        new_status = int(data.get('is_active', 0))

        with get_db() as conn:
            cur = conn.cursor()

            # Check ownership
            cur.execute('SELECT user_id, is_active FROM api_keys WHERE id = ?', (key_id,))
            result = cur.fetchone()

            if not result:
                return jsonify({'success': False, 'error': 'API key not found'}), 404

            if not current_user.is_admin and result['user_id'] != current_user.id:
                return jsonify({'success': False, 'error': 'Permission denied'}), 403

            cur.execute('UPDATE api_keys SET is_active = ? WHERE id = ?', (new_status, key_id))
            conn.commit()

        log_activity(current_user.id, 'toggle_api_key', 'api_key', str(key_id),
                    {'status': 'active' if new_status else 'inactive'})

        return jsonify({
            'success': True,
            'message': f'API key {"activated" if new_status else "deactivated"}',
            'is_active': new_status
        })
    except Exception as e:
        logger.error(f"Error toggling API key: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/api/<int:key_id>/delete', methods=['POST', 'DELETE'])
@login_required
@admin_required
def admin_api_delete(key_id):
    """Delete API key"""
    try:
        with get_db() as conn:
            cur = conn.cursor()

            # Check ownership
            cur.execute('SELECT user_id FROM api_keys WHERE id = ?', (key_id,))
            result = cur.fetchone()

            if not result:
                return jsonify({'success': False, 'error': 'API key not found'}), 404

            if not current_user.is_admin and result['user_id'] != current_user.id:
                return jsonify({'success': False, 'error': 'Permission denied'}), 403

            cur.execute('DELETE FROM api_keys WHERE id = ?', (key_id,))
            conn.commit()

        log_activity(current_user.id, 'delete_api_key', 'api_key', str(key_id))

        return jsonify({
            'success': True,
            'message': 'API key deleted successfully'
        })
    except Exception as e:
        logger.error(f"Error deleting API key: {e}")
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/emergency-stop-all', methods=['POST'])
@login_required
@main_admin_required
def admin_emergency_stop_all():
    stopped = 0
    vps_list = get_all_vps()

    for vps in vps_list:
        if vps['status'] == 'running' and not vps['suspended']:
            try:
                run_sync(execute_lxc(vps['container_name'], f"stop {vps['container_name']} --force", node_id=vps['node_id']))
                update_vps(vps['id'], status='stopped')
                stopped += 1
            except Exception as e:
                logger.error(f"Emergency stop failed for {vps['container_name']}: {e}")

    log_activity(current_user.id, 'emergency_stop_all', 'system', None, {'stopped': stopped})
    create_notification(current_user.id, 'warning', 'Emergency Stop', f'Emergency stop completed. {stopped} VPS stopped.')
    return jsonify({'success': True, 'stopped': stopped})

@app.route('/admin/emergency-reboot-all', methods=['POST'])
@login_required
@main_admin_required
def admin_emergency_reboot_all():
    rebooted = 0
    vps_list = get_all_vps()

    for vps in vps_list:
        if vps['status'] == 'running' and not vps['suspended']:
            try:
                run_sync(execute_lxc(vps['container_name'], f"restart {vps['container_name']}", node_id=vps['node_id']))
                rebooted += 1
            except Exception as e:
                logger.error(f"Emergency reboot failed for {vps['container_name']}: {e}")

    log_activity(current_user.id, 'emergency_reboot_all', 'system', None, {'rebooted': rebooted})
    create_notification(current_user.id, 'warning', 'Emergency Reboot', f'Emergency reboot completed. {rebooted} VPS rebooted.')
    return jsonify({'success': True, 'rebooted': rebooted})

@app.route('/admin/clear-suspensions', methods=['POST'])
@login_required
@main_admin_required
def admin_clear_suspensions():
    cleared = 0
    vps_list = get_all_vps()

    for vps in vps_list:
        if vps['suspended']:
            history = vps.get('suspension_history', [])
            history.append({
                'time': datetime.now().isoformat(),
                'reason': 'Suspension cleared by admin',
                'by': current_user.username
            })
            update_vps(vps['id'], suspended=0, status='stopped', suspended_reason=None, suspension_history=history)
            cleared += 1
            create_notification(vps['user_id'], 'success', 'VPS Unsuspended', f'Your VPS {vps["container_name"]} has been unsuspended.')

    log_activity(current_user.id, 'clear_suspensions', 'system', None, {'cleared': cleared})
    return jsonify({'success': True, 'cleared': cleared})

@app.route('/admin/reset-ports', methods=['POST'])
@login_required
@main_admin_required
def admin_reset_ports():
    recreated = 0
    vps_list = get_all_vps()

    for vps in vps_list:
        try:
            count = run_sync(recreate_port_forwards(vps['container_name']))
            recreated += count
        except Exception as e:
            logger.error(f"Port reset failed for {vps['container_name']}: {e}")

    log_activity(current_user.id, 'reset_ports', 'system', None, {'recreated': recreated})
    return jsonify({'success': True, 'recreated': recreated})

@app.route('/admin/node/<int:node_id>')
@login_required
@admin_required
def admin_node_get(node_id):
    node = get_node(node_id)
    if not node:
        return jsonify({'error': 'Node not found'}), 404

    return jsonify(node)

@app.route('/admin/nodes/<int:node_id>/check')
@login_required
@admin_required
def admin_node_check(node_id):
    try:
        node = get_node(node_id)
        if not node:
            return jsonify({'success': False, 'error': 'Node not found'}), 404

        logger.info(f"Checking node {node_id}: {node['name']}")

        # Get node status
        try:
            status = run_sync(get_node_status(node_id))
            logger.info(f"Node {node_id} status: {status.get('status', 'unknown')}")
        except Exception as e:
            logger.error(f"Failed to get status for node {node_id}: {e}")
            status = {'status': 'Error', 'online': False}

        # Get host stats
        try:
            stats = run_sync(get_host_stats(node_id))
            logger.info(f"Node {node_id} stats retrieved successfully")
        except Exception as e:
            logger.error(f"Failed to get stats for node {node_id}: {e}")
            stats = {"cpu": 0.0, "ram": {'percent': 0.0}, "disk": {'percent': 'Unknown'}, "uptime": "Unknown"}

        # Get VPS count
        try:
            vps_count = get_current_vps_count(node_id)
        except Exception as e:
            logger.error(f"Failed to get VPS count for node {node_id}: {e}")
            vps_count = 0

        # Get storage pools
        try:
            pools = run_sync(execute_lxc("", "storage list", node_id=node_id, timeout=10))
        except Exception as e:
            logger.debug(f"Failed to get storage pools for node {node_id}: {e}")
            pools = None

        # Get networks
        try:
            networks = run_sync(execute_lxc("", "network list", node_id=node_id, timeout=10))
        except Exception as e:
            logger.debug(f"Failed to get networks for node {node_id}: {e}")
            networks = None

        return jsonify({
            'success': True,
            'id': node['id'],
            'name': node['name'],
            'status': status,
            'online': status.get('online', False),
            'stats': stats,
            'vps_count': vps_count,
            'total_vps': node['total_vps'],
            'pools': pools,
            'networks': networks,
            'ip_addresses': node.get('ip_addresses', []),
            'ip_aliases': node.get('ip_aliases', [])
        })

    except Exception as e:
        logger.error(f"Error checking node {node_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': str(e)}), 500

@app.route('/admin/nodes/<int:node_id>/view')
@login_required
@admin_required
def admin_node_view(node_id):
    """Node details. Renders from the database immediately — the slow parts
    (status, host stats, system info, per-VPS stats) are loaded by AJAX from
    /admin/nodes/<id>/view/live and /view/vps-live."""
    try:
        node = get_node(node_id)
        if not node:
            flash('Node not found', 'danger')
            return redirect(url_for('admin_nodes'))

        online = (node.get('status') or '').lower() == 'online'
        status = {'status': 'Checking...', 'online': online, 'pending': True}
        stats = {'cpu': 0, 'ram': {'percent': 0, 'used': 0, 'total': 0},
                 'disk': {'percent': '0%', 'used': '0', 'total': '0'}, 'uptime': '—'}
        vps_count = get_current_vps_count(node_id)

        with get_db() as conn:
            cur = conn.cursor()
            cur.execute('SELECT * FROM vps WHERE node_id = ? ORDER BY created_at DESC', (node_id,))
            vps_list = [dict(row) for row in cur.fetchall()]
        for v in vps_list:
            v['live_status'] = 'suspended' if is_vps_suspended(v) else (v.get('status') or 'unknown')

        return render_template('admin/node_view.html',
                               panel_name=get_setting('site_name', 'HVM PANEL'),
                               node=node, status=status, stats=stats,
                               vps_count=vps_count, vps_list=vps_list,
                               system_info={}, pools=None, networks=None,
                               is_proxmox=is_proxmox_node(node))
    except Exception as e:
        logger.error(f"Error viewing node {node_id}: {e}", exc_info=True)
        flash(f'Error loading node details: {str(e)}', 'danger')
        return redirect(url_for('admin_nodes'))


def _node_system_info(node):
    """Kernel / OS / CPU / memory / disk text for a node (runs in a worker thread)."""
    info = {}
    cmds = {
        'kernel': 'uname -r',
        'os_details': "grep -E 'PRETTY_NAME|^VERSION=' /etc/os-release",
        'cpu_details': "lscpu | grep -E 'Model name|^CPU\\(s\\)|Thread|Core|Socket|MHz'",
        'memory_details': "free -h | grep -E 'Mem|Swap'",
        'disk_details': "df -h | grep -E '^/dev/'",
    }

    def run(item):
        key, cmd = item
        try:
            if node.get('is_local'):
                r = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=6)
                out = r.stdout.strip() if r.returncode == 0 else ''
            else:
                o, _e, rc = node_shell(node, cmd, timeout=12)
                out = o.strip() if rc == 0 else ''
            return key, out or 'N/A'
        except Exception:
            return key, 'N/A'

    for key, val in _parallel_map(run, list(cmds.items()), workers=5):
        info[key] = val
    if not node.get('is_local'):
        try:
            r = requests.get(f"{node['url']}/api/info", headers={"X-API-Key": node["api_key"]},
                             timeout=8, verify=bool(node.get('verify_ssl', 1)))
            if r.status_code == 200:
                j = r.json()
                info['version'] = j.get('version', 'N/A')
                info['python_version'] = j.get('python_version', 'N/A')
        except Exception:
            pass
    return info


@app.route('/admin/nodes/<int:node_id>/view/live')
@login_required
@admin_required
def admin_node_view_live(node_id):
    """Everything slow on the node page, in one parallel call."""
    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404

    if is_proxmox_node(node):
        st_ = {'status': node.get('status'), 'online': (node.get('status') or '').lower() == 'online'}
        stats_, si_ = {}, {}
        try:
            api = ProxmoxAPI.for_node(node, timeout=8)
            pn = pve_node_name(node, api)
            d = api.get(f"/nodes/{pn}/status") or {}
            mem = d.get('memory') or {}; root = d.get('rootfs') or {}; cpuinfo = d.get('cpuinfo') or {}
            mu, mt = int(mem.get('used') or 0), int(mem.get('total') or 0)
            ru, rt = int(root.get('used') or 0), int(root.get('total') or 0)
            up = int(d.get('uptime') or 0)
            la = d.get('loadavg') or []
            stats_ = {'cpu': round(float(d.get('cpu') or 0) * 100, 1),
                      'ram': {'percent': round(mu * 100 / mt, 1) if mt else 0, 'used': mu // 1048576, 'total': mt // 1048576},
                      'disk': {'percent': f"{round(ru * 100 / rt, 1) if rt else 0}%", 'used': _fmt_bytes(ru), 'total': _fmt_bytes(rt)},
                      'uptime': f"{up // 86400}d {up % 86400 // 3600}h {up % 3600 // 60}m",
                      'load_average': la}
            st_.update(online=True, status='Online')
            si_ = {'kernel': d.get('current-kernel', {}).get('release') or '—',
                   'os_details': 'Proxmox VE ' + str(d.get('pveversion') or ''),
                   'cpu_details': f"{cpuinfo.get('model', '')}\nCPU(s): {cpuinfo.get('cpus', '')}  Sockets: {cpuinfo.get('sockets', '')}",
                   'memory_details': f"RAM  {_fmt_bytes(mu)} / {_fmt_bytes(mt)}   Swap {_fmt_bytes(int((d.get('swap') or {}).get('used') or 0))} / {_fmt_bytes(int((d.get('swap') or {}).get('total') or 0))}",
                   'disk_details': f"rootfs {_fmt_bytes(ru)} / {_fmt_bytes(rt)}   load {' '.join(str(x) for x in la)}   IO delay {round(float(d.get('wait') or 0) * 100, 2)}%"}
        except Exception as e:
            logger.warning(f"[PVE] node stats failed: {e}")
            st_.update(online=False, status='Offline')
        return jsonify({'success': True, 'proxmox': True, 'status': st_, 'stats': stats_,
                        'system_info': si_, 'vps_count': get_current_vps_count(node_id)})

    def safe(fn):
        try:
            return fn()
        except Exception as e:
            logger.debug(f"node view live: {e}")
            return None

    def get_status():
        return run_sync(asyncio.wait_for(get_node_status(node_id), timeout=12))

    def get_stats():
        return run_sync(asyncio.wait_for(get_host_stats(node_id), timeout=12))

    def get_pools():
        return run_sync(execute_lxc("", "storage list", node_id=node_id, timeout=10, operation_type="general"))

    def get_nets():
        return run_sync(execute_lxc("", "network list", node_id=node_id, timeout=10, operation_type="general"))

    tasks = [lambda: safe(get_status), lambda: safe(get_stats), lambda: safe(get_pools),
             lambda: safe(get_nets), lambda: safe(lambda: _node_system_info(node))]
    status, stats, pools, networks, system_info = _parallel_map(lambda f: f(), tasks, workers=5)

    status = status or {'status': 'Offline', 'online': False}
    if not stats:
        stats = (status.get('stats') if isinstance(status, dict) else None) or {}
    return jsonify({
        'success': True,
        'status': {'status': status.get('status'), 'online': bool(status.get('online'))},
        'stats': stats,
        'pools': pools if isinstance(pools, str) else None,
        'networks': networks if isinstance(networks, str) else None,
        'system_info': system_info or {},
        'vps_count': get_current_vps_count(node_id),
    })


@app.route('/admin/nodes/<int:node_id>/vps-list')
@login_required
@admin_required
def admin_node_vps_json(node_id):
    """Fast (database only) list of the VPS on a node — used by the node Console picker."""
    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id, container_name, hostname, status, suspended FROM vps '
                    'WHERE node_id = ? ORDER BY created_at DESC', (node_id,))
        rows = [dict(r) for r in cur.fetchall()]
    return jsonify({'success': True, 'proxmox': is_proxmox_node(node), 'vps': [
        {'id': r['id'], 'name': r['hostname'] or r['container_name'],
         'container': r['container_name'], 'status': 'suspended' if r.get('suspended') else (r.get('status') or 'unknown')}
        for r in rows]})


@app.route('/admin/nodes/<int:node_id>/view/vps-live')
@login_required
@admin_required
def admin_node_view_vps_live(node_id):
    """Live status of every VPS on the node (fetched in parallel)."""
    node = get_node(node_id)
    if not node:
        return jsonify({'success': False, 'error': 'Node not found'}), 404
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT * FROM vps WHERE node_id = ?', (node_id,))
        rows = [dict(r) for r in cur.fetchall()]

    def one(v):
        out = {'id': v['id'], 'status': (v.get('status') or 'unknown').lower(), 'cpu': 0.0}
        if is_vps_suspended(v):
            out['status'] = 'suspended'
            return out
        if (v.get('status') or '').lower() in ('installing', 'migrating', 'reinstalling'):
            return out
        try:
            st = run_sync(asyncio.wait_for(get_container_stats(v['container_name'], v['node_id']), timeout=6))
            raw = st.get('status', 'unknown') or 'unknown'
            if '_cached' not in raw and raw not in ('timeout', 'error', 'unknown', 'server_error',
                                                    'circuit_open', 'connection_error'):
                out['status'] = raw
            out['cpu'] = float(st.get('cpu', 0.0) or 0.0)
        except Exception:
            pass
        return out

    return jsonify({'success': True, 'vps': _parallel_map(one, rows, workers=8)})


@app.route('/admin/user/create', methods=['POST'])
@login_required
@admin_required
def admin_user_create():
    username = request.form.get('username')
    email = request.form.get('email')
    password = request.form.get('password')
    is_admin = request.form.get('is_admin') == 'true'
    port_quota = int(request.form.get('port_quota', 5))

    if not username or not email or not password:
        return jsonify({'success': False, 'error': 'Missing fields'}), 400

    if User.get_by_username(username):
        return jsonify({'success': False, 'error': 'Username exists'}), 400

    if User.get_by_email(email):
        return jsonify({'success': False, 'error': 'Email exists'}), 400

    password_hash = generate_password_hash(password)
    api_key = generate_api_key()
    now = datetime.now().isoformat()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('''INSERT INTO users
            (username, email, password_hash, is_admin, created_at, last_login, api_key, preferences)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)''',
            (username, email, password_hash, 1 if is_admin else 0, now, now, api_key, '{}'))
        user_id = cur.lastrowid

        if port_quota > 0:
            cur.execute('INSERT INTO port_allocations (user_id, allocated_ports, used_ports, updated_at) VALUES (?, ?, ?, ?)',
                       (user_id, port_quota, 0, now))

        conn.commit()

    log_activity(current_user.id, 'create_user', 'user', str(user_id), {'username': username})
    create_notification(user_id, 'success', 'Welcome!', f'Your account has been created by an administrator.')
    return jsonify({'success': True, 'user_id': user_id})

@app.route('/admin/user/<int:user_id>/regenerate-api', methods=['POST'])
@login_required
@admin_required
def admin_user_regenerate_api(user_id):
    new_key = generate_api_key()

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET api_key = ? WHERE id = ?', (new_key, user_id))
        conn.commit()

    log_activity(current_user.id, 'regenerate_user_api', 'user', str(user_id))
    create_notification(user_id, 'warning', 'API Key Regenerated', 'Your API key has been regenerated by an administrator.')
    return jsonify({'success': True, 'api_key': new_key})

@app.route('/admin/users/<int:user_id>/reset-password', methods=['POST'])
@login_required
@admin_required
def admin_user_reset_password(user_id):
    password = request.form.get('password')

    if not password or len(password) < 8:
        return jsonify({'success': False, 'error': 'Invalid password'}), 400

    password_hash = generate_password_hash(password)

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('UPDATE users SET password_hash = ? WHERE id = ?', (password_hash, user_id))
        conn.commit()

    log_activity(current_user.id, 'reset_user_password', 'user', str(user_id))
    create_notification(user_id, 'warning', 'Password Reset', 'Your password has been reset by an administrator.')
    return jsonify({'success': True})

@app.route('/share/vps/<int:vps_id>', methods=['POST'])
@login_required
def share_vps(vps_id):
    """Share VPS access with another user"""
    try:
        logger.info(f"=== Share VPS Request: VPS ID {vps_id}, User {current_user.id} ===")

        vps = get_vps_by_id(vps_id)
        if not vps:
            logger.error(f"VPS {vps_id} not found")
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        if vps['user_id'] != current_user.id:
            logger.error(f"Access denied: VPS owner is {vps['user_id']}, requester is {current_user.id}")
            return jsonify({'success': False, 'error': 'Access denied - you are not the owner'}), 403

        # Get username from form data or JSON
        username = request.form.get('username') or (request.json.get('username') if request.is_json else None)
        if not username:
            logger.error("No username provided")
            return jsonify({'success': False, 'error': 'Username required'}), 400

        logger.info(f"Attempting to share with username: {username}")

        # Find user by username
        user = User.get_by_username(username)
        if not user:
            logger.error(f"User '{username}' not found")
            return jsonify({'success': False, 'error': f'User "{username}" not found'}), 404

        logger.info(f"Found user: {user.username} (ID: {user.id})")

        # Check if trying to share with self
        if user.id == current_user.id:
            logger.error("Attempted to share with self")
            return jsonify({'success': False, 'error': 'Cannot share with yourself'}), 400

        # Get current shared_with list
        shared_with = vps.get('shared_with', []) or []
        if not isinstance(shared_with, list):
            shared_with = []

        logger.info(f"Current shared_with list: {shared_with}")

        # Check if already shared
        if str(user.id) in [str(uid) for uid in shared_with]:
            logger.warning(f"VPS already shared with user {user.id}")
            return jsonify({'success': False, 'error': f'VPS already shared with {username}'}), 400

        # Add user to shared list
        shared_with.append(str(user.id))
        logger.info(f"New shared_with list: {shared_with}")

        # Update VPS
        logger.info(f"Calling update_vps with shared_with={shared_with}")
        update_vps(vps_id, shared_with=shared_with)

        # Verify the update
        updated_vps = get_vps_by_id(vps_id)
        logger.info(f"After update, shared_with in DB: {updated_vps.get('shared_with', [])}")

        # Log and notify
        log_activity(current_user.id, 'share_vps', 'vps', str(vps_id), {'shared_with': user.id, 'username': username})
        create_notification(user.id, 'info', 'VPS Shared', f'{current_user.username} shared VPS {vps["container_name"]} with you.')

        logger.info(f"Successfully shared VPS {vps_id} with user {user.id} ({username})")
        return jsonify({'success': True, 'message': f'VPS shared with {username}'})

    except Exception as e:
        logger.error(f"Error sharing VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': f'Failed to share VPS: {str(e)}'}), 500

@app.route('/unshare/vps/<int:vps_id>', methods=['POST'])
@login_required
def unshare_vps(vps_id):
    """Remove VPS access from a user"""
    try:
        vps = get_vps_by_id(vps_id)
        if not vps:
            return jsonify({'success': False, 'error': 'VPS not found'}), 404

        if vps['user_id'] != current_user.id:
            return jsonify({'success': False, 'error': 'Access denied - you are not the owner'}), 403

        # Get user_id from form data or JSON
        user_id = request.form.get('user_id') or request.json.get('user_id') if request.is_json else None
        if not user_id:
            return jsonify({'success': False, 'error': 'User ID required'}), 400

        # Get current shared_with list
        shared_with = vps.get('shared_with', []) or []
        if not isinstance(shared_with, list):
            shared_with = []

        # Convert to string for comparison
        user_id_str = str(user_id)

        # Check if user is in shared list
        if user_id_str not in [str(uid) for uid in shared_with]:
            return jsonify({'success': False, 'error': 'VPS not shared with this user'}), 400

        # Remove user from shared list
        shared_with = [uid for uid in shared_with if str(uid) != user_id_str]
        update_vps(vps_id, shared_with=shared_with)

        # Log and notify
        log_activity(current_user.id, 'unshare_vps', 'vps', str(vps_id), {'unshared': user_id})
        create_notification(int(user_id), 'info', 'VPS Unshared', f'{current_user.username} removed your access to VPS {vps["container_name"]}.')

        logger.info(f"VPS {vps_id} unshared from user {user_id} by {current_user.id}")
        return jsonify({'success': True, 'message': 'Access removed successfully'})

    except Exception as e:
        logger.error(f"Error unsharing VPS {vps_id}: {e}", exc_info=True)
        return jsonify({'success': False, 'error': f'Failed to remove access: {str(e)}'}), 500

# ============================================================================
# API Routes
# ============================================================================
@app.route('/api/ping', methods=['GET'])
def api_ping():
    api_key = request.args.get('api_key')
    if not api_key:
        return jsonify({'error': 'API key required'}), 401

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id FROM nodes WHERE api_key = ?', (api_key,))
        node = cur.fetchone()

    if not node:
        return jsonify({'error': 'Invalid API key'}), 401

    return jsonify({'status': 'ok', 'time': datetime.now().isoformat()})

@app.route('/api/execute', methods=['POST'])
def api_execute():
    api_key = request.args.get('api_key')
    if not api_key:
        return jsonify({'error': 'API key required'}), 401

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id FROM nodes WHERE api_key = ?', (api_key,))
        node = cur.fetchone()

    if not node:
        return jsonify({'error': 'Invalid API key'}), 401

    data = request.get_json()
    command = data.get('command')

    if not command:
        return jsonify({'error': 'Command required'}), 400

    try:
        cmd = shlex.split(command)
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120)

        return jsonify({
            'stdout': proc.stdout,
            'stderr': proc.stderr,
            'returncode': proc.returncode
        })
    except subprocess.TimeoutExpired:
        return jsonify({'error': 'Command timed out'}), 504
    except Exception as e:
        return jsonify({'error': str(e)}), 500

@app.route('/api/get_host_stats', methods=['GET'])
def api_get_host_stats():
    api_key = request.args.get('api_key')
    if not api_key:
        return jsonify({'error': 'API key required'}), 401

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id FROM nodes WHERE api_key = ?', (api_key,))
        node = cur.fetchone()

    if not node:
        return jsonify({'error': 'Invalid API key'}), 401

    return jsonify({
        'cpu': get_host_cpu_usage(),
        'ram': get_host_ram_usage(),
        'disk': get_host_disk_usage(),
        'uptime': get_host_uptime(),
        'cpu_cores': os.cpu_count()
    })

@app.route('/api/get_container_stats', methods=['POST'])
def api_get_container_stats():
    api_key = request.args.get('api_key')
    if not api_key:
        return jsonify({'error': 'API key required'}), 401

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute('SELECT id FROM nodes WHERE api_key = ?', (api_key,))
        node = cur.fetchone()

    if not node:
        return jsonify({'error': 'Invalid API key'}), 401

    data = request.get_json()
    container = data.get('container')

    if not container:
        return jsonify({'error': 'Container name required'}), 400

    try:
        status = run_sync(get_container_status(container, node['id']))
        cpu = run_sync(get_container_cpu_pct_local(container, node['id']))
        ram = run_sync(get_container_ram_local(container, node['id']))
        disk = run_sync(get_container_disk_local(container, node['id']))
        uptime = run_sync(get_container_uptime_local(container, node['id']))
        processes = run_sync(get_container_processes_local(container, node['id']))
        network = run_sync(get_container_network_local(container, node['id']))

        return jsonify({
            'status': status,
            'cpu': cpu,
            'ram': ram,
            'disk': disk,
            'uptime': uptime,
            'processes': processes,
            'network': network,
            'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0}  # Default load average
        })
    except Exception as e:
        return jsonify({'error': str(e)}), 500

# ============================================================================
# Enhanced Performance Monitoring Functions
# ============================================================================

async def get_enhanced_network_stats_safe(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get detailed network statistics with better error handling"""
    try:
        # Check circuit breaker for remote nodes
        if node_id and is_node_circuit_open(node_id):
            logger.info(f"Circuit breaker open for node {node_id}, skipping enhanced network stats")
            return {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0}

        return await get_enhanced_network_stats(container_name, node_id)
    except Exception as e:
        logger.warning(f"Enhanced network stats failed for {container_name}: {e}")
        if node_id:
            record_node_failure(node_id)
        return {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0}

async def get_disk_io_stats_safe(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get disk I/O statistics with better error handling"""
    try:
        # Check circuit breaker for remote nodes
        if node_id and is_node_circuit_open(node_id):
            logger.info(f"Circuit breaker open for node {node_id}, skipping disk I/O stats")
            return {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}

        return await get_disk_io_stats(container_name, node_id)
    except Exception as e:
        logger.warning(f"Disk I/O stats failed for {container_name}: {e}")
        if node_id:
            record_node_failure(node_id)
        return {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}

async def get_system_info_safe(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get system information with better error handling"""
    try:
        # Check circuit breaker for remote nodes
        if node_id and is_node_circuit_open(node_id):
            logger.info(f"Circuit breaker open for node {node_id}, skipping system info")
            return {'processes': 0, 'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0}}

        return await get_system_info(container_name, node_id)
    except Exception as e:
        logger.warning(f"System info failed for {container_name}: {e}")
        if node_id:
            record_node_failure(node_id)
        return {'processes': 0, 'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0}}

async def get_enhanced_network_stats(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get detailed network statistics"""
    try:
        # Get network interface stats with shorter timeout
        result = await execute_lxc(
            container_name,
            f"exec {container_name} -- cat /proc/net/dev",
            node_id=node_id,
            timeout=3,  # Reduced from 5 to 3 seconds
            operation_type="stats"
        )

        network_data = {'interfaces': {}, 'total_rx': 0, 'total_tx': 0, 'rx_rate': 0, 'tx_rate': 0}

        for line in result.split('\n')[2:]:  # Skip header lines
            if ':' in line:
                parts = line.split(':')
                if len(parts) >= 2:
                    interface = parts[0].strip()
                    stats = parts[1].split()

                    if len(stats) >= 9 and interface != 'lo':  # Skip loopback
                        try:
                            rx_bytes = int(stats[0])
                            tx_bytes = int(stats[8])

                            network_data['interfaces'][interface] = {
                                'rx_bytes': rx_bytes,
                                'tx_bytes': tx_bytes,
                                'rx_packets': int(stats[1]) if len(stats) > 1 else 0,
                                'tx_packets': int(stats[9]) if len(stats) > 9 else 0,
                                'rx_errors': int(stats[2]) if len(stats) > 2 else 0,
                                'tx_errors': int(stats[10]) if len(stats) > 10 else 0
                            }

                            network_data['total_rx'] += rx_bytes
                            network_data['total_tx'] += tx_bytes
                        except (ValueError, IndexError) as e:
                            logger.warning(f"Error parsing network stats for interface {interface}: {e}")
                            continue

        # Format for display
        network_data['rx'] = format_bytes(network_data['total_rx'])
        network_data['tx'] = format_bytes(network_data['total_tx'])

        return network_data

    except Exception as e:
        logger.error(f"Error getting network stats for {container_name}: {e}")
        return {'rx': '0 B', 'tx': '0 B', 'total_rx': 0, 'total_tx': 0}

async def get_disk_io_stats(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get disk I/O statistics"""
    try:
        # Get disk I/O stats from /proc/diskstats with shorter timeout
        result = await execute_lxc(
            container_name,
            f"exec {container_name} -- cat /proc/diskstats",
            node_id=node_id,
            timeout=3,  # Reduced from 5 to 3 seconds
            operation_type="stats"
        )

        total_read = 0
        total_write = 0

        for line in result.split('\n'):
            if not line.strip():
                continue

            parts = line.split()
            if len(parts) >= 14:
                try:
                    # Skip loop devices and partitions
                    device = parts[2]
                    if not device.startswith('loop') and not device[-1].isdigit():
                        read_sectors = int(parts[5])
                        write_sectors = int(parts[9])

                        # Convert sectors to bytes (assuming 512 bytes per sector)
                        total_read += read_sectors * 512
                        total_write += write_sectors * 512
                except (ValueError, IndexError) as e:
                    logger.warning(f"Error parsing disk stats line: {line.strip()}: {e}")
                    continue

        return {
            'read_bytes': total_read,
            'write_bytes': total_write,
            'read': format_bytes(total_read),
            'write': format_bytes(total_write)
        }

    except Exception as e:
        logger.error(f"Error getting disk I/O stats for {container_name}: {e}")
        return {'read': '0 B', 'write': '0 B', 'read_bytes': 0, 'write_bytes': 0}

async def get_system_info(container_name: str, node_id: Optional[int] = None) -> Dict:
    """Get system information like process count and load average"""
    try:
        # Get process count with proper command escaping
        proc_result = await execute_lxc(
            container_name,
            f"exec {container_name} -- sh -c 'ps aux | wc -l'",
            node_id=node_id,
            timeout=3,  # Reduced from 5 to 3 seconds
            operation_type="stats"
        )
        process_count = max(0, int(proc_result.strip()) - 1)  # Subtract header line, ensure non-negative

        # Get load average with shorter timeout
        load_result = await execute_lxc(
            container_name,
            f"exec {container_name} -- cat /proc/loadavg",
            node_id=node_id,
            timeout=3,  # Reduced from 5 to 3 seconds
            operation_type="stats"
        )
        load_parts = load_result.strip().split()
        load_avg = {
            '1min': float(load_parts[0]) if len(load_parts) > 0 and load_parts[0].replace('.', '').isdigit() else 0.0,
            '5min': float(load_parts[1]) if len(load_parts) > 1 and load_parts[1].replace('.', '').isdigit() else 0.0,
            '15min': float(load_parts[2]) if len(load_parts) > 2 and load_parts[2].replace('.', '').isdigit() else 0.0
        }

        return {
            'processes': process_count,
            'load_average': load_avg
        }

    except Exception as e:
        logger.error(f"Error getting system info for {container_name}: {e}")
        return {'processes': 0, 'load_average': {'1min': 0.0, '5min': 0.0, '15min': 0.0}}

def format_bytes(bytes_value: int) -> str:
    """Format bytes to human readable format"""
    if not bytes_value:
        return '0 B'
    for unit in ['B', 'KB', 'MB', 'GB', 'TB']:
        if bytes_value < 1024.0:
            return f"{bytes_value:.1f} {unit}"
        bytes_value /= 1024.0
    return f"{bytes_value:.1f} PB"

def store_vps_metrics_safe(vps_id: int, stats: Dict):
    """Store VPS metrics in database safely without blocking"""
    try:
        store_vps_metrics(vps_id, stats)
    except Exception as e:
        logger.error(f"Error in background metrics storage for VPS {vps_id}: {e}")

def store_vps_metrics(vps_id: int, stats: Dict):
    """Store VPS metrics in database for historical data"""
    try:
        with get_db() as conn:
            cur = conn.cursor()

            # Create metrics table if it doesn't exist (only once)
            cur.execute('''CREATE TABLE IF NOT EXISTS vps_metrics (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                vps_id INTEGER NOT NULL,
                timestamp DATETIME NOT NULL,
                cpu_percent REAL,
                ram_used INTEGER,
                ram_total INTEGER,
                ram_percent REAL,
                disk_used INTEGER,
                disk_total INTEGER,
                disk_percent REAL,
                network_rx INTEGER,
                network_tx INTEGER,
                disk_read INTEGER,
                disk_write INTEGER,
                processes INTEGER,
                load_1min REAL,
                load_5min REAL,
                load_15min REAL,
                FOREIGN KEY (vps_id) REFERENCES vps (id)
            )''')

            # Create index for faster queries (only once)
            cur.execute('CREATE INDEX IF NOT EXISTS idx_vps_metrics_vps_timestamp ON vps_metrics(vps_id, timestamp)')

            # Parse disk percentage safely
            disk_percent = 0.0
            try:
                disk_pct_str = stats.get('disk', {}).get('use_percent', '0%')
                if isinstance(disk_pct_str, str):
                    disk_percent = float(disk_pct_str.replace('%', ''))
                else:
                    disk_percent = float(disk_pct_str)
            except (ValueError, TypeError):
                disk_percent = 0.0

            # Insert current metrics with safe data extraction
            cur.execute('''INSERT INTO vps_metrics
                (vps_id, timestamp, cpu_percent, ram_used, ram_total, ram_percent,
                 disk_used, disk_total, disk_percent, network_rx, network_tx,
                 disk_read, disk_write, processes, load_1min, load_5min, load_15min)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)''',
                (
                    vps_id,
                    datetime.now().isoformat(),
                    float(stats.get('cpu', 0)),
                    int(stats.get('ram', {}).get('used', 0)),
                    int(stats.get('ram', {}).get('total', 0)),
                    float(stats.get('ram', {}).get('pct', 0)),
                    int(stats.get('disk', {}).get('used_bytes', 0)),
                    int(stats.get('disk', {}).get('total_bytes', 0)),
                    disk_percent,
                    int(stats.get('network', {}).get('total_rx', 0)),
                    int(stats.get('network', {}).get('total_tx', 0)),
                    int(stats.get('disk_io', {}).get('read_bytes', 0)),
                    int(stats.get('disk_io', {}).get('write_bytes', 0)),
                    int(stats.get('processes', 0)),
                    float(stats.get('load_average', {}).get('1min', 0.0)),
                    float(stats.get('load_average', {}).get('5min', 0.0)),
                    float(stats.get('load_average', {}).get('15min', 0.0))
                ))

            conn.commit()

            # Clean up old metrics periodically (only every 10th call to reduce overhead)
            import random
            if random.randint(1, 10) == 1:  # 10% chance to run cleanup
                try:
                    cur.execute('''DELETE FROM vps_metrics
                        WHERE vps_id = ? AND timestamp < datetime('now', '-24 hours')''',
                        (vps_id,))
                    conn.commit()
                    logger.debug(f"Cleaned up old metrics for VPS {vps_id}")
                except Exception as cleanup_e:
                    # ক্লিনআপের সময় Foreign Key এরর আসলে স্কিপ করবে
                    if "FOREIGN KEY constraint failed" in str(cleanup_e):
                        logger.info(f"VPS {vps_id} deleted during cleanup. Skipping.")
                        return
                    logger.warning(f"Error cleaning up old metrics for VPS {vps_id}: {cleanup_e}")

    except Exception as e:
        # মেইন ইনসার্ট বা অন্য কোথাও Foreign Key এরর আসলে এখানে হ্যান্ডেল হবে
        if "FOREIGN KEY constraint failed" in str(e):
            logger.info(f"VPS {vps_id} has been deleted. Skipping metrics storage.")
            return  # ক্র্যাশ না করে শান্তভাবে ফাংশন থেকে বের হয়ে যাবে
        else:
            logger.error(f"Error storing metrics for VPS {vps_id}: {e}")

def get_vps_metrics_history(vps_id: int, time_range: str, limit: int) -> List[Dict]:
    """Get historical metrics from database"""
    try:
        with get_db() as conn:
            cur = conn.cursor()

            # Calculate time filter based on range
            time_filters = {
                '1m': "datetime('now', '-1 minutes')",
                '5m': "datetime('now', '-5 minutes')",
                '10m': "datetime('now', '-10 minutes')",
                '30m': "datetime('now', '-30 minutes')",
                '1h': "datetime('now', '-1 hours')",
                '6h': "datetime('now', '-6 hours')",
                '24h': "datetime('now', '-24 hours')"
            }

            time_filter = time_filters.get(time_range, time_filters['1h'])

            cur.execute(f'''SELECT timestamp, cpu_percent, ram_percent, disk_percent,
                network_rx, network_tx, disk_read, disk_write, processes,
                load_1min, load_5min, load_15min
                FROM vps_metrics
                WHERE vps_id = ? AND timestamp >= {time_filter}
                ORDER BY timestamp DESC
                LIMIT ?''', (vps_id, limit))

            rows = cur.fetchall()

            metrics = []
            for row in rows:
                metrics.append({
                    'timestamp': row[0],
                    'cpu': row[1],
                    'ram': row[2],
                    'disk': row[3],
                    'network_rx': row[4],
                    'network_tx': row[5],
                    'disk_read': row[6],
                    'disk_write': row[7],
                    'processes': row[8],
                    'load_1min': row[9],
                    'load_5min': row[10],
                    'load_15min': row[11]
                })

            return list(reversed(metrics))  # Return in chronological order

    except Exception as e:
        logger.error(f"Error getting metrics history for VPS {vps_id}: {e}")
        return []

def get_limit_for_range(time_range: str) -> int:
    """Get appropriate limit for time range"""
    limits = {
        '1m': 60,      # 1 point per second
        '5m': 150,     # 1 point per 2 seconds
        '10m': 200,    # 1 point per 3 seconds
        '30m': 300,    # 1 point per 6 seconds
        '1h': 360,     # 1 point per 10 seconds
        '6h': 720,     # 1 point per 30 seconds
        '24h': 1440    # 1 point per minute
    }
    return limits.get(time_range, 360)

# ============================================================================
# Resource Monitor Thread
# ============================================================================
resource_monitor_active = True

def resource_monitor():
    global resource_monitor_active
    backup_interval = AUTO_BACKUP_INTERVAL
    last_backup = time.time()
    last_stats_update = time.time()
    stats_cache = {}

    while resource_monitor_active:
        try:
            current_time = time.time()

            if current_time - last_stats_update >= 60:
                nodes = get_nodes()
                for node in nodes:
                    try:
                        stats = run_sync(get_host_stats(node['id']))
                        stats_cache[node['id']] = stats

                        cpu = stats.get('cpu', 0)
                        ram = stats.get('ram', {}).get('percent', 0)
                        logger.info(f"Node {node['name']}: CPU {cpu:.1f}%, RAM {ram:.1f}%")

                        cpu_threshold = int(get_setting('cpu_threshold', 90))
                        ram_threshold = int(get_setting('ram_threshold', 90))

                        if cpu > cpu_threshold or ram > ram_threshold:
                            logger.warning(f"Node {node['name']} exceeded thresholds (CPU: {cpu:.1f}%, RAM: {ram:.1f}%).")

                            if socketio:
                                socketio.emit('node_alert', {
                                    'node_id': node['id'],
                                    'node_name': node['name'],
                                    'cpu': cpu,
                                    'ram': ram
                                }, room='admins')

                    except Exception as e:
                        logger.error(f"Error monitoring node {node.get('name', 'Unknown')}: {e}")

                # Log node health summary every minute
                log_node_health_summary()

                # Cleanup expired VPS stats cache every minute
                cleanup_expired_cache()

                # Cleanup old node failures every minute
                cleanup_old_node_failures()

                # Cleanup expired password reset tokens every minute
                cleanup_expired_reset_tokens()

                last_stats_update = current_time

            if int(current_time) % 300 == 0:
                try:
                    vps_list = get_all_vps()
                    for vps in vps_list:
                        if is_vps_whitelisted(vps) or is_vps_suspended(vps):
                            continue

                        if vps['status'] == 'running':
                            try:
                                stats = run_sync(get_container_stats(vps['container_name'], vps['node_id']))
                                cpu = stats.get('cpu', 0)
                                ram = stats.get('ram', {}).get('pct', 0)

                                cpu_threshold = int(get_setting('cpu_threshold', 90))
                                ram_threshold = int(get_setting('ram_threshold', 90))

                                if cpu > cpu_threshold or ram > ram_threshold:
                                    reason = f"Auto-suspended: High resource usage (CPU {cpu:.1f}%, RAM {ram:.1f}%)"
                                    run_sync(execute_lxc(vps['container_name'], f"stop {vps['container_name']} --force", node_id=vps['node_id']))

                                    history = vps['suspension_history']
                                    history.append({
                                        'time': datetime.now().isoformat(),
                                        'reason': reason,
                                        'by': 'Auto Monitor'
                                    })

                                    update_vps(vps['id'], suspended=1, status='stopped',
                                              suspension_history=history, suspended_reason=reason)
                                    logger.info(f"Auto-suspended {vps['container_name']}: {reason}")
                                    log_activity(None, 'auto_suspend', 'vps', str(vps['id']), {'reason': reason})
                                    create_notification(vps['user_id'], 'warning', 'VPS Auto-Suspended',
                                                      f'Your VPS {vps["container_name"]} has been suspended due to high resource usage.')

                                    if socketio:
                                        socketio.emit('vps_suspended', {
                                            'vps_id': vps['id'],
                                            'reason': reason
                                        }, room=f'vps_{vps["id"]}')

                            except Exception as e:
                                logger.error(f"Auto resource check error for {vps['container_name']}: {e}")
                except Exception as e:
                    logger.error(f"Auto resource check error: {e}")

            # Check for expired VPS and auto-suspend them
            if int(current_time) % 600 == 0:  # Check every 10 minutes
                try:
                    with get_db() as conn:
                        cur = conn.cursor()
                        now = datetime.now().isoformat()

                        # Find all VPS that have expired and need auto-suspension
                        cur.execute('''SELECT id, user_id, container_name, node_id, expires_at, expiration_days, hostname
                                      FROM vps
                                      WHERE auto_suspend_enabled = 1
                                      AND suspended = 0
                                      AND expires_at IS NOT NULL
                                      AND expires_at <= ?''', (now,))

                        expired_vps_list = [dict(row) for row in cur.fetchall()]

                        for vps in expired_vps_list:
                            try:
                                # Stop the VPS
                                run_sync(execute_lxc(vps['container_name'], f"stop {vps['container_name']} --force", node_id=vps['node_id']))

                                reason = f"Auto-suspended: VPS expired after {vps['expiration_days']} days"

                                # Update suspension history
                                cur.execute('SELECT suspension_history FROM vps WHERE id = ?', (vps['id'],))
                                history_row = cur.fetchone()
                                history = json.loads(history_row[0]) if history_row and history_row[0] else []
                                history.append({
                                    'time': now,
                                    'reason': reason,
                                    'by': 'Auto Expiration System'
                                })

                                # Update VPS status
                                cur.execute('''UPDATE vps
                                              SET suspended = 1, status = 'stopped',
                                              suspended_reason = ?, suspension_history = ?, updated_at = ?
                                              WHERE id = ?''',
                                           (reason, json.dumps(history), now, vps['id']))
                                conn.commit()

                                logger.info(f"Auto-suspended expired VPS: {vps['container_name']}")
                                log_activity(None, 'auto_suspend_expired', 'vps', str(vps['id']),
                                           {'reason': reason, 'expiration_days': vps['expiration_days']})

                                create_notification(vps['user_id'], 'warning', 'VPS Expired and Suspended',
                                                  f'Your VPS {vps["hostname"]} has been suspended because it expired after {vps["expiration_days"]} days. Contact admin for renewal.')

                                if socketio:
                                    socketio.emit('vps_expired', {
                                        'vps_id': vps['id'],
                                        'container_name': vps['container_name'],
                                        'reason': reason
                                    }, room=f'user_{vps["user_id"]}')

                            except Exception as e:
                                logger.error(f"Failed to auto-suspend expired VPS {vps['container_name']}: {e}")

                        # Send warning notifications for VPS expiring soon (3 days before)
                        warning_date = (datetime.now() + timedelta(days=3)).isoformat()
                        cur.execute('''SELECT id, user_id, container_name, expires_at, expiration_days, hostname
                                      FROM vps
                                      WHERE auto_suspend_enabled = 1
                                      AND suspended = 0
                                      AND expires_at IS NOT NULL
                                      AND expires_at <= ?
                                      AND expires_at > ?''', (warning_date, now))

                        expiring_soon = [dict(row) for row in cur.fetchall()]

                        for vps in expiring_soon:
                            try:
                                expires_dt = datetime.fromisoformat(vps['expires_at'])
                                days_left = (expires_dt - datetime.now()).days

                                create_notification(vps['user_id'], 'info', 'VPS Expiring Soon',
                                                  f'Your VPS {vps["hostname"]} will expire in {days_left} days. Contact admin for renewal.',
                                                  expires_in=86400)  # Notification expires in 1 day

                            except Exception as e:
                                logger.error(f"Failed to send expiration warning for VPS {vps['container_name']}: {e}")

                except Exception as e:
                    logger.error(f"Auto expiration check error: {e}")

            if get_setting('backup_enabled', '1') == '1' and current_time - last_backup > backup_interval:
                backup_name = f"hvm_backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db"
                backup_path = os.path.join('backups', backup_name)
                try:
                    os.makedirs('backups', exist_ok=True)
                    shutil.copy(DATABASE_PATH, backup_path)
                    if os.path.exists(f"{DATABASE_PATH}-wal"):
                        shutil.copy(f"{DATABASE_PATH}-wal", f"{backup_path}-wal")
                    if os.path.exists(f"{DATABASE_PATH}-shm"):
                        shutil.copy(f"{DATABASE_PATH}-shm", f"{backup_path}-shm")
                    logger.info(f"Database backup created: {backup_name}")

                    backup_retention = int(get_setting('backup_retention', '7'))
                    backups = sorted([f for f in os.listdir('backups') if f.endswith('.db')])
                    while len(backups) > backup_retention:
                        old_backup = os.path.join('backups', backups.pop(0))
                        os.remove(old_backup)
                        if os.path.exists(f"{old_backup}-wal"):
                            os.remove(f"{old_backup}-wal")
                        if os.path.exists(f"{old_backup}-shm"):
                            os.remove(f"{old_backup}-shm")
                        logger.info(f"Removed old backup: {old_backup}")

                    last_backup = current_time
                except Exception as e:
                    logger.error(f"Failed to create DB backup: {e}")

            try:
                with get_db() as conn:
                    cur = conn.cursor()
                    cur.execute('DELETE FROM notifications WHERE expires_at IS NOT NULL AND expires_at < ?',
                               (datetime.now().isoformat(),))
                    if cur.rowcount > 0:
                        logger.info(f"Cleaned {cur.rowcount} expired notifications")
            except Exception as e:
                logger.error(f"Failed to clean notifications: {e}")

            time.sleep(30)
        except Exception as e:
            logger.error(f"Error in resource monitor: {e}")
            time.sleep(60)

# ============================================================================
# Error Handlers
# ============================================================================
@app.errorhandler(404)
def not_found_error(error):
    if request.is_json or request.headers.get('Content-Type') == 'application/json':
        return jsonify({'success': False, 'error': 'Not found'}), 404
    return render_template('errors/404.html', panel_name=get_setting('site_name', 'HVM PANEL')), 404

@app.errorhandler(500)
def internal_error(error):
    if request.is_json or request.headers.get('Content-Type') == 'application/json':
        return jsonify({'success': False, 'error': 'Internal server error'}), 500
    return render_template('errors/500.html', panel_name=get_setting('site_name', 'HVM PANEL')), 500

@app.errorhandler(403)
def forbidden_error(error):
    if request.is_json or request.headers.get('Content-Type') == 'application/json':
        return jsonify({'success': False, 'error': 'Forbidden'}), 403
    return render_template('errors/403.html', panel_name=get_setting('site_name', 'HVM PANEL')), 403

@app.errorhandler(401)
def unauthorized_error(error):
    if request.is_json or request.headers.get('Content-Type') == 'application/json':
        return jsonify({'success': False, 'error': 'Unauthorized'}), 401
    flash('Please log in to access this page', 'warning')
    return redirect(url_for('login'))

# ============================================================================
# Static file serving
# ============================================================================
@app.route('/static/<path:filename>')
def serve_static(filename):
    return send_from_directory('static', filename)

@app.route('/favicon.ico')
def favicon():
    favicon_path = get_setting('favicon', '/static/img/favicon.ico')
    if favicon_path.startswith('/static/'):
        return send_from_directory('static', favicon_path.replace('/static/', ''))
    return send_from_directory('static/img', 'favicon.ico')

# ============================================================================
# Health check endpoint
# ============================================================================
@app.route('/health')
def health_check():
    try:
        with get_db() as conn:
            conn.execute('SELECT 1')
        db_status = 'ok'
    except:
        db_status = 'error'

    try:
        lxc_check = subprocess.run(['lxc', '--version'], capture_output=True, text=True, timeout=5)
        lxc_status = 'ok' if lxc_check.returncode == 0 else 'error'
    except:
        lxc_status = 'error'

    return jsonify({
        'status': 'ok',
        'timestamp': datetime.now().isoformat(),
        'database': db_status,
        'lxc': lxc_status,
        'version': PANEL_VERSION,
        'uptime': get_host_uptime()
    })

@app.route('/api/test/vps/<int:vps_id>')
@login_required
def test_vps_data(vps_id):
    """Test endpoint to check VPS data"""
    vps = get_vps_by_id(vps_id)
    if not vps:
        return jsonify({'error': 'VPS not found'}), 404

    return jsonify({
        'vps_id': vps['id'],
        'container_name': vps['container_name'],
        'suspended': vps.get('suspended'),
        'suspended_type': str(type(vps.get('suspended'))),
        'whitelisted': vps.get('whitelisted'),
        'whitelisted_type': str(type(vps.get('whitelisted'))),
        'os_version': vps.get('os_version'),
        'status': vps.get('status'),
        'is_suspended_check': is_vps_suspended(vps),
        'is_whitelisted_check': is_vps_whitelisted(vps)
    })

# ============================================================================
# Template filters
# ============================================================================
@app.template_filter('relative_time')
def relative_time_filter(dt):
    return relativeTime(dt)

@app.template_filter('parse_datetime')
def parse_datetime_filter(dt_string):
    """Parse ISO datetime string to datetime object"""
    if not dt_string:
        return None
    try:
        return datetime.fromisoformat(dt_string)
    except:
        return None

@app.template_filter('json_loads')
def json_loads_filter(s):
    if s:
        try:
            return json.loads(s)
        except:
            return {}
    return {}

@app.template_filter('get_os_icon')
def get_os_icon_filter(icon_name):
    icons = {
        'ubuntu': 'fab fa-ubuntu',
        'debian': 'fab fa-debian',
        'centos': 'fab fa-centos',
        'alpine': 'fas fa-mountain',
        'fedora': 'fab fa-fedora',
        'rocky': 'fas fa-mountain',
        'rockylinux': 'fas fa-mountain',
        'almalinux': 'fab fa-linux',
        'redhat': 'fab fa-redhat',
        'suse': 'fab fa-suse',
        'freebsd': 'fab fa-freebsd',
        'windows': 'fab fa-windows',
        'default': 'fab fa-linux'
    }
    return icons.get(icon_name, icons['default'])

@app.template_filter('format_bytes')
def format_bytes_filter(bytes):
    if not bytes:
        return '0 B'

    bytes = float(bytes)
    for unit in ['B', 'KB', 'MB', 'GB', 'TB']:
        if bytes < 1024.0:
            return f"{bytes:.1f} {unit}"
        bytes /= 1024.0
    return f"{bytes:.1f} PB"

@app.template_filter('truncate')
def truncate_filter(s, length=50):
    if not s:
        return ""

    s = str(s)

    if len(s) <= length:
        return s

    return s[:length] + "..."

# ============================================================================
# NAT SELF-HEALING — auto-remove duplicate / stale DNAT, SNAT and nft rules
# ============================================================================
# Source of truth = the panel database. For every AWS-mode VPS (public IP +
# secondary private IP) the host is made to match exactly ONE owner:
#   DNAT public IP  -> container   (one rule per IP)
#   DNAT private IP -> container   (one rule per IP)
#   SNAT container  -> private IP  (one rule per container)
#   nft hvm_aws_*   -> one table per VPS (stale tables removed)
# Rules that already match are left alone, so healthy traffic is not interrupted.
# Runs after each IP change, every 10 minutes, and once shortly after panel start.
# Rules for IPs the panel does not own are never touched.

_NAT_RECONCILE_LOCK = threading.Lock()

def _nat_owner_entries() -> list:
    """One owner per IP. If two VPS claim the same IP, the first wins and the other is logged."""
    claimed, owners = set(), []
    for v in get_all_vps():
        priv = (v.get('aws_private_ip') or '').strip()
        pub = (v.get('ip_address') or '').strip()
        if not priv or not pub:
            continue
        try:
            ipaddress.IPv4Address(priv)
            ipaddress.IPv4Address(pub)
        except ValueError:
            continue
        if priv in claimed or pub in claimed:
            logger.warning(f"[NAT] {v.get('container_name')}: IP {pub}/{priv} already owned by another VPS, skipped")
            continue
        claimed.update({priv, pub})
        owners.append(v)
    return owners

_NAT_FIX_FUNCS = r'''
iptables_list_dnat() { iptables -t nat -S PREROUTING | awk -v ip="$1" '$4==ip"/32" && /-j DNAT/'; }
iptables_list_snat() { iptables -t nat -S POSTROUTING | awk -v ip="$1" '/-j SNAT/ && $NF==ip'; }

fix_dnat() {
  # $1 = match IP, $2 = wanted rule text ('' = none), $3 = container IP
  local cur; cur=$(iptables_list_dnat "$1")
  [ "$cur" = "$2" ] && return 0
  while read -r r; do [ -n "$r" ] && iptables -t nat ${r/-A/-D} 2>/dev/null; done <<< "$cur"
  [ -n "$3" ] && iptables -t nat -I PREROUTING 1 -d "$1"/32 -j DNAT --to-destination "$3"
  echo "  DNAT $1 -> ${3:-none} (fixed)"
}

fix_snat() {
  # $1 = private IP, $2 = wanted rule text, $3 = container IP, $4 = NIC
  local cur; cur=$(iptables_list_snat "$1")
  [ "$cur" = "$2" ] && return 0
  while read -r r; do [ -n "$r" ] && iptables -t nat ${r/-A/-D} 2>/dev/null; done <<< "$cur"
  [ -n "$3" ] && iptables -t nat -I POSTROUTING 1 -s "$3"/32 -o "$4" -j SNAT --to-source "$1"
  echo "  SNAT ${3:-none} -> $1 (fixed)"
}
'''

_NAT_VPS_BLOCK = r'''
echo "== __NAME__ (__PUB__ / __PRIV__)"
CIP=$(lxc list __NAME__ -c4 --format csv 2>/dev/null | grep -oE '__PFX__\.[0-9]+' | head -n1)
if [ -n "$CIP" ]; then
  WP="-A PREROUTING -d __PRIV__/32 -j DNAT --to-destination $CIP"
  WU="-A PREROUTING -d __PUB__/32 -j DNAT --to-destination $CIP"
  WS="-A POSTROUTING -s $CIP/32 -o $NIC -j SNAT --to-source __PRIV__"
  iptables -C FORWARD -d $CIP -j ACCEPT 2>/dev/null || iptables -I FORWARD 1 -d $CIP -j ACCEPT
  iptables -C FORWARD -s $CIP -j ACCEPT 2>/dev/null || iptables -I FORWARD 1 -s $CIP -j ACCEPT
else
  echo "  container not running, its NAT rules are removed"
  WP=""; WU=""; WS=""
fi
fix_dnat "__PRIV__" "$WP" "$CIP"
fix_dnat "__PUB__" "$WU" "$CIP"
fix_snat "__PRIV__" "$WS" "$CIP" "$NIC"
if [ -n "$CIP" ]; then
  GH=$(lxc exec __NAME__ -- bash -c 'getent hosts "$(hostname)" | awk "NR==1{print \$1}"' 2>/dev/null)
  if [ "$GH" != "__PUB__" ]; then
    lxc exec __NAME__ -- bash -s <<'GHOSTS'
H=$(hostname)
T=$(mktemp)
{ printf '__PUB__\t%s\n' "$H"; grep -vE "^__PUB__[[:space:]]" /etc/hosts | grep -vE "[[:space:]]$H\$"; } > "$T"
cat "$T" > /etc/hosts; rm -f "$T"
GHOSTS
    echo "  guest /etc/hosts: hostname -> __PUB__ (fixed)"
  fi
fi
if [ -n "$CIP" ] && command -v nft >/dev/null 2>&1; then
  TBL="hvm_aws___TBLSUF__"
  if ! nft list table ip $TBL 2>/dev/null | grep -q "dnat to $CIP" \
     || ! nft list table ip $TBL 2>/dev/null | grep -q "ip daddr __PUB__ dnat to $CIP" \
     || ! nft list table ip $TBL 2>/dev/null | grep -q "snat to __PRIV__"; then
    nft delete table ip $TBL 2>/dev/null
    nft -f - <<NFT
table ip $TBL {
    chain pre {
        type nat hook prerouting priority -150; policy accept;
        ip daddr __PRIV__ dnat to $CIP
        ip daddr __PUB__ dnat to $CIP
    }
    chain post {
        type nat hook postrouting priority 90; policy accept;
        ip saddr $CIP oifname "$NIC" snat to __PRIV__
    }
}
NFT
    echo "  nft table $TBL rebuilt"
  fi
  KEEP="$KEEP$TBL "
fi
'''

_NAT_TAIL = r'''
if command -v nft >/dev/null 2>&1; then
  for t in $(nft list tables 2>/dev/null | awk '/^table ip hvm_aws_/{print $3}'); do
    case "$KEEP" in *" $t "*) ;; *) nft delete table ip "$t" 2>/dev/null && echo "  removed stale nft table $t";; esac
  done
fi
if command -v netfilter-persistent >/dev/null 2>&1; then netfilter-persistent save >/dev/null 2>&1
else mkdir -p /etc/iptables && iptables-save > /etc/iptables/rules.v4 2>/dev/null; fi
echo DONE
'''

def _build_nat_reconcile_script(owners: list, prefix: str) -> str:
    parts = ["#!/bin/bash",
             "NIC=$(ip route show default | awk '/default/ {print $5}' | head -n1)",
             "[ -z \"$NIC\" ] && { echo 'no default route'; exit 1; }",
             "KEEP=' '",
             _NAT_FIX_FUNCS]
    for v in owners:
        blk = _NAT_VPS_BLOCK
        blk = blk.replace('__NAME__', v['container_name'])
        blk = blk.replace('__PRIV__', v['aws_private_ip'].strip())
        blk = blk.replace('__PUB__', v['ip_address'].strip())
        blk = blk.replace('__PFX__', prefix)
        blk = blk.replace('__TBLSUF__', v['aws_private_ip'].strip().replace('.', '_'))
        parts.append(blk)
    parts.append(_NAT_TAIL)
    return "\n".join(parts) + "\n"

def _aws_correct_pairs(node, owners: list) -> None:
    """AWS is the source of truth for public<->private pairs. Fix the DB when it disagrees."""
    for v in owners:
        pub = v['ip_address'].strip()
        try:
            ok, aws_priv = _aws_lookup_remote(node, pub)
        except Exception as e:
            logger.warning(f"[NAT] {v['container_name']}: AWS lookup failed: {e}")
            continue
        if not ok:
            continue                      # not an AWS node / metadata unreachable
        if aws_priv is None:
            logger.warning(f"[NAT] {v['container_name']}: {pub} is NOT attached to this instance in AWS")
            continue
        if aws_priv != v['aws_private_ip'].strip():
            logger.warning(f"[NAT] {v['container_name']}: DB private {v['aws_private_ip']} but AWS says "
                           f"{pub} -> {aws_priv}; correcting DB")
            update_vps(v['id'], aws_private_ip=aws_priv)
            v['aws_private_ip'] = aws_priv

def reconcile_nat_rules_all() -> dict:
    """Make every node's NAT state match AWS + the panel database. Safe to call often."""
    if not _NAT_RECONCILE_LOCK.acquire(blocking=False):
        return {'skipped': True}
    result = {}
    try:
        by_node = {}
        for v in _nat_owner_entries():
            by_node.setdefault(v.get('node_id'), []).append(v)
        for node_id, vs in by_node.items():
            node = get_node(node_id)
            if not node:
                continue
            _aws_correct_pairs(node, vs)
            owners = [v for v in _nat_owner_entries() if v.get('node_id') == node_id]
            if not owners:
                continue
            script = _build_nat_reconcile_script(owners, CONTAINER_NAT_RANGE)
            try:
                out, err, rc = node_shell(node, script, 240)
            except Exception as e:
                logger.warning(f"[NAT] node {node_id}: reconcile failed: {e}")
                continue
            healed = [l for l in (out or '').splitlines() if l.strip().startswith(('DNAT', 'SNAT', 'removed', '  '))
                      and ('fixed' in l or 'rebuilt' in l or 'removed' in l)]
            if healed:
                logger.info(f"[NAT] node {node_id}: healed {len(healed)} item(s)")
            result[node_id] = {'rc': rc, 'healed': len(healed)}
    finally:
        _NAT_RECONCILE_LOCK.release()
    return result


# ============================================================================
# Main entry point
# ============================================================================
def ensure_lxc_compat_shim():
    """
    Incus (LXD's actively-maintained fork, and the default on newer
    Debian/Ubuntu) ships only an `incus` binary -- some hosts never had an
    `lxc` binary at all. This panel's code (and several generated host-side
    shell snippets, e.g. the NAT self-healing script) call `lxc ...`
    directly in many places; rather than touching every one of them
    individually, create a one-time `lxc -> incus` compatibility symlink at
    startup if `lxc` is missing but `incus` is present. Incus's CLI is
    subcommand-compatible with LXD's `lxc` for everything this panel uses
    (init/start/stop/config/exec/snapshot/publish/image/query/delete/move).
    No-op on a normal LXD host where `lxc` already exists.
    """
    try:
        if shutil.which("lxc"):
            return
        incus_path = shutil.which("incus")
        if not incus_path:
            logger.warning("[LXC] Neither 'lxc' nor 'incus' found on PATH -- "
                           "container management will fail until one is installed.")
            return
        shim_dir = "/usr/local/bin"
        shim_path = os.path.join(shim_dir, "lxc")
        os.makedirs(shim_dir, exist_ok=True)
        if not os.path.exists(shim_path):
            os.symlink(incus_path, shim_path)
            logger.info(f"[LXC] This host runs Incus, not LXD -- created compatibility "
                       f"symlink {shim_path} -> {incus_path}.")
    except Exception as e:
        logger.warning(f"[LXC] Could not create lxc->incus compatibility shim: {e}")


def ensure_netfilter_persistent(save_after_install: bool = True):
    """
    All the routed-IP / NAT code in this panel (_setup_nat_iptables, the AWS
    DNAT/SNAT host script, configure_routed_ip, etc.) calls
    `netfilter-persistent save` after writing iptables/ip6tables rules, so
    those rules survive a host reboot -- but every one of those call sites
    guards it with `command -v netfilter-persistent` and just silently skips
    saving if the package was never installed. On a fresh host that means
    NAT/forwarding rules for every VPS quietly vanish on the next reboot,
    with nothing in the logs louder than a debug line.

    Installs `netfilter-persistent` (+ `iptables-persistent`, which is what
    actually ships the systemd service + save/restore hooks on Debian/
    Ubuntu) if missing, non-interactively (the package is notorious for
    popping a debconf prompt asking whether to save current rules, which
    would otherwise hang an unattended apt run), then immediately saves the
    rules this host already has -- so NAT/forwarding for VPS already
    configured before this fix is applied gets covered too, not just future
    ones. Runs in a background thread at startup so it never blocks the
    panel from coming up; safe/cheap to call on every startup (no-ops in
    under a second once the package is already present).
    """
    try:
        if shutil.which("netfilter-persistent"):
            if save_after_install:
                subprocess.run(["netfilter-persistent", "save"],
                               capture_output=True, timeout=30)
            return
        if not shutil.which("apt-get"):
            logger.warning(
                "[NAT] 'netfilter-persistent' is not installed and this host has no "
                "'apt-get' to install it with -- iptables/NAT rules for routed IPs will "
                "NOT survive a reboot until it (or an equivalent, e.g. iptables-services "
                "on RHEL/CentOS) is installed manually.")
            return

        logger.info("[NAT] 'netfilter-persistent' not found -- installing it in the "
                    "background so routed-IP NAT rules survive a reboot...")
        env = os.environ.copy()
        env["DEBIAN_FRONTEND"] = "noninteractive"
        # Pre-seed debconf so the install never pauses waiting for a prompt,
        # and so it starts out saving both the v4 and v6 rule sets.
        debconf = (
            "iptables-persistent iptables-persistent/autosave_v4 boolean true\n"
            "iptables-persistent iptables-persistent/autosave_v6 boolean true\n"
            "netfilter-persistent netfilter-persistent/autosave_v4 boolean true\n"
            "netfilter-persistent netfilter-persistent/autosave_v6 boolean true\n"
        )
        try:
            subprocess.run(["debconf-set-selections"], input=debconf, text=True,
                           capture_output=True, timeout=15, env=env)
        except Exception:
            pass  # debconf-set-selections missing is fine -- apt just won't be silent

        subprocess.run(["apt-get", "update", "-y"], capture_output=True,
                       timeout=180, env=env)
        result = subprocess.run(
            ["apt-get", "install", "-y", "iptables-persistent", "netfilter-persistent"],
            capture_output=True, text=True, timeout=300, env=env)

        if shutil.which("netfilter-persistent"):
            logger.info("[NAT] 'netfilter-persistent' installed successfully.")
            if save_after_install:
                # Persist whatever NAT/forward rules already exist on this host
                # right now (routed IPs configured before this installer ran),
                # so they too survive the next reboot, not just future ones.
                subprocess.run(["systemctl", "enable", "netfilter-persistent"],
                               capture_output=True, timeout=15)
                save = subprocess.run(["netfilter-persistent", "save"],
                                      capture_output=True, text=True, timeout=30)
                if save.returncode == 0:
                    logger.info("[NAT] Current iptables/ip6tables rules saved "
                               "(will survive a reboot).")
                else:
                    logger.warning(f"[NAT] 'netfilter-persistent save' failed: "
                                   f"{(save.stderr or save.stdout or '').strip()[:300]}")
        else:
            logger.warning(
                f"[NAT] Failed to install 'netfilter-persistent' automatically: "
                f"{(result.stderr or result.stdout or '').strip()[-300:]} -- "
                f"routed-IP NAT rules will not survive a reboot until it is installed "
                f"manually (apt-get install iptables-persistent)."
            )
    except Exception as e:
        logger.warning(f"[NAT] netfilter-persistent auto-install check failed: {e}")


if __name__ == "__main__":
    ensure_lxc_compat_shim()
    threading.Thread(target=ensure_netfilter_persistent, daemon=True).start()
    threading.Thread(target=lambda: (time.sleep(25), restore_vm_port_forwards()), daemon=True).start()
    def _dns_loop():
        time.sleep(40)
        while True:          # at start, then every 15 minutes (catches VPS that started later)
            try:
                apply_dns_all_vps()
            except Exception:
                pass
            time.sleep(900)
    threading.Thread(target=_dns_loop, daemon=True).start()
    def _nat_loop():
        time.sleep(45)
        while True:          # heal duplicate / stale NAT rules every 10 minutes
            try:
                reconcile_nat_rules_all()
            except Exception as e:
                logger.warning(f"[NAT] periodic reconcile error: {e}")
            time.sleep(600)
    threading.Thread(target=_nat_loop, daemon=True).start()
    init_db()
    migrate_discord_auth()  # Run Discord auth migration
    logger.info(f"{PANEL_NAME} v{PANEL_VERSION} starting...")

    for _sub in ('profiles', 'settings', 'os_icons'):
        os.makedirs(os.path.join(app.config['UPLOAD_FOLDER'], _sub), exist_ok=True)
    os.makedirs('static/img', exist_ok=True)
    os.makedirs('templates', exist_ok=True)
    os.makedirs('templates/admin', exist_ok=True)
    os.makedirs('templates/errors', exist_ok=True)
    os.makedirs('backups', exist_ok=True)

    monitor_thread = threading.Thread(target=resource_monitor, daemon=True)
    monitor_thread.start()

    logger.info(f"Starting server on {HOST}:{PORT}")
    logger.info(f"SocketIO available: {SOCKETIO_AVAILABLE}")

    if DEBUG_MODE:
        if socketio:
            socketio.run(app, host=HOST, port=PORT, debug=True, allow_unsafe_werkzeug=True)
        else:
            app.run(host=HOST, port=PORT, debug=True, threaded=True)
    else:
        # Production mode
        if socketio:
            # Flask-SocketIO has its own production server (eventlet or gevent)
            # which properly handles both HTTP and WebSocket connections
            logger.info("Starting with SocketIO support (production mode)")
            logger.info("Using Flask-SocketIO's built-in production server")
            logger.info("For best performance, ensure eventlet or gevent is installed:")
            logger.info("  pip install eventlet  OR  pip install gevent gevent-websocket")
            socketio.run(app, host=HOST, port=PORT, debug=False, allow_unsafe_werkzeug=True)
        elif HYPERCORN_AVAILABLE and ASGIREF_AVAILABLE:
            # Only use Hypercorn if SocketIO is not available
            from asgiref.wsgi import WsgiToAsgi

            config = HyperConfig()
            config.bind = [f"{HOST}:{PORT}"]
            config.use_reloader = False
            config.errorlog = logging.getLogger('hvm_panel')
            config.accesslog = logging.getLogger('hvm_panel')
            config.workers = 4

            try:
                logger.info("Starting with Hypercorn (ASGI mode, no SocketIO)")
                asgi_app = WsgiToAsgi(app)
                asyncio.run(serve(asgi_app, config))
            except KeyboardInterrupt:
                logger.info("Shutting down...")
                resource_monitor_active = False
                sys.exit(0)
        else:
            logger.warning("Running with Flask development server (not recommended for production)")
            app.run(host=HOST, port=PORT, debug=False, threaded=True)
