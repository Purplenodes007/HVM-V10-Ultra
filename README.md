# HVM V10 Ultra

HVM VPS Management Panel with a separate remote Node Agent.

## Components

- Panel: Flask-based HVM management panel.
- Node Agent: Remote LXC / Incus management service.
- Installer: Interactive Panel / Node installation.

## Supported Operating Systems

- Ubuntu 22.04 LTS (Jammy Jellyfish)
- Ubuntu 24.04 LTS (Noble Numbat)
- Ubuntu 26.04 LTS (Resolute Raccoon)

Both Panel and Node installers support these Ubuntu LTS releases.

## First Installation Credentials

- Username: admin
- Password: admin123

Change the initial password immediately after first login.

## Node Runtime

The Node Agent automatically detects an installed LXD or Incus runtime.

## Security

Use a strong private API key. Restrict node-agent network access to trusted
panel servers or a private network. Do not expose command execution endpoints
without authentication.
