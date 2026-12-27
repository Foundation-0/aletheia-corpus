# Sovereign Pantheon & Large-Model Harness

Pure Python stdlib (`-B -O` clean, zero `assert` statements, zero non-Softspace escape hatches) orchestration harness unifying:

- **Control Plane** (`sovereign_harness.control_plane`): wraps `colony-router` (`models.json`, `metrics.sqlite`, `push-signoff.json`), Morpheus-Archon-SM86, Pantheon-80, single-GPU `fcntl.flock` leases (`/dev/shm/colony_rtx3070_gpu.lock`), and strict Neon push-gate enforcement.
- **C11 Verifier & N5 Agent Loop** (`sovereign_harness.c11_verifier`, `sovereign_harness.agent_loop`): AP-5 kernel hygiene scanning, dual-compiler (`gcc -O3` + `clang -O3`) 0-byte stdout parity + ASan/UBSan verification, SHA-256 bit-exact `ReversibleStage` rollback, and bounded repair.
- **Hybrid Transport & Homelab Bridge** (`sovereign_harness.transport`, `sovereign_harness.homelab_bridge`): automatic `local_gpu` / `remote_ssh` / `local_cpu` runtime profile resolution, `SshTunnelManager`, and bounded cluster operations with `dev_workstations` and forbidden-command refusal.
- **Daemon, CLI & Unified Web UI Bridge** (`sovereign_harness.daemon`, `sovereign_harness.cli`, `sovereign_harness.web_bridge`): deterministic JSON CLI (`./sovereign`), control-plane HTTP daemon (`127.0.0.1:8770`), and standalone zero-CDN Web UI / route bridge (`127.0.0.1:8766`).

## Quickstart

```bash
cd [REDACTED_SECRET:unix_home_path]/colony-workflows/sovereign-harness

# 1. Unified status (runtime profile + Archon/Pantheon-80/Router/Gateway/GPU + Homelab summary)
./sovereign status

# 2. Pantheon-80 routing + 1,024-branch IPR orchestration
./sovereign route --goal "C11 AVX2 roofline kernel" --complexity 8 --top-k 5
./sovereign orchestrate --goal "Verify HWM1 parity" --complexity 8

# 3. O(1) Cavity Memory (<= 8 probes verified)
./sovereign memory put --key demo:k1 --value "verified" --domain softspace_highwayman_ipr
./sovereign memory get --key demo:k1

# 4. Colony-Router selection & dispatch
./sovereign select --task-type code --domain programming --objective "Optimize dot kernel" --needs-code
./sovereign dispatch --model deepseek-v4.1-flash-softspace --prompt "Summarize AP-5 rules" --transport local_gateway

# 5. Autonomous C11 verification + N5 rollback & repair loop
./sovereign run-c11 --goal "RMSNorm dot kernel" --out /tmp/sovereign_c11_out --self-test --inject-bug

# 6. Push-gate check (exits non-zero / denies without valid Gemini 4 Neon sign-off)
./sovereign push-check --repo /tmp --cmd "git push origin main"

# 7. Homelab cluster bridge (dispatch defaults to dry-run unless --execute is passed)
./sovereign homelab list
./sovereign homelab jobs --limit 20
./sovereign homelab probe
./sovereign homelab dispatch --host worker1 --job demo-check --cmd "uname -a"
./sovereign homelab harvest --host worker1 --path "~/jobs/demo.log" --lines 40

# 8. HTTP Daemon (127.0.0.1:8770) and Unified Web UI Bridge (127.0.0.1:8766)
./sovereign daemon --host 127.0.0.1 --port 8770
./sovereign web-ui --host 127.0.0.1 --port 8766
```

## Non-Invasive Web UI Integration

`sovereign_harness.web_bridge.attach_sovereign_routes` wraps any `BaseHTTPRequestHandler` subclass (such as `morpheus_pantheon_chat_ui.ChatHandler`) to expose `/api/status`, `/api/route`, `/api/memory/put`, `/api/memory/get`, `/api/c11/run`, `/api/homelab/hosts`, and `/sovereign` without modifying existing routes:

```python
from sovereign_harness.web_bridge import attach_sovereign_routes
WrappedHandler = attach_sovereign_routes(ExistingChatHandler)
```

## Safety Invariants

- **Push Gate**: `git push`, `dev-git.sh push`, and non-dry-run `sync-internal-git.sh` are denied unless a valid, unexpired `Gemini 4 Neon (Medium/High)` receipt exists in `colony-router/push-signoff.json`.
- **Homelab Dry-Run Default**: `./sovereign homelab dispatch` always runs in dry-run mode unless `--execute` is explicitly provided; `dev_workstations` and forbidden commands are unconditionally rejected.
- **Pure-in-Softspace Only**: Zero external non-Softspace runtimes, zero third-party Python dependencies, zero `assert` statements.
