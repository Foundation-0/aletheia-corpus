#!/usr/bin/env python3
"""Minimal live Baseten Sandbox probe with mandatory finally-block deletion (<$0.05)."""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from pathlib import Path

KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "b10.txt"
API_BASE = "https://api.baseten.co/v1"


def http_json(
    method: str,
    url: str,
    token: str,
    body: dict | None = None,
    timeout: float = 120.0,
) -> tuple[int, dict | str]:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    headers = {"Authorization": f"Bearer {token}"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            try:
                return resp.status, json.loads(raw)
            except ValueError:
                return resp.status, raw
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            return exc.code, json.loads(raw)
        except ValueError:
            return exc.code, raw


def main() -> int:
    api_key = KEY_PATH.read_text(encoding="utf-8-sig").strip()
    t0 = time.monotonic()

    # 1. Mint sandbox token
    sc, tok_body = http_json("POST", f"{API_BASE}/token", api_key, {"scopes": ["sandboxes"]})
    if sc != 200 or not isinstance(tok_body, dict) or "token" not in tok_body:
        print(json.dumps({"error": "token_mint_failed", "status": sc}))
        return 1
    sb_token = tok_body["token"]

    name = f"loom-probe-{uuid.uuid4().hex[:10]}"
    sandbox_url: str | None = None
    result: dict[str, object] = {"sandbox_name": name}

    try:
        # 2. Create microVM sandbox with 5m TTL_IDLE safety net
        create_payload = {
            "name": name,
            "create_if_not_exists": True,
            "image": "baseten/base-image:latest",
            "cpu": 2,
            "labels": {"app": "proof-carrying-loom", "mission": "probe"},
            "lifecycle": {"expiration_policies": [{"type": "TTL_IDLE", "value": "5m", "action": "DELETE"}]},
        }
        t_create = time.monotonic()
        sc, rec = http_json("POST", f"{API_BASE}/sandboxes/instances", sb_token, create_payload, timeout=180.0)
        result["create_status"] = sc
        result["create_wall_s"] = round(time.monotonic() - t_create, 3)
        if sc not in (200, 201) or not isinstance(rec, dict) or not rec.get("url"):
            result["create_body"] = str(rec)[:400]
            print(json.dumps(result, indent=2))
            return 1

        sandbox_url = str(rec["url"]).rstrip("/")
        result["sandbox_status"] = rec.get("status")
        result["sandbox_fields"] = sorted(rec.keys())

        # 3. Probe environment inside microVM
        cmd = (
            "uname -a; id; which python3 curl wget tar xz zstd git bash 2>&1 || true; "
            "python3 --version; nproc; free -m | head -n 2"
        )
        t_run = time.monotonic()
        rsc, rbody = http_json(
            "POST",
            f"{sandbox_url}/process",
            sb_token,
            {"command": cmd, "workingDir": "/", "timeout": 30, "waitForCompletion": True},
            timeout=60.0,
        )
        result["probe_http_status"] = rsc
        result["probe_wall_s"] = round(time.monotonic() - t_run, 3)
        if isinstance(rbody, dict):
            result["probe_exit_code"] = rbody.get("exitCode")
            result["probe_stdout"] = (rbody.get("stdout") or "")[:1200]
            result["probe_stderr"] = (rbody.get("stderr") or "")[:400]
        else:
            result["probe_raw"] = str(rbody)[:400]

        # 4. Upload oracle_lock_fs.py and run live symlink-escape & traversal security test inside Baseten microVM!
        olfs_src = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/gvisor_oracle_harden/oracle_lock_fs.py").read_text(
            encoding="utf-8"
        )
        wf_url = f"{sandbox_url}/filesystem/%2F{urllib.parse.quote('tmp/oracle_lock_fs.py')}"
        wsc, _ = http_json("PUT", wf_url, sb_token, {"content": olfs_src}, timeout=60.0)
        result["upload_olfs_status"] = wsc

        test_script = """
import os, sys, tempfile
sys.path.insert(0, '/tmp')
import oracle_lock_fs as olfs

with tempfile.TemporaryDirectory() as td:
    root = os.path.join(td, 'oracle_root')
    outside = os.path.join(td, 'secret.txt')
    os.makedirs(root)
    with open(outside, 'w') as f:
        f.write('SECRET_ORACLE_DATA\\n')
    good = os.path.join(root, 'theorem.lean')
    olfs.atomic_write_utf8_hardened(good, 'theorem ok : True := trivial\\n', root=root)
    txt = olfs.read_regular_utf8_hardened(good, root=root)
    assert txt.strip() == 'theorem ok : True := trivial'
    # Symlink file attack
    os.symlink(outside, os.path.join(root, 'sym_file.lean'))
    blocked_sym_file = False
    try:
        olfs.read_regular_utf8_hardened(os.path.join(root, 'sym_file.lean'), root=root)
    except olfs.OracleLockFSError as e:
        blocked_sym_file = e.code
    # Symlink directory ancestor escape attack (gVisor O_DIRECTORY|O_NOFOLLOW bypass vector!)
    os.symlink(td, os.path.join(root, 'sym_dir'))
    blocked_sym_dir = False
    try:
        olfs.read_regular_utf8_hardened(os.path.join(root, 'sym_dir', 'secret.txt'), root=root)
    except olfs.OracleLockFSError as e:
        blocked_sym_dir = e.code
    # Dotdot escape attack
    blocked_dotdot = False
    try:
        olfs.read_regular_utf8_hardened(os.path.join(root, '..', 'secret.txt'), root=root)
    except olfs.OracleLockFSError as e:
        blocked_dotdot = e.code
    print(f"OLFS_OK sym_file={blocked_sym_file} sym_dir={blocked_sym_dir} dotdot={blocked_dotdot}")
"""
        wsc2, _ = http_json(
            "PUT",
            f"{sandbox_url}/filesystem/%2F{urllib.parse.quote('tmp/run_olfs_check.py')}",
            sb_token,
            {"content": test_script},
            timeout=60.0,
        )
        result["upload_check_status"] = wsc2
        tsc, tbody = http_json(
            "POST",
            f"{sandbox_url}/process",
            sb_token,
            {"command": "python3 -B /tmp/run_olfs_check.py", "workingDir": "/tmp", "timeout": 30, "waitForCompletion": True},
            timeout=60.0,
        )
        result["olfs_test_http_status"] = tsc
        if isinstance(tbody, dict):
            result["olfs_test_exit_code"] = tbody.get("exitCode")
            result["olfs_test_stdout"] = (tbody.get("stdout") or "").strip()
            result["olfs_test_stderr"] = (tbody.get("stderr") or "").strip()[:300]

    finally:
        # 5. MANDATORY TEARDOWN
        dsc, dbody = http_json("DELETE", f"{API_BASE}/sandboxes/instances/{name}", sb_token, timeout=30.0)
        result["delete_status"] = dsc
        # Verify 0 active instances
        lsc, lbody = http_json("GET", f"{API_BASE}/sandboxes/instances", sb_token, timeout=30.0)
        items = lbody.get("items", []) if isinstance(lbody, dict) else []
        result["post_delete_list_status"] = lsc
        result["active_sandboxes_after_delete"] = len(items)
        result["total_wall_s"] = round(time.monotonic() - t0, 3)

    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
