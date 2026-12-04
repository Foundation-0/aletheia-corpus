#!/usr/bin/env python3
"""Read-only Baseten Truss & Training capacity probe ($0 spend, 0 secrets printed)."""

from __future__ import annotations

import json
from pathlib import Path

from truss.remote.baseten.remote import BasetenRemote

KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "b10.txt"


def main() -> int:
    api_key = KEY_PATH.read_text(encoding="utf-8-sig").strip()
    remote = BasetenRemote(remote_url="https://app.baseten.co", api_key=api_key)
    api = remote.api

    out: dict[str, object] = {}
    for label, fn in [
        ("teams", lambda: api.get_teams()),
        ("models", lambda: api.models()),
        ("training_projects", lambda: api.list_training_projects()),
        ("instance_types", lambda: api.get_instance_types()),
        ("training_capacity", lambda: api.get_training_capacity()),
        ("loops_runs", lambda: api.list_loops_runs()),
        ("loops_deployments", lambda: api.list_loops_deployments()),
    ]:
        try:
            res = fn()
            # Keep summary concise and secret/PII-free
            out[label] = {"ok": True, "data": res}
        except Exception as exc:
            out[label] = {"ok": False, "error": f"{type(exc).__name__}: {str(exc)[:300]}"}

    print(json.dumps(out, indent=2, default=str)[:25000])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
