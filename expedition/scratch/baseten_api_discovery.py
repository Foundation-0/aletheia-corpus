#!/usr/bin/env python3
"""Read-only Baseten team/training/sandbox endpoint discovery ($0 spend, 0 secrets printed)."""

from __future__ import annotations

import json
import urllib.error
import urllib.request
from pathlib import Path

KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "b10.txt"
API_BASE = "https://api.baseten.co/v1"


def http_req(method: str, url: str, headers: dict[str, str], body: dict | None = None) -> tuple[int, str]:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    hdrs = dict(headers)
    if data is not None:
        hdrs["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20.0) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="replace")
    except Exception as exc:
        return -1, f"{type(exc).__name__}: {exc}"


def main() -> int:
    key = KEY_PATH.read_text(encoding="utf-8-sig").strip()
    api_h = {"Authorization": f"Api-Key {key}"}
    out = {}
    for ep in [
        "/teams",
        "/users/me",
        "/workspaces",
        "/models",
        "/training_projects",
        "/deployments",
        "/gpus",
        "/accelerators",
        "/billing",
    ]:
        sc, body = http_req("GET", f"{API_BASE}{ep}", api_h)
        out[ep] = {"status": sc, "body": body[:400]}
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
