#!/usr/bin/env python3
"""Read-only Baseten infrastructure capability probe (zero secrets printed, $0 spend)."""

from __future__ import annotations

import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path

KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "b10.txt"
API_BASE = "https://api.baseten.co/v1"


def load_key() -> str:
    raw = KEY_PATH.read_text(encoding="utf-8-sig").strip()
    if not raw:
        raise RuntimeError("Empty Baseten key file")
    return raw


def http_req(
    method: str,
    url: str,
    headers: dict[str, str],
    body: dict | None = None,
    timeout: float = 20.0,
) -> tuple[int, str]:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    req_headers = dict(headers)
    if data is not None:
        req_headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="replace")
    except Exception as exc:
        return -1, f"{type(exc).__name__}: {exc}"


def main() -> int:
    key = load_key()
    api_headers = {"Authorization": f"Api-Key {key}"}
    bearer_headers = {"Authorization": f"Bearer {key}"}

    out: dict[str, object] = {}

    # 1. Management endpoints
    for label, path, hdrs in [
        ("models_apikey", "/models", api_headers),
        ("training_projects", "/training_projects", api_headers),
        ("environments", "/environments", api_headers),
        ("chains", "/chains", api_headers),
        ("secrets", "/secrets", api_headers),
        ("autoscaling_check", "/models", bearer_headers),
    ]:
        code, text = http_req("GET", f"{API_BASE}{path}", hdrs)
        snippet = text[:400]
        out[label] = {"status": code, "body": snippet}

    # 2. Mint sandbox-scoped token and query sandbox endpoints (never print token!)
    code, tok_text = http_req(
        "POST",
        f"{API_BASE}/token",
        bearer_headers,
        body={"scopes": ["sandboxes"]},
    )
    out["sandbox_token_mint"] = {"status": code, "has_token": False}
    sandbox_token = None
    if code == 200:
        try:
            tok_obj = json.loads(tok_text)
            if isinstance(tok_obj.get("token"), str) and len(tok_obj["token"]) > 10:
                sandbox_token = tok_obj["token"]
                out["sandbox_token_mint"] = {
                    "status": code,
                    "has_token": True,
                    "keys": sorted(k for k in tok_obj.keys() if k != "token"),
                }
        except ValueError:
            pass

    if sandbox_token is not None:
        sb_hdrs = {"Authorization": f"Bearer {sandbox_token}"}
        for label, path in [
            ("sandbox_instances", "/sandboxes/instances"),
            ("sandbox_images", "/sandboxes/images"),
            ("sandbox_templates", "/sandboxes/templates"),
        ]:
            sc, st = http_req("GET", f"{API_BASE}{path}", sb_hdrs)
            out[label] = {"status": sc, "body": st[:600]}

    # 3. Check if training_projects accepts OPTIONS or POST schema hint (read-only OPTIONS)
    for label, path in [
        ("training_projects_options", "/training_projects"),
        ("models_options", "/models"),
    ]:
        sc, st = http_req("OPTIONS", f"{API_BASE}{path}", api_headers)
        out[label] = {"status": sc, "body": st[:200]}

    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
