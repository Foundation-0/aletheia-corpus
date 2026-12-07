#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1: Modular CLI entrypoint (`pcwsc compile` / `pcwsc verify`).

Designed for seamless scaling from Tier 0-2a (SmolLM2-360M local CPU) to Tier 2b/3
cloud H200 runs (Gemma-4-E4B / 26B-A4B MoE / Gemma-4-31B) once local blinded audit clears.
"""

from __future__ import annotations

import argparse
import pathlib
import sys

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_cert_emitter import emit_lean_cert_from_manifest, verify_standalone_lean_cert
from pcwsc_oracle import canonical_json_bytes, require_ok
from pcwsc_verify import build_or_check


def main() -> int:
    parser = argparse.ArgumentParser(prog="pcwsc", description="Proof-Carrying Weight-Space Compiler v1 CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_emit = sub.add_parser("emit-cert", help="Emit standalone Lean 4.36.0 cert from layer manifest")
    p_emit.add_argument("--manifest", required=True, type=str)
    p_emit.add_argument("--out", required=True, type=str)
    p_emit.add_argument("--verify", action="store_true")

    p_ver = sub.add_parser("verify", help="Verify emitted Lean 4.36.0 cert or full study verdict")
    p_ver.add_argument("--cert", type=str, default="", help="Path to standalone .lean cert")
    p_ver.add_argument("--study-check", action="store_true", help="Run full study --check verification")
    p_ver.add_argument("--static-lean", action="store_true", help="Static Lean check only")

    args = parser.parse_args()
    if args.cmd == "emit-cert":
        info = emit_lean_cert_from_manifest(pathlib.Path(args.manifest), pathlib.Path(args.out))
        out = {"cmd": "emit-cert", "emit": info}
        if args.verify:
            out["live_lean"] = verify_standalone_lean_cert(
                pathlib.Path(args.out), expected_theorems=info["theorem_names"]
            )
        sys.stdout.buffer.write(canonical_json_bytes(out))
        return 0

    if args.cmd == "verify":
        if args.cert:
            res = verify_standalone_lean_cert(pathlib.Path(args.cert))
            sys.stdout.buffer.write(canonical_json_bytes({"cmd": "verify-cert", "live_lean": res}))
            return 0
        require_ok(args.study_check, "CLI_USAGE", "Pass --cert <path> or --study-check")
        verdict = build_or_check(run_live_lean=not args.static_lean, check_only=True)
        sys.stdout.buffer.write(canonical_json_bytes({
            "cmd": "verify-study",
            "overall_verdict": verdict["verdict"]["overall_verdict"],
            "payload_sha256": verdict["payload_sha256"],
        }))
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
