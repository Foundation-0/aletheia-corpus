#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Turnkey CLI for pcwsc (Proof-Carrying Weight-Space Compiler)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

_PKG_PARENT = str(Path(__file__).resolve().parents[1])
if _PKG_PARENT not in sys.path:
    sys.path.insert(0, _PKG_PARENT)

from pcwsc.compiler import VALID_MODES, CompilerError, compile_model_bundle
from pcwsc.oracle import OracleError, canonical_json_bytes
from pcwsc.verifier import VerificationError, verify_bundle


def _format_human_verdict(v: dict) -> str:
    status = "ACCEPTED" if v["apriori_accepted"] else "REJECTED_APRIORI"
    integrity_label = "PASS" if v["live_lean_verified"] else "STATIC_UNVERIFIED"
    lean_line = (
        f"live leanchecker --fresh RC={v['live_lean']['leanchecker_fresh_rc']} "
        f"({v['live_lean']['literal_empty_axioms_count']}/{v['live_lean']['theorems_verified']} [] axioms)"
        if v["live_lean_verified"]
        else "static Lean check only (--static-lean; live lake build + leanchecker --fresh NOT executed; RC=1)"
    )
    lines = [
        f"pcwsc verify: INTEGRITY={integrity_label} | CERT={status}",
        f"  model={v['model_id']} mode={v['mode']} bits={v['bits']}",
        f"  overfit_obstruction={v['overfit_obstruction']} wishart_ok={v['wishart_ok']} cal_all_layers_le={v['cal_all_layers_le']} budget_ok={v['budget_ok']} cone_ok={v['cone_ok']} bits_ok={v['bits_ok']}",
        f"  lean: {lean_line}",
        f"  payload_sha256={v['payload_sha256']}",
        f"  lean_cert_sha256={v['lean_cert_sha256']}",
    ]
    return "\n".join(lines) + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="pcwsc",
        description="Proof-Carrying Weight-Space Compiler: compile weights with Dual-Gram shrinkage and emit Pure-Init Lean 4.36.0 standalone Lake certificates.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_comp = sub.add_parser(
        "compile",
        help="Compile a model and emit weights pack, exact-Q certificate, and standalone Lean 4.36.0 Lake project",
    )
    p_comp.add_argument(
        "--model",
        required=True,
        type=str,
        help="Model identifier or local checkpoint path (synthetic-4l, torch-mock, local HuggingFace/SafeTensors dir, or HuggingFace model ID)",
    )
    p_comp.add_argument("--bits", required=True, type=int, choices=[2, 3, 16], help="Target quantization bitwidth (2, 3, or 16 for fp16)")
    p_comp.add_argument("--cal-tokens", required=True, type=int, help="Calibration token count (disjoint from evaluation)")
    p_comp.add_argument("--shrinkage", type=float, default=0.15, help="Ledoit-Wolf shrinkage alpha in [0.0, 0.5] (default: 0.15)")
    p_comp.add_argument("--mode", type=str, default="dual-seq", choices=list(VALID_MODES), help="Compilation mode")
    p_comp.add_argument("--out", required=True, type=str, help="Output bundle directory")
    p_comp.add_argument("--seed", type=int, default=20261206, help="Deterministic seed")
    p_comp.add_argument("--max-layers", type=int, default=8, help="Number of top transformer layers to compile for real HF checkpoints (default: 8)")
    p_comp.add_argument("--verify-live-lean", action="store_true", help="Run live lake build and leanchecker --fresh after emitting")

    p_ver = sub.add_parser(
        "verify",
        help="Verify exact-Q certificate integrity, AST/JSON hygiene, SHA-256 seals, standalone Lake project, and Lean 4.36.0 proof",
    )
    p_ver.add_argument("bundle_dir", type=str, help="Path to compiled bundle directory")
    lean_grp = p_ver.add_mutually_exclusive_group()
    lean_grp.add_argument(
        "--live-lean",
        dest="live_lean",
        action="store_true",
        default=True,
        help="Build and check standalone Lake project with live leanchecker --fresh (default)",
    )
    lean_grp.add_argument(
        "--static-lean",
        dest="live_lean",
        action="store_false",
        help="Run static Lean audit only without live kernel verification (exits RC=1 fail-closed)",
    )
    p_ver.add_argument("--require-accepted", action="store_true", help="Exit non-zero if the a-priori calibration certificate rejected the bundle")
    p_ver.add_argument("--json", action="store_true", help="Emit canonical JSON only (omit human summary)")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "compile":
        try:
            res = compile_model_bundle(
                model_spec=args.model,
                bits=args.bits,
                cal_tokens=args.cal_tokens,
                shrinkage=args.shrinkage,
                mode=args.mode,
                out_dir=args.out,
                seed=args.seed,
                max_layers=args.max_layers,
                verify_live_lean=args.verify_live_lean,
            )
        except (CompilerError, OracleError, VerificationError, KeyError, TypeError, ValueError, OSError) as exc:
            err_payload = {"compiled": False, "error": str(exc)}
            sys.stderr.write(canonical_json_bytes(err_payload).decode("utf-8"))
            return 1
        sys.stdout.write(canonical_json_bytes(res).decode("utf-8"))
        return 0

    if args.command == "verify":
        try:
            verdict = verify_bundle(
                args.bundle_dir,
                live_lean=args.live_lean,
                require_accepted=args.require_accepted,
            )
        except (VerificationError, OracleError, CompilerError, KeyError, TypeError, ValueError, OSError) as exc:
            err_payload = {"integrity_passed": False, "error": str(exc)}
            sys.stderr.write(canonical_json_bytes(err_payload).decode("utf-8"))
            return 1
        if args.json:
            sys.stdout.write(canonical_json_bytes(verdict).decode("utf-8"))
        else:
            sys.stdout.write(_format_human_verdict(verdict))
            sys.stdout.write(canonical_json_bytes(verdict).decode("utf-8"))
        return 0 if args.live_lean else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
