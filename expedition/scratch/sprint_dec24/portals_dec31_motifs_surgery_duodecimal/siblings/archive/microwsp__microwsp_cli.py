"""Command-line interface for microwsp (run, link, inspect, parity)."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

from .linker import link
from .runtime import inspect as inspect_wsp
from .runtime import load, run, run_grid

_DEFAULT_PARITY_TEXT = (
    "alpha = 1\n"
    "beta = alpha + 2\n"
    "# comment line\n"
    "alpha = alpha + 3\n"
)


def _serialize_result(res: dict[str, Any]) -> dict[str, Any]:
    return {
        "num_lines": int(res["num_lines"]),
        "scores": {k: float(v) for k, v in res["scores"].items()},
        "line_probs": {k: [float(x) for x in v.tolist()] for k, v in res["line_probs"].items()},
    }


def _read_stdin_utf8() -> str:
    return sys.stdin.buffer.read().decode("utf-8")


def _read_input_text(input_file: str | None, text_arg: str | None) -> str:
    if text_arg is not None:
        return text_arg
    if input_file is not None:
        return Path(input_file).read_text(encoding="utf-8")
    return _read_stdin_utf8()


def _max_abs_diff(py_res: dict[str, Any], js_res: dict[str, Any]) -> float:
    if int(py_res["num_lines"]) != int(js_res["num_lines"]):
        raise ValueError(
            f"Line count mismatch: Python={py_res['num_lines']} vs JS={js_res['num_lines']}"
        )
    if set(py_res["scores"].keys()) != set(js_res["scores"].keys()):
        raise ValueError("Score head names do not match between Python and JS")
    if set(py_res["line_probs"].keys()) != set(js_res["line_probs"].keys()):
        raise ValueError("Line probability head names do not match between Python and JS")

    worst = 0.0
    for k, py_val in py_res["scores"].items():
        diff = abs(float(py_val) - float(js_res["scores"][k]))
        if diff > worst:
            worst = diff

    for k, py_arr in py_res["line_probs"].items():
        a = np.asarray(py_arr, dtype=np.float32)
        b = np.asarray(js_res["line_probs"][k], dtype=np.float32)
        if a.shape != b.shape:
            raise ValueError(f"Line prob shape mismatch on '{k}': {a.shape} vs {b.shape}")
        if a.size > 0:
            diff = float(np.max(np.abs(a - b)))
            if diff > worst:
                worst = diff
    return worst


def _cmd_inspect(args: argparse.Namespace) -> int:
    info = inspect_wsp(args.model)
    if args.json:
        print(json.dumps(info, indent=2))
        return 0

    print(f"{args.model} ({info['size_kib']:.2f} KiB, {info['size_bytes']} B, ABI {info['abi_version']})")
    print(
        f"grid: {info['grid_cols']} cols, tab_width {info['tab_width']}, "
        f"{info['num_regs']} working columns (registers)"
    )
    lut_word = "LUT" if info["num_luts"] == 1 else "LUTs"
    tbl_word = "sparse table" if info["num_sparse_tables"] == 1 else "sparse tables"
    key_word = "key" if info["num_sparse_keys"] == 1 else "keys"
    print(
        f"weights: {info['total_trits']:,} trits ({info['nonzero_trits']:,} nonzero), "
        f"{info['num_vecs']:,} float32 scalars, {info['num_luts']} {lut_word}, "
        f"{info['num_sparse_tables']} {tbl_word} ({info['num_sparse_keys']:,} {key_word})"
    )
    print(f"modules ({len(info['modules'])}):")
    for m in info["modules"]:
        r0 = m["reg_offset"]
        r1 = r0 + m["reg_dim"]
        outs = m["heads"] + m["doc_scores"]
        outs_str = ", ".join(outs) if outs else "(none)"
        print(f"  - {m['name']} [regs {r0}..{r1}): outputs=[{outs_str}]")

    print(f"blocks ({info['num_blocks']}):")
    for idx, blk in enumerate(info["blocks"]):
        kind = f"{blk['type']}:{blk['mode']}" if blk["mode"] else blk["type"]
        if blk["out_offset"] is not None and blk["out_dim"]:
            r0 = blk["out_offset"]
            r1 = r0 + blk["out_dim"]
            span = f" -> regs [{r0}..{r1})"
        else:
            span = ""
        print(f"  {idx}. {blk['id']} ({kind}){span}")
    return 0


def _cmd_run(args: argparse.Namespace) -> int:
    mod = load(args.model)

    if args.batch:
        for raw_bytes in sys.stdin.buffer:
            line = raw_bytes.decode("utf-8").strip()
            if not line:
                continue
            payload = json.loads(line)
            t0 = time.perf_counter()
            if "grid" in payload:
                grid_in = payload["grid"]
                if len(grid_in) == 0:
                    cols = int(mod["manifest"].get("grid_cols", 128))
                    grid = np.zeros((0, cols), dtype=np.uint8)
                else:
                    grid = np.asarray(grid_in, dtype=np.uint8)
                res = run_grid(mod, grid)
            else:
                res = run(mod, payload["text"])
            dt_ms = (time.perf_counter() - t0) * 1000.0
            out = _serialize_result(res)
            out["latency_ms"] = dt_ms
            print(json.dumps(out))
        return 0

    text = _read_input_text(args.input, args.text)

    if args.bench is not None:
        iters = max(1, int(args.bench))
        for _ in range(5):
            run(mod, text)
        t0 = time.perf_counter()
        res = None
        for _ in range(iters):
            res = run(mod, text)
        avg_ms = ((time.perf_counter() - t0) * 1000.0) / iters
        assert res is not None
        out = _serialize_result(res)
        out["avg_latency_ms"] = avg_ms
        if args.json:
            print(json.dumps(out))
        else:
            print(f"lines: {out['num_lines']}, avg latency ({iters} runs): {avg_ms:.3f} ms")
            for k, v in out["scores"].items():
                print(f"  {k}: {v:.6f}")
        return 0

    t0 = time.perf_counter()
    res = run(mod, text)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    out = _serialize_result(res)
    out["latency_ms"] = dt_ms

    if args.json:
        print(json.dumps(out))
        return 0

    print(f"lines: {out['num_lines']} ({dt_ms:.3f} ms)")
    if not out["scores"]:
        print("  (no output heads)")
        return 0
    for k, v in out["scores"].items():
        print(f"  {k}: {v:.6f}")
    return 0


def _cmd_link(args: argparse.Namespace) -> int:
    names = [n.strip() for n in args.names.split(",")] if args.names else None
    info = link(args.models, args.out, module_names=names)
    if args.json:
        print(json.dumps(info, indent=2))
        return 0

    mods_str = ", ".join(info["modules"])
    print(f"wrote {info['path']} ({info['size_kib']:.2f} KiB, {info['size_bytes']} B)")
    print(f"modules ({info['num_modules']}): {mods_str}")
    print(f"layout: {info['num_regs']} working columns, {info['num_blocks']} blocks")
    return 0


def _cmd_parity(args: argparse.Namespace) -> int:
    engine_mjs = Path(__file__).resolve().parent / "engine.mjs"
    if not engine_mjs.exists():
        print(f"Missing JavaScript runtime: {engine_mjs}", file=sys.stderr)
        return 1

    if args.text is not None:
        text = args.text
    elif args.input == "-":
        text = _read_stdin_utf8()
    elif args.input is not None:
        text = Path(args.input).read_text(encoding="utf-8")
    else:
        text = _DEFAULT_PARITY_TEXT

    mod = load(args.model)
    t0 = time.perf_counter()
    py_res = run(mod, text)
    py_ms = (time.perf_counter() - t0) * 1000.0

    try:
        proc = subprocess.run(
            [args.node, str(engine_mjs), str(args.model)],
            input=text,
            text=True,
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
    except FileNotFoundError:
        print(f"Could not find Node.js executable '{args.node}'", file=sys.stderr)
        return 1

    if proc.returncode != 0:
        print(f"Node.js runtime failed (exit {proc.returncode}): {proc.stderr.strip()}", file=sys.stderr)
        return 1

    js_res = json.loads(proc.stdout.strip())
    max_diff = _max_abs_diff(py_res, js_res)
    tol = float(args.tol)
    passed = max_diff <= tol

    report = {
        "model": str(args.model),
        "num_lines": int(py_res["num_lines"]),
        "max_abs_diff": max_diff,
        "tolerance": tol,
        "passed": passed,
        "python_ms": py_ms,
        "node_ms": float(js_res.get("latency_ms", 0.0)),
    }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if passed else "FAIL"
        print(f"[{status}] Python vs Node.js max_abs_diff = {max_diff:.2e} (tol {tol:.0e})")
        print(
            f"lines: {report['num_lines']}, Python: {py_ms:.3f} ms, "
            f"Node.js: {report['node_ms']:.3f} ms"
        )
    return 0 if passed else 1


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="microwsp",
        description="Run, inspect, link, and check tiny .wsp binary neural models.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_inspect = sub.add_parser("inspect", help="Show what's inside a .wsp file.")
    p_inspect.add_argument("model", help="Path to a .wsp file.")
    p_inspect.add_argument("--json", action="store_true", help="Print machine-readable JSON.")
    p_inspect.set_defaults(func=_cmd_inspect)

    p_run = sub.add_parser("run", help="Run a .wsp model on a file, text, or stdin.")
    p_run.add_argument("model", help="Path to a .wsp file.")
    p_run.add_argument("input", nargs="?", help="Optional input text file (reads stdin if omitted).")
    p_run.add_argument("--text", default=None, help="Inline text to run directly.")
    p_run.add_argument("--json", action="store_true", help="Print full JSON with line probabilities.")
    p_run.add_argument(
        "--batch",
        action="store_true",
        help='Read one JSON object per line ({"text": "..."} or {"grid": [[...]]}) from stdin.',
    )
    p_run.add_argument(
        "--bench",
        type=int,
        metavar="N",
        default=None,
        help="Run N warm iterations and report avg ms.",
    )
    p_run.set_defaults(func=_cmd_run)

    p_link = sub.add_parser("link", help="Combine 2+ .wsp files into one flat .wsp file.")
    p_link.add_argument("models", nargs="+", help="Two or more input .wsp files.")
    p_link.add_argument("-o", "--out", required=True, help="Output path for the linked .wsp file.")
    p_link.add_argument(
        "--names",
        default=None,
        help="Optional comma-separated module names matching the input files.",
    )
    p_link.add_argument("--json", action="store_true", help="Print machine-readable JSON.")
    p_link.set_defaults(func=_cmd_link)

    p_parity = sub.add_parser("parity", help="Check that Python and Node.js match on a .wsp file.")
    p_parity.add_argument("model", help="Path to a .wsp file.")
    p_parity.add_argument(
        "input",
        nargs="?",
        help="Optional input file (use '-' for stdin, defaults to a built-in sample).",
    )
    p_parity.add_argument("--text", default=None, help="Inline text to check.")
    p_parity.add_argument("--node", default="node", help="Node.js executable name or path.")
    p_parity.add_argument("--tol", type=float, default=1e-5, help="Max allowed abs diff (default 1e-5).")
    p_parity.add_argument("--json", action="store_true", help="Print machine-readable JSON.")
    p_parity.set_defaults(func=_cmd_parity)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except (ValueError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
