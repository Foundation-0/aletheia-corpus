#!/usr/bin/env python3
"""Clean-room Lean 4 symbol outline, declaration reader, bounded slice
reader, and compact `lake build` error/warning summarizer.

Original work produced for the Aletheia expedition toolchain (LPI-145/146).
No code was copied from any quarantined third-party repository; the design
follows publicly documented command conventions only.

Subcommands:
  outline FILE...                 list declarations + line ranges
  read NAME[,NAME...] FILE...     read declaration bodies by name
  slice FILE:START-END ...        bounded line-range reading
  lake-summary [TARGET]           compact lake build error/warning report

Global flags:
  --json                          machine-readable output
  --self-test                     run internal tests in a temp dir and exit

R4 parity: no bare `assert` statements; every invariant is checked with an
explicit `if not cond: raise RuntimeError(...)`.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

# ---------------------------------------------------------------------------
# Lean 4 declaration scanner (regex-based, no tree-sitter dependency)
# ---------------------------------------------------------------------------

DECL_RE = re.compile(
    r"^(?P<indent>[ \t]*)"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped)[ \t]+)*"
    r"(?P<kind>theorem|lemma|def|structure|inductive|class|abbrev|instance)"
    r"[ \t]+"
    r"(?P<name>[^\s:{(]+)"
    r"(?P<rest>.*)$"
)

# A dedented line that still continues the previous declaration.
CONTINUATION_PREFIXES = ("|", "=>", ",", ")", ":=", "where", "by", "·", "⟨")


@dataclass
class Decl:
    kind: str
    name: str
    start: int           # 1-indexed line number
    end: int = field(default=0)  # 1-indexed, inclusive; 0 = unknown
    indent: str = ""


def scan_lean_lines(lines: list[str]) -> list[Decl]:
    """Scan Lean source lines for top-level and nested declarations."""
    decls: list[Decl] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m = DECL_RE.match(line)
        if not m:
            i += 1
            continue
        d = Decl(
            kind=m.group("kind"),
            name=m.group("name"),
            start=i + 1,
            indent=m.group("indent"),
        )
        j = i + 1
        base_indent = len(d.indent.expandtabs(2))
        while j < n:
            next_line = lines[j]
            if not next_line.strip():
                j += 1
                continue
            next_m = DECL_RE.match(next_line)
            if next_m:
                next_indent = len(next_m.group("indent").expandtabs(2))
                if next_indent <= base_indent:
                    break
            stripped = next_line.lstrip()
            cur_indent = len(next_line) - len(stripped)
            if stripped and cur_indent < base_indent:
                if not stripped.startswith(CONTINUATION_PREFIXES):
                    break
            j += 1
        d.end = j  # 1-indexed last line of this declaration
        decls.append(d)
        i = j
    return decls


def scan_lean_file(path: Path) -> tuple[list[str], list[Decl]]:
    """Read a .lean file and return (lines, declarations)."""
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.split("\n")
    return lines, scan_lean_lines(lines)


# ---------------------------------------------------------------------------
# outline
# ---------------------------------------------------------------------------

def cmd_outline(files: list[str], json_mode: bool) -> int:
    all_decls: list[dict] = []
    for f in files:
        path = Path(f)
        try:
            _, decls = scan_lean_file(path)
        except OSError as e:
            print(f"lean_outline: {f}: {e}", file=sys.stderr)
            return 2
        for d in decls:
            all_decls.append({
                "path": f,
                "kind": d.kind,
                "name": d.name,
                "start": d.start,
                "end": d.end,
            })

    if json_mode:
        print(json.dumps({"declarations": all_decls}, separators=(",", ":")))
        return 0

    prev_path: str | None = None
    for d in all_decls:
        if d["path"] != prev_path:
            print(d["path"])
            prev_path = d["path"]
        rng = (f"{d['start']}-{d['end']}" if d["end"] > d["start"]
               else str(d["start"]))
        print(f"  {d['kind']:12s} {d['name']:40s} {rng}")
    return 0


# ---------------------------------------------------------------------------
# read
# ---------------------------------------------------------------------------

def cmd_read(names: str, files: list[str], json_mode: bool,
             text_budget: int = 4800) -> int:
    wanted = {n for n in names.split(",") if n}
    if not wanted:
        print("lean_outline: read: empty name list", file=sys.stderr)
        return 2
    results: list[dict] = []
    found: set[str] = set()

    for f in files:
        path = Path(f)
        try:
            lines, decls = scan_lean_file(path)
        except OSError as e:
            print(f"lean_outline: {f}: {e}", file=sys.stderr)
            return 2
        for d in decls:
            short = d.name.rsplit(".", 1)[-1]
            if d.name in wanted or short in wanted:
                body = "\n".join(lines[d.start - 1:d.end])
                results.append({
                    "path": f,
                    "kind": d.kind,
                    "name": d.name,
                    "start": d.start,
                    "end": d.end,
                    "source": body,
                })
                found.add(d.name)
                found.add(short)

    missing = sorted(n for n in wanted if n not in found)

    if json_mode:
        out: dict = {"definitions": results}
        if missing:
            out["missing"] = missing
        print(json.dumps(out, separators=(",", ":")))
        return 1 if missing else 0

    budget = text_budget
    prev_path: str | None = None
    shown = 0
    for r in results:
        header = (f"{r['start']}-{r['end']}" if r["end"] > r["start"]
                  else str(r["start"]))
        if r["path"] != prev_path:
            header = f"{r['path']}:{header}"
            prev_path = r["path"]
        body = r["source"]
        if len(header) + len(body) + 2 > budget:
            hint = f"\n... sed -n '{r['start']},{r['end']}p' -- {r['path']}"
            keep = max(0, budget - len(header) - len(hint) - 2)
            body = body[:keep] + hint
        print(header)
        print(body)
        budget -= len(header) + len(body) + 2
        shown += 1
        if budget <= 0:
            remaining = len(results) - shown
            if remaining > 0:
                print(f"... {remaining} more; use --json for all definitions")
            break

    if missing:
        print("missing: " + ",".join(missing), file=sys.stderr)
    return 1 if missing else 0


# ---------------------------------------------------------------------------
# slice
# ---------------------------------------------------------------------------

def parse_slice_spec(spec: str) -> tuple[str, list[tuple[int, int]]] | None:
    """Parse FILE:START-END / FILE:LINE / FILE:A,B,C into path + ranges.

    Returns None on malformed input. Line numbers are 1-indexed and
    clamped later against the actual file length.
    """
    if ":" not in spec:
        return None
    path, _, range_spec = spec.rpartition(":")
    if not path or not range_spec:
        return None
    ranges: list[tuple[int, int]] = []
    for part in range_spec.split(","):
        part = part.strip()
        if not part:
            return None
        if "-" in part:
            a, _, b = part.partition("-")
            try:
                start = int(a)
                end = int(b) if b.strip() else -1  # -1 = to end of file
            except ValueError:
                return None
            if start < 1 or (end != -1 and end < start):
                return None
            ranges.append((start, end))
        else:
            try:
                line = int(part)
            except ValueError:
                return None
            if line < 1:
                return None
            ranges.append((line, line))
    if not ranges:
        return None
    return path, ranges


def cmd_slice(specs: list[str], json_mode: bool,
              preview_chars: int = 6000) -> int:
    results: list[dict] = []
    for spec in specs:
        parsed = parse_slice_spec(spec)
        if parsed is None:
            print(f"lean_outline: {spec}: expected FILE:START-END",
                  file=sys.stderr)
            return 2
        path_str, ranges = parsed
        path = Path(path_str)
        try:
            lines = path.read_text(encoding="utf-8",
                                   errors="replace").split("\n")
        except OSError as e:
            print(f"lean_outline: {path_str}: {e}", file=sys.stderr)
            return 2
        total = len(lines)
        for start, end in ranges:
            lo = max(1, min(start, total))
            hi = total if end == -1 else max(lo, min(end, total))
            body = "\n".join(lines[lo - 1:hi])
            results.append({
                "path": path_str,
                "start": lo,
                "end": hi,
                "source": body,
            })

    if json_mode:
        print(json.dumps({"slices": results}, separators=(",", ":")))
        return 0

    total_chars = 0
    prev_path: str | None = None
    for r in results:
        header = (f"{r['start']}-{r['end']}" if r["end"] > r["start"]
                  else str(r["start"]))
        if r["path"] != prev_path:
            header = f"{r['path']}:{header}"
            prev_path = r["path"]
        body = r["source"]
        if total_chars + len(header) + len(body) + 2 > preview_chars:
            remaining = len(body)
            keep = max(0, preview_chars - total_chars - len(header) - 40)
            body = body[:keep]
            body += f"\n... [{remaining} chars total; truncated]"
        print(header)
        print(body)
        total_chars += len(header) + len(body) + 2
    return 0


# ---------------------------------------------------------------------------
# lake-summary
# ---------------------------------------------------------------------------

DIAG_RE = re.compile(
    r"^(?P<file>[^:\n]+\.lean):(?P<line>\d+):(?P<col>\d+):\s*"
    r"(?P<sev>error|warning|info)\s*:\s*(?P<msg>.*)$"
)


def parse_lake_output(output: str) -> tuple[list[dict], list[dict]]:
    """Parse `lake build` output into (errors, warnings) lists."""
    errors: list[dict] = []
    warnings: list[dict] = []
    for line in output.split("\n"):
        m = DIAG_RE.match(line)
        if not m:
            continue
        entry = {
            "file": m.group("file"),
            "line": int(m.group("line")),
            "col": int(m.group("col")),
            "message": m.group("msg"),
        }
        sev = m.group("sev")
        if sev == "error":
            errors.append(entry)
        elif sev == "warning":
            warnings.append(entry)
    return errors, warnings


def cmd_lake_summary(target: str, quiet: bool, json_mode: bool,
                     timeout: int = 300) -> int:
    cmd = ["lake", "build"]
    if target:
        cmd.append(target)
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True,
                              timeout=timeout)
    except FileNotFoundError:
        print("lean_outline: lake not found on PATH", file=sys.stderr)
        return 2
    except subprocess.TimeoutExpired:
        print(f"lean_outline: lake build timed out after {timeout}s",
              file=sys.stderr)
        return 2

    output = (proc.stdout or "") + (proc.stderr or "")
    errors, warnings = parse_lake_output(output)

    if json_mode:
        print(json.dumps({
            "returncode": proc.returncode,
            "errors": errors,
            "warnings": warnings,
            "error_count": len(errors),
            "warning_count": len(warnings),
        }, separators=(",", ":")))
        return proc.returncode

    if proc.returncode == 0:
        if not quiet:
            print(f"Build succeeded. {len(warnings)} warnings.")
        return 0

    by_file: dict[str, list[dict]] = {}
    for e in errors:
        by_file.setdefault(e["file"], []).append(e)

    print(f"Build failed: {len(errors)} errors in {len(by_file)} files "
          f"({len(warnings)} warnings)")
    for path, errs in by_file.items():
        print(f"\n{path} ({len(errs)} errors)")
        for e in errs[:3]:
            print(f"  {e['line']}:{e['col']}: {e['message']}")
        if len(errs) > 3:
            print(f"  ... {len(errs) - 3} more")
    return proc.returncode


# ---------------------------------------------------------------------------
# self-test (R4: explicit checks, no bare asserts; runs in a temp dir)
# ---------------------------------------------------------------------------

SELF_TEST_LEAN = """\
import Mathlib

/-! self-test fixture -/

namespace Foo
def helper (x : Nat) : Nat := x + 1

theorem uses_helper (x : Nat) : helper x > x := by
  simp [helper]

structure Pair where
  a : Nat
  b : Nat
end Foo
"""

SELF_TEST_LAKE_OUTPUT = """\
Build failed with errors:
Foo.lean:3:1: error: unknown identifier 'bar'
Foo.lean:9:4: error: type mismatch
  got: Nat
Bar.lean:12:8: warning: unused variable 'x'
info: build completed
"""


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"self-test failed: {msg}")


def run_self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="lean_outline_selftest_") as td:
        root = Path(td)
        lean = root / "Fixture.lean"
        lean.write_text(SELF_TEST_LEAN, encoding="utf-8")

        # --- scanner ---
        lines, decls = scan_lean_file(lean)
        names = [d.name for d in decls]
        _check("helper" in names, f"helper not found in {names}")
        _check("uses_helper" in names, f"uses_helper not found in {names}")
        _check("Pair" in names, f"Pair not found in {names}")
        kinds = {d.name: d.kind for d in decls}
        _check(kinds.get("helper") == "def", f"helper kind {kinds.get('helper')}")
        _check(kinds.get("Pair") == "structure",
               f"Pair kind {kinds.get('Pair')}")
        for d in decls:
            _check(d.end >= d.start,
                   f"{d.name}: end {d.end} < start {d.start}")
            _check(d.end <= len(lines),
                   f"{d.name}: end {d.end} beyond EOF {len(lines)}")

        # helper body must contain its definition line
        helper = next(d for d in decls if d.name == "helper")
        body = "\n".join(lines[helper.start - 1:helper.end])
        _check("x + 1" in body, "helper body missing 'x + 1'")

        # --- outline (text + json) ---
        rc = cmd_outline([str(lean)], json_mode=False)
        _check(rc == 0, f"outline rc={rc}")
        rc = cmd_outline([str(lean)], json_mode=True)
        _check(rc == 0, f"outline --json rc={rc}")

        # --- read ---
        rc = cmd_read("helper", [str(lean)], json_mode=False)
        _check(rc == 0, f"read rc={rc}")
        rc = cmd_read("helper,uses_helper", [str(lean)], json_mode=True)
        _check(rc == 0, f"read --json rc={rc}")
        rc = cmd_read("nonexistent_name", [str(lean)], json_mode=False)
        _check(rc == 1, f"read missing-name rc={rc}, expected 1")

        # --- slice ---
        rc = cmd_slice([f"{lean}:1-3"], json_mode=False)
        _check(rc == 0, f"slice rc={rc}")
        rc = cmd_slice([f"{lean}:2"], json_mode=True)
        _check(rc == 0, f"slice --json rc={rc}")
        rc = cmd_slice([f"{lean}:1-2,5-6"], json_mode=False)
        _check(rc == 0, f"slice multi-range rc={rc}")
        rc = cmd_slice(["bad-spec-no-colon"], json_mode=False)
        _check(rc == 2, f"slice bad spec rc={rc}, expected 2")
        parsed = parse_slice_spec(f"{lean}:3-7")
        _check(parsed is not None, "parse_slice_spec returned None")
        if parsed is not None:
            p, ranges = parsed
            _check(p == str(lean), f"slice path {p}")
            _check(ranges == [(3, 7)], f"slice ranges {ranges}")

        # --- lake output parser (synthetic, no lake invocation) ---
        errors, warnings = parse_lake_output(SELF_TEST_LAKE_OUTPUT)
        _check(len(errors) == 2, f"expected 2 errors, got {len(errors)}")
        _check(len(warnings) == 1, f"expected 1 warning, got {len(warnings)}")
        _check(errors[0]["file"] == "Foo.lean", f"error file {errors[0]}")
        _check(errors[0]["line"] == 3, f"error line {errors[0]}")
        _check(warnings[0]["file"] == "Bar.lean", f"warning {warnings[0]}")

        # --- missing file handling ---
        rc = cmd_outline([str(root / "DoesNotExist.lean")], json_mode=False)
        _check(rc == 2, f"missing file rc={rc}, expected 2")

    print("self-test: all checks passed")
    return 0


# ---------------------------------------------------------------------------
# CLI dispatch
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lean_outline",
        description="Clean-room Lean 4 outline / read / slice / lake-summary.")
    parser.add_argument("--json", action="store_true",
                        help="machine-readable JSON output")
    parser.add_argument("--self-test", action="store_true",
                        help="run internal self-test in a temp dir and exit")
    sub = parser.add_subparsers(dest="command")

    p_out = sub.add_parser("outline", help="list declarations + line ranges")
    p_out.add_argument("files", nargs="+")

    p_read = sub.add_parser("read", help="read declaration bodies by name")
    p_read.add_argument("names", help="comma-separated declaration names")
    p_read.add_argument("files", nargs="+")

    p_slice = sub.add_parser("slice", help="bounded line-range reading")
    p_slice.add_argument("specs", nargs="+",
                         help="FILE:START-END, FILE:LINE, or FILE:A,B,C")

    p_lake = sub.add_parser("lake-summary",
                            help="compact lake build error/warning report")
    p_lake.add_argument("target", nargs="?", default="")
    p_lake.add_argument("--quiet", "-q", action="store_true")
    p_lake.add_argument("--timeout", type=int, default=300)
    return parser


def main(argv: list[str]) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    if args.command == "outline":
        return cmd_outline(args.files, args.json)
    if args.command == "read":
        return cmd_read(args.names, args.files, args.json)
    if args.command == "slice":
        return cmd_slice(args.specs, args.json)
    if args.command == "lake-summary":
        return cmd_lake_summary(args.target, args.quiet, args.json,
                                timeout=args.timeout)

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
