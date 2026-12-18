#!/usr/bin/env python3
"""Clean-room prototype: Lean 4 declaration outline + bounded slice reading.

Design target: match cops' single-token command conventions.
Proposed command IDs (free ranges in cops' numbering):
  100  lean-outline   LIST [FILE...]        map declarations + line ranges
  101  lean-read      NAME[,NAME...] FILE   read declaration bodies by name
  102  lean-slice     FILE:START-END [...]  bounded line-range reading
  103  lake-build     [--quiet] [TARGET]    compact lake build error reporter

JSON forms: add 500 (e.g. 600, 601, 602, 603).

This is a clean-room prototype written from the public SHORTCUTS.md command
conventions and the documented behaviour of commands 27/28/29 (Python AST
symbol reads). No cops source code is copied.
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass, field

# ---------------------------------------------------------------------------
# Lean 4 declaration scanner (regex-based, no tree-sitter dependency)
# ---------------------------------------------------------------------------

# Matches: theorem / lemma / def / structure / inductive / class / abbreviation
# Optional leading modifiers: private, protected, noncomputable, partial, unsafe
# Optional universe binders: .{u,v} or {u v}
DECL_RE = re.compile(
    r"^(?P<indent>\s*)"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped[])\s+)*"
    r"(?P<kind>theorem|lemma|def|structure|inductive|class|abbrev|instance)"
    r"\s+"
    r"(?P<name>[^\s:{(]+)"
    r"(?P<rest>.*)$"
)

# Lines that continuation belongs to the previous declaration
CONTINUATION_HINTS = (":=", "where", ":= by", ":= fun", "=>")


@dataclass
class Decl:
    kind: str
    name: str
    start: int          # 1-indexed line number
    end: int = field(default=0)  # 1-indexed, inclusive; 0 = unknown
    indent: str = ""


def scan_lean_file(path: str) -> list[Decl]:
    """Scan a .lean file for top-level and nested declarations."""
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        lines = f.read().split("\n")

    decls: list[Decl] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m = DECL_RE.match(line)
        if m:
            d = Decl(
                kind=m.group("kind"),
                name=m.group("name"),
                start=i + 1,
                indent=m.group("indent"),
            )
            # Find the end: scan forward until the next declaration at the
            # same or lesser indentation, or end of file.
            j = i + 1
            base_indent = len(d.indent)
            while j < n:
                next_line = lines[j]
                if not next_line.strip():
                    j += 1
                    continue
                next_m = DECL_RE.match(next_line)
                if next_m:
                    next_indent = len(next_m.group("indent"))
                    if next_indent <= base_indent:
                        break
                # Check for dedent that ends the block
                stripped = next_line.lstrip()
                if stripped and len(next_line) - len(stripped) < base_indent:
                    # Could be a dedent ending this declaration
                    if not any(stripped.startswith(h) for h in ("|", "=>", ",", ")")):
                        break
                j += 1
            d.end = j  # last line of this declaration (1-indexed: j)
            decls.append(d)
            i = j
        else:
            i += 1
    return decls


# ---------------------------------------------------------------------------
# Command 100: lean-outline — list declarations with line ranges
# ---------------------------------------------------------------------------

def cmd_lean_outline(files: list[str], *, json_mode: bool = False) -> int:
    """Map declarations and their line ranges. Mirrors cops command 28."""
    all_decls: list[dict] = []
    for path in files:
        try:
            decls = scan_lean_file(path)
        except OSError as e:
            print(f"cops: {path}: {e}", file=sys.stderr)
            return 2
        for d in decls:
            all_decls.append({
                "path": path,
                "kind": d.kind,
                "name": d.name,
                "start": d.start,
                "end": d.end,
            })

    if json_mode:
        print(json.dumps({"declarations": all_decls}, separators=(",", ":")))
        return 0

    # Compact text output: file path once per block, then kind name start-end
    prev_path = None
    for d in all_decls:
        if d["path"] != prev_path:
            print(d["path"])
            prev_path = d["path"]
        rng = f"{d['start']}-{d['end']}" if d["end"] > d["start"] else str(d["start"])
        print(f"  {d['kind']:12s} {d['name']:40s} {rng}")
    return 0


# ---------------------------------------------------------------------------
# Command 101: lean-read — read declaration bodies by name
# ---------------------------------------------------------------------------

def cmd_lean_read(names: str, files: list[str], *, json_mode: bool = False,
                  text_budget: int = 4800) -> int:
    """Read Lean declaration bodies by name. Mirrors cops command 27."""
    wanted = set(names.split(","))
    results: list[dict] = []
    missing: list[str] = []
    found: set[str] = set()

    for path in files:
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                lines = f.read().split("\n")
            decls = scan_lean_file(path)
        except OSError as e:
            print(f"cops: {path}: {e}", file=sys.stderr)
            return 2

        for d in decls:
            short = d.name.rsplit(".", 1)[-1]
            if d.name in wanted or short in wanted:
                body = "\n".join(lines[d.start - 1:d.end])
                results.append({
                    "path": path,
                    "kind": d.kind,
                    "name": d.name,
                    "start": d.start,
                    "end": d.end,
                    "source": body,
                })
                found.add(d.name)
                found.add(short)

    missing = [n for n in wanted if n not in found]

    if json_mode:
        out: dict = {"definitions": results}
        if missing:
            out["missing"] = missing
        print(json.dumps(out, separators=(",", ":")))
        return 1 if missing else 0

    # Compact text output with budget
    budget = text_budget
    prev_path = None
    shown = 0
    for r in results:
        header = f"{r['start']}-{r['end']}" if r["end"] > r["start"] else str(r["start"])
        if r["path"] != prev_path:
            header = f"{r['path']}:{header}"
            prev_path = r["path"]
        body = r["source"]
        if len(header) + len(body) + 2 > budget:
            hint = f"\n... sed -n '{r['start']},{r['end']}p' -- {r['path']}"
            body = body[:max(0, budget - len(header) - len(hint) - 2)] + hint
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
# Command 102: lean-slice — bounded line-range reading
# ---------------------------------------------------------------------------

def cmd_lean_slice(specs: list[str], *, json_mode: bool = False,
                   preview_chars: int = 6000) -> int:
    """Read bounded line ranges from Lean files. Mirrors cops command 114."""
    results: list[dict] = []
    for spec in specs:
        # Format: FILE:START-END or FILE:LINE or FILE:START,END,...
        if ":" not in spec:
            print(f"cops: {spec}: expected FILE:START-END", file=sys.stderr)
            return 2
        path, _, range_spec = spec.rpartition(":")
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                lines = f.read().split("\n")
        except OSError as e:
            print(f"cops: {path}: {e}", file=sys.stderr)
            return 2

        total = len(lines)
        for part in range_spec.split(","):
            if "-" in part:
                a, _, b = part.partition("-")
                start = max(1, int(a))
                end = min(total, int(b) if b else total)
            else:
                start = end = max(1, min(total, int(part)))
            body = "\n".join(lines[start - 1:end])
            results.append({
                "path": path,
                "start": start,
                "end": end,
                "source": body,
            })

    if json_mode:
        print(json.dumps({"slices": results}, separators=(",", ":")))
        return 0

    total_chars = 0
    prev_path = None
    for r in results:
        header = f"{r['start']}-{r['end']}" if r["end"] > r["start"] else str(r["start"])
        if r["path"] != prev_path:
            header = f"{r['path']}:{header}"
            prev_path = r["path"]
        body = r["source"]
        if total_chars + len(header) + len(body) + 2 > preview_chars:
            remaining = len(body)
            body = body[:max(0, preview_chars - total_chars - len(header) - 20)]
            body += f"\n... [{remaining} chars total; full text saved]"
        print(header)
        print(body)
        total_chars += len(header) + len(body) + 2
    return 0


# ---------------------------------------------------------------------------
# Command 103: lake-build — compact lake build error reporter
# ---------------------------------------------------------------------------

def cmd_lake_build(target: str = "", *, quiet: bool = False,
                   json_mode: bool = False) -> int:
    """Run lake build and report errors compactly. Mirrors cops compact pytest."""
    import subprocess

    cmd = ["lake", "build"]
    if target:
        cmd.append(target)

    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=300,
        )
    except FileNotFoundError:
        print("cops: lake not found on PATH", file=sys.stderr)
        return 2
    except subprocess.TimeoutExpired:
        print("cops: lake build timed out after 300s", file=sys.stderr)
        return 2

    output = proc.stdout + proc.stderr
    lines = output.split("\n")

    # Parse Lean 4 error format: file:line:col: severity: message
    error_re = re.compile(
        r"^(?P<file>[^:]+\.lean):(?P<line>\d+):(?P<col>\d+):\s*"
        r"(?P<sev>error|warning|info):\s*(?P<msg>.*)$"
    )
    errors: list[dict] = []
    warnings: list[dict] = []
    for line in lines:
        m = error_re.match(line)
        if m:
            entry = {
                "file": m.group("file"),
                "line": int(m.group("line")),
                "col": int(m.group("col")),
                "message": m.group("msg"),
            }
            if m.group("sev") == "error":
                errors.append(entry)
            elif m.group("sev") == "warning":
                warnings.append(entry)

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

    # Compact error report: group by file, show count + first example
    by_file: dict[str, list[dict]] = {}
    for e in errors:
        by_file.setdefault(e["file"], []).append(e)

    print(f"Build failed: {len(errors)} errors in {len(by_file)} files "
          f"({len(warnings)} warnings)")
    for path, errs in by_file.items():
        print(f"\n{path} ({len(errs)} errors)")
        for e in errs[:3]:  # show at most 3 per file
            print(f"  {e['line']}:{e['col']}: {e['message']}")
        if len(errs) > 3:
            print(f"  ... {len(errs) - 3} more")
    return proc.returncode


# ---------------------------------------------------------------------------
# CLI dispatch
# ---------------------------------------------------------------------------

USAGE = """\
Lean 4 support prototype for cops-style single-token commands.

Usage:
  100 FILE...              lean-outline: list declarations + line ranges
  101 NAME[,NAME...] FILE  lean-read: read declaration bodies by name
  102 FILE:START-END ...   lean-slice: bounded line-range reading
  103 [TARGET]             lake-build: compact build error reporter

Add 500 for JSON output (600, 601, 602, 603).
"""


def main(argv: list[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print(USAGE)
        return 0

    cmd = argv[0]
    json_mode = cmd.startswith("5") and len(cmd) == 3
    if json_mode:
        cmd = str(int(cmd) - 500)

    args = argv[1:]

    if cmd == "100":
        return cmd_lean_outline(args, json_mode=json_mode)
    elif cmd == "101":
        if len(args) < 2:
            print("cops: 101 expected NAME[,NAME...] FILE...", file=sys.stderr)
            return 2
        return cmd_lean_read(args[0], args[1:], json_mode=json_mode)
    elif cmd == "102":
        return cmd_lean_slice(args, json_mode=json_mode)
    elif cmd == "103":
        quiet = "--quiet" in args or "-q" in args
        target = next((a for a in args if not a.startswith("-")), "")
        return cmd_lake_build(target, quiet=quiet, json_mode=json_mode)
    else:
        print(f"cops: unknown command ID: {cmd}", file=sys.stderr)
        print(USAGE, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
