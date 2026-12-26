#!/usr/bin/env python3
"""Cogentic-inspired lightweight JSONL dead-end & verified-fragment ledger.

Original clean-room work for the Aletheia expedition toolchain (LPI-145).
Tracks attempted directions that hit obstructions (dead_end) and fragments
that were formally verified (verified_fragment), so future attempts can be
deduplicated before launching.

Default store: <repo-root>/cartography/dead_end_ledger.jsonl, where
<repo-root> is the parent of the directory containing this script
(i.e. tools/..). Override with --db PATH.

Subcommands:
  add     record a new entry
  query   filter entries (keyword / domain / kind), compact <=20-line output
  check   dedup / collision warning before launching an attempt
  stats   aggregate counts by kind and domain

Global flags:
  --db PATH       ledger file location
  --json          machine-readable output
  --self-test     run internal tests in a temp dir (real ledger untouched)

R4 parity: no bare `assert` statements; every invariant is checked with an
explicit `if not cond: raise RuntimeError(...)`.
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

KINDS = ("dead_end", "verified_fragment")
MAX_QUERY_LINES = 20

FIELDNAMES = (
    "id", "kind", "domain", "bare_operator", "direction",
    "obstruction_or_statement", "witness_ref", "verdict",
)


def default_db_path() -> Path:
    """Repo root = parent of the tools/ directory holding this script."""
    return (Path(__file__).resolve().parent.parent
            / "cartography" / "dead_end_ledger.jsonl")


def now_iso() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


# ---------------------------------------------------------------------------
# store
# ---------------------------------------------------------------------------

def load_entries(db: Path) -> list[dict]:
    if not db.exists():
        return []
    entries: list[dict] = []
    for lineno, line in enumerate(db.read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as e:
            raise RuntimeError(f"{db}:{lineno}: invalid JSON: {e}") from e
        if not isinstance(obj, dict):
            raise RuntimeError(f"{db}:{lineno}: entry is not a JSON object")
        entries.append(obj)
    return entries


def append_entry(db: Path, entry: dict) -> None:
    db.parent.mkdir(parents=True, exist_ok=True)
    with db.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False,
                           separators=(",", ":")) + "\n")


def validate_entry(entry: dict) -> None:
    for field in FIELDNAMES:
        if field not in entry:
            raise RuntimeError(f"entry missing required field: {field}")
        if not isinstance(entry[field], str) or not entry[field].strip():
            raise RuntimeError(
                f"entry field {field} must be a non-empty string")
    if entry["kind"] not in KINDS:
        raise RuntimeError(f"kind must be one of {KINDS}, got {entry['kind']!r}")


# ---------------------------------------------------------------------------
# matching helpers (dedup / collision detection)
# ---------------------------------------------------------------------------

def _tokens(text: str) -> set[str]:
    return {t.strip(".,;:()[]{}\"'").lower()
            for t in text.split() if t.strip()}


def similarity(a: dict, b: dict) -> tuple[bool, list[str]]:
    """Return (is_collision, reasons) between a candidate and an entry."""
    reasons: list[str] = []
    if a.get("id") and a["id"] == b.get("id"):
        reasons.append(f"id collision: {a['id']}")
    same_domain = a.get("domain") == b.get("domain")
    same_op = (a.get("bare_operator", "").lower()
               == b.get("bare_operator", "").lower())
    if same_domain and same_op and a.get("bare_operator"):
        reasons.append(f"same domain+bare_operator as {b.get('id')}")
    ta = _tokens(a.get("obstruction_or_statement", "") + " "
                 + a.get("direction", ""))
    tb = _tokens(b.get("obstruction_or_statement", "") + " "
                 + b.get("direction", ""))
    if ta and tb:
        overlap = len(ta & tb) / max(1, min(len(ta), len(tb)))
        if overlap >= 0.5:
            reasons.append(f"text overlap {overlap:.0%} with {b.get('id')}")
    return (len(reasons) > 0, reasons)


# ---------------------------------------------------------------------------
# subcommands
# ---------------------------------------------------------------------------

def cmd_add(args: argparse.Namespace) -> int:
    entry = {k: getattr(args, k) for k in FIELDNAMES}
    entry["created"] = now_iso()
    validate_entry(entry)
    db = Path(args.db)
    existing = load_entries(db)
    for e in existing:
        if e.get("id") == entry["id"]:
            print(f"dead_end_ledger: id {entry['id']} already exists in {db}",
                  file=sys.stderr)
            return 1
    append_entry(db, entry)
    if args.json:
        print(json.dumps({"added": entry}, ensure_ascii=False,
                         separators=(",", ":")))
    else:
        print(f"added {entry['id']} ({entry['kind']}, {entry['domain']}) -> {db}")
    return 0


def _matches(entry: dict, keyword: str, domain: str, kind: str) -> bool:
    if kind and entry.get("kind") != kind:
        return False
    if domain and entry.get("domain") != domain:
        return False
    if keyword:
        hay = " ".join(str(entry.get(f, "")) for f in FIELDNAMES).lower()
        if keyword.lower() not in hay:
            return False
    return True


def cmd_query(args: argparse.Namespace) -> int:
    entries = load_entries(Path(args.db))
    hits = [e for e in entries
            if _matches(e, args.keyword or "", args.domain or "",
                        args.kind or "")]
    if args.json:
        print(json.dumps({"count": len(hits), "entries": hits},
                         ensure_ascii=False, separators=(",", ":")))
        return 0
    shown = 0
    for e in hits:
        if shown >= MAX_QUERY_LINES:
            print(f"... {len(hits) - shown} more (use --json for all)")
            break
        print(f"{e.get('id')} [{e.get('kind')}] {e.get('domain')}: "
              f"{e.get('bare_operator')}")
        print(f"  dir: {e.get('direction')}")
        print(f"  obs: {e.get('obstruction_or_statement')}")
        print(f"  wit: {e.get('witness_ref')} | verdict: {e.get('verdict')}")
        shown += 1
    if not hits:
        print("no matching entries")
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    """Dedup/collision warning before launching an attempt."""
    candidate = {k: getattr(args, k) or "" for k in FIELDNAMES}
    db = Path(args.db)
    existing = load_entries(db)
    collisions: list[tuple[dict, list[str]]] = []
    for e in existing:
        hit, reasons = similarity(candidate, e)
        if hit:
            collisions.append((e, reasons))
    if args.json:
        print(json.dumps({
            "candidate_id": candidate["id"],
            "collision_count": len(collisions),
            "collisions": [{"entry": e, "reasons": r}
                           for e, r in collisions],
        }, ensure_ascii=False, separators=(",", ":")))
        return 1 if collisions else 0
    if collisions:
        print(f"WARNING: {len(collisions)} potential collision(s) in {db}:")
        for e, reasons in collisions[:MAX_QUERY_LINES]:
            print(f"  {e.get('id')} [{e.get('kind')}] {e.get('domain')}: "
                  + "; ".join(reasons))
        return 1
    print(f"no collisions for {candidate['id'] or '(no id)'} in {db}")
    return 0


def cmd_stats(args: argparse.Namespace) -> int:
    entries = load_entries(Path(args.db))
    by_kind: dict[str, int] = {}
    by_domain: dict[str, int] = {}
    for e in entries:
        k = e.get("kind", "?")
        d = e.get("domain", "?")
        by_kind[k] = by_kind.get(k, 0) + 1
        by_domain[d] = by_domain.get(d, 0) + 1
    if args.json:
        print(json.dumps({"total": len(entries), "by_kind": by_kind,
                          "by_domain": by_domain}, separators=(",", ":")))
        return 0
    print(f"total entries: {len(entries)}")
    print("by kind:")
    for k, v in sorted(by_kind.items()):
        print(f"  {k}: {v}")
    print("by domain:")
    for d, v in sorted(by_domain.items()):
        print(f"  {d}: {v}")
    return 0


# ---------------------------------------------------------------------------
# self-test (R4: explicit checks, temp dir only, real ledger untouched)
# ---------------------------------------------------------------------------

def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"self-test failed: {msg}")


def run_self_test() -> int:
    with tempfile.TemporaryDirectory(
            prefix="dead_end_ledger_selftest_") as td:
        db = Path(td) / "cartography" / "dead_end_ledger.jsonl"

        def mk(ns_id: str, kind: str, domain: str, op: str,
               direction: str, obs: str, wit: str,
               verdict: str) -> argparse.Namespace:
            return argparse.Namespace(
                db=str(db), json=False, id=ns_id, kind=kind, domain=domain,
                bare_operator=op, direction=direction,
                obstruction_or_statement=obs, witness_ref=wit,
                verdict=verdict, keyword=None)

        # --- add ---
        rc = cmd_add(mk("T-001", "dead_end", "number_theory", "WittVanishing",
                        "param tweaks", "multiplicative depth obstruction",
                        "Astra.Rational", "obstructed"))
        _check(rc == 0, f"add rc={rc}")
        rc = cmd_add(mk("T-002", "verified_fragment", "algebra_tensors",
                        "finite_power_tight_moves", "constructive",
                        "propext Quot.sound profile", "PQ07TightMoves.lean",
                        "verified"))
        _check(rc == 0, f"add rc={rc}")
        entries = load_entries(db)
        _check(len(entries) == 2, f"expected 2 entries, got {len(entries)}")
        validate_entry(entries[0])

        # duplicate id rejected
        rc = cmd_add(mk("T-001", "dead_end", "number_theory", "X", "d", "o",
                        "w", "v"))
        _check(rc == 1, f"dup id rc={rc}, expected 1")

        # invalid kind rejected (bypasses argparse choices)
        try:
            cmd_add(mk("T-003", "bogus", "d", "op", "dir", "obs", "w", "v"))
            raise RuntimeError("self-test failed: invalid kind accepted")
        except RuntimeError as e:
            if "self-test failed" in str(e):
                raise
            _check("kind must be one of" in str(e), f"unexpected error: {e}")

        # --- query ---
        rc = cmd_query(argparse.Namespace(db=str(db), json=False,
                                          keyword="witt", domain=None,
                                          kind=None))
        _check(rc == 0, f"query keyword rc={rc}")
        hits = [e for e in load_entries(db) if _matches(e, "witt", "", "")]
        _check(len(hits) == 1, f"keyword query expected 1 hit, got {len(hits)}")
        hits = [e for e in load_entries(db)
                if _matches(e, "", "algebra_tensors", "")]
        _check(len(hits) == 1, f"domain query expected 1 hit, got {len(hits)}")
        hits = [e for e in load_entries(db)
                if _matches(e, "", "", "verified_fragment")]
        _check(len(hits) == 1, f"kind query expected 1 hit, got {len(hits)}")
        rc = cmd_query(argparse.Namespace(db=str(db), json=True, keyword=None,
                                          domain=None, kind=None))
        _check(rc == 0, f"query --json rc={rc}")

        # --- check (dedup) ---
        rc = cmd_check(mk("T-009", "dead_end", "number_theory",
                          "WittVanishing", "param tweaks again",
                          "multiplicative depth obstruction", "w", "v"))
        _check(rc == 1, f"check collision rc={rc}, expected 1")
        rc = cmd_check(mk("T-010", "dead_end", "completely_new_domain",
                          "NewOperator", "new direction",
                          "utterly distinct obstruction text", "w", "v"))
        _check(rc == 0, f"check clean rc={rc}, expected 0")

        # --- stats ---
        rc = cmd_stats(argparse.Namespace(db=str(db), json=False))
        _check(rc == 0, f"stats rc={rc}")
        rc = cmd_stats(argparse.Namespace(db=str(db), json=True))
        _check(rc == 0, f"stats --json rc={rc}")

        # --- missing db treated as empty ---
        empty = Path(td) / "nonexistent.jsonl"
        _check(load_entries(empty) == [], "missing db not treated as empty")

        # --- corrupt line raises ---
        bad = Path(td) / "bad.jsonl"
        bad.write_text("not json\n", encoding="utf-8")
        try:
            load_entries(bad)
            raise RuntimeError("self-test failed: corrupt line accepted")
        except RuntimeError as e:
            if "self-test failed" in str(e):
                raise
            _check("invalid JSON" in str(e), f"unexpected error: {e}")

    print("self-test: all checks passed (temp dir only; real ledger untouched)")
    return 0


# ---------------------------------------------------------------------------
# CLI dispatch
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="dead_end_ledger",
        description="JSONL dead-end & verified-fragment ledger.")
    parser.add_argument("--db", default=str(default_db_path()),
                        help="ledger JSONL path (default: "
                             "<repo>/cartography/dead_end_ledger.jsonl)")
    parser.add_argument("--json", action="store_true",
                        help="machine-readable JSON output")
    parser.add_argument("--self-test", action="store_true",
                        help="run internal self-test in a temp dir and exit")
    sub = parser.add_subparsers(dest="command")

    def add_entry_args(p: argparse.ArgumentParser, required: bool) -> None:
        p.add_argument("--id", required=required)
        p.add_argument("--kind", choices=KINDS, required=required)
        p.add_argument("--domain", required=required)
        p.add_argument("--bare-operator", dest="bare_operator",
                       required=required)
        p.add_argument("--direction", required=required)
        p.add_argument("--obstruction-or-statement",
                       dest="obstruction_or_statement", required=required)
        p.add_argument("--witness-ref", dest="witness_ref", required=required)
        p.add_argument("--verdict", required=required)

    p_add = sub.add_parser("add", help="record a new entry")
    add_entry_args(p_add, required=True)

    p_query = sub.add_parser("query", help="filter entries (<=20 lines)")
    p_query.add_argument("--keyword", default=None)
    p_query.add_argument("--domain", default=None)
    p_query.add_argument("--kind", choices=KINDS, default=None)

    p_check = sub.add_parser(
        "check", help="dedup/collision warning before an attempt")
    add_entry_args(p_check, required=False)

    sub.add_parser("stats", help="aggregate counts by kind and domain")
    return parser


def main(argv: list[str]) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    if args.command == "add":
        return cmd_add(args)
    if args.command == "query":
        return cmd_query(args)
    if args.command == "check":
        return cmd_check(args)
    if args.command == "stats":
        return cmd_stats(args)

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
