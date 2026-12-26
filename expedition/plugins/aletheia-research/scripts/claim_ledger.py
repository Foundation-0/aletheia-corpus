#!/usr/bin/env python3
"""Claims linked to the recorded runs, artifact hashes and counterfactual gates that support them.

    claim_ledger.py record --claim ID [--statement TEXT] --run ID [--rc N --command TEXT --artifact PATH ...]
                           [--decoy pass|fail] [--perturbation pass|fail] [--geomean X]
    claim_ledger.py verify [--claim ID] [--quick] [--require-gates]
    claim_ledger.py summary

`record` with `--rc` stores the run and the SHA-256 of each artifact as it is on disk now; without `--rc` it only cites
a run, which may be recorded later. Rows are never changed: repeating a record is a no-op, a gate result can be added
later, and contradicting anything already recorded is refused. Use a new run ID for a rerun. The latest run cited by a claim decides its state:

  VERIFIED  run exited 0, every artifact still has its hash, both gates passed
  UNGATED   the same evidence, but a gate was never run (accepted unless `--require-gates`)
  FAILED    with reasons: MISSING_RUN, RUN_FAILED, NO_ARTIFACT, MISSING_ARTIFACT, HASH_MISMATCH, DECOY_FAILED,
            PERTURBATION_FAILED

This checks that the evidence exists and is unchanged, not that it proves the statement. `--quick` rehashes only files
whose size or mtime changed, so it misses an edit that restores both; a plain `verify` reads every byte.

Default database: ~/Projects/expedition/cartography/claim_ledger.sqlite (`--db` overrides it; `--root` sets the
directory that artifact paths are stored relative to). Exit codes: 0 ok, 1 a claim failed, 2 bad usage or ledger error.
"""
from __future__ import annotations

import argparse
from contextlib import closing
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import stat
import sys
from typing import Any

SCHEMA = "aletheia.claim_ledger.v1"
SCHEMA_VERSION = 1
DEFAULT_ROOT = Path.home() / "Projects" / "expedition"
DEFAULT_DB = DEFAULT_ROOT / "cartography" / "claim_ledger.sqlite"
ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:+@/#-]{0,119}")
GEOMEAN_RE = re.compile(r"[01](\.\d{1,12})?")
MAX_TEXT = 2000
GATE = {"pass": 1, "fail": 0}
TABLES = {
    "claims": "claim_id TEXT PRIMARY KEY, statement TEXT NOT NULL, created_utc TEXT NOT NULL",
    "runs": "run_id TEXT PRIMARY KEY, command TEXT NOT NULL, rc INTEGER NOT NULL, recorded_utc TEXT NOT NULL",
    "artifacts": "run_id TEXT NOT NULL REFERENCES runs, path TEXT NOT NULL, sha256 TEXT NOT NULL, bytes INTEGER NOT NULL, "
                 "mtime_ns INTEGER NOT NULL, PRIMARY KEY (run_id, path)",
    # run_id has no foreign key on purpose: a claim that cites an unrecorded run must be storable, and reported.
    "evidence": "seq INTEGER PRIMARY KEY, claim_id TEXT NOT NULL REFERENCES claims, run_id TEXT NOT NULL, "
                "decoy_passed INTEGER CHECK (decoy_passed IN (0, 1)), perturbation_passed INTEGER CHECK (perturbation_passed IN (0, 1)), "
                "smoothed_slice_geomean TEXT, cited_utc TEXT NOT NULL",
}


class ClaimLedgerError(ValueError):
    """Bad input, or a ledger that cannot be used."""


def _connect(db: Path, *, write: bool) -> sqlite3.Connection:
    """Open the ledger. Reading never creates or changes a file."""
    path = db.absolute()
    try:
        if write:
            path.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(f"{path.as_uri()}?mode={'rwc' if write else 'ro'}", uri=True, timeout=5.0, isolation_level=None)
    except (OSError, sqlite3.Error) as exc:
        raise ClaimLedgerError(f"cannot open {db.name}: {exc}") from exc
    try:
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA foreign_keys = ON")
        if write:
            conn.execute("BEGIN IMMEDIATE")
        version = conn.execute("PRAGMA user_version").fetchone()[0]
        if write and version == 0 and not conn.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
            for table, columns in TABLES.items():
                conn.execute(f"CREATE TABLE {table} ({columns})")
                for verb in ("UPDATE", "DELETE"):
                    conn.execute(f"CREATE TRIGGER {table}_no_{verb.lower()} BEFORE {verb} ON {table} "
                                 "BEGIN SELECT RAISE(ABORT, 'the claim ledger is append-only'); END")
            conn.execute(f"PRAGMA user_version = {SCHEMA_VERSION}")
        elif version != SCHEMA_VERSION:
            raise ClaimLedgerError(f"{db.name} is not a claim ledger of version {SCHEMA_VERSION} (found {version})")
    except sqlite3.Error as exc:
        conn.close()
        raise ClaimLedgerError(f"cannot use {db.name}: {exc}") from exc
    except ClaimLedgerError:
        conn.close()
        raise
    return conn


def _hash_file(path: Path) -> tuple[str, int, int]:
    """(sha256, bytes, mtime_ns) of a regular file."""
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
    with open(fd, "rb") as handle:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise OSError(f"not a regular file: {path.name}")
        return hashlib.file_digest(handle, "sha256").hexdigest(), info.st_size, info.st_mtime_ns


def _valid_id(kind: str, value: str) -> str:
    if not ID_RE.fullmatch(value):
        raise ClaimLedgerError(f"invalid {kind} ID {value!r}")
    return value


def _text(value: str) -> str:
    """One bounded line, without the home directory."""
    return " ".join(value.replace(str(Path.home()), "~").split())[:MAX_TEXT]


def _same_or_refuse(kind: str, key: str, old: dict[str, Any], new: dict[str, Any]) -> None:
    changed = sorted(k for k in new if old[k] != new[k])
    if changed:
        raise ClaimLedgerError(f"{kind} {key!r} is already recorded with different {', '.join(changed)}; use a new run ID"
                               if kind != "claim" else f"claim {key!r} is already recorded with a different statement")


def record(db: Path, root: Path, claim: str, run: str, *, statement: str = "", rc: int | None = None, command: str = "",
           artifacts: list[str] | None = None, decoy: str = "", perturbation: str = "", geomean: str = "") -> dict[str, Any]:
    """Store a claim, optionally the run it rests on, and the link between them, in one transaction."""
    _valid_id("claim", claim)
    _valid_id("run", run)
    if rc is None and (artifacts or command):
        raise ClaimLedgerError("--artifact and --command describe a run, so they need --rc")
    if geomean and not (GEOMEAN_RE.fullmatch(geomean) and Fraction(geomean) <= 1):
        raise ClaimLedgerError(f"--geomean must be a decimal from 0 to 1, got {geomean!r}")
    base = root.resolve()
    files: dict[str, dict[str, Any]] = {}
    for item in artifacts or []:
        path = Path(os.path.expanduser(item)).resolve()
        try:
            sha, size, mtime = _hash_file(path)
        except OSError as exc:
            raise ClaimLedgerError(f"cannot hash artifact {path.name}: {exc.strerror or exc}") from exc
        name = path.relative_to(base).as_posix() if path.is_relative_to(base) else str(path)
        files[name] = {"sha256": sha, "bytes": size, "mtime_ns": mtime}
    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        with closing(_connect(db, write=True)) as conn:  # Closing without COMMIT rolls everything back.
            old = conn.execute("SELECT * FROM claims WHERE claim_id = ?", (claim,)).fetchone()
            if old is None:
                if not statement.strip():
                    raise ClaimLedgerError(f"claim {claim!r} is new and needs --statement")
                conn.execute("INSERT INTO claims VALUES (?, ?, ?)", (claim, _text(statement), now))
            elif statement.strip():
                _same_or_refuse("claim", claim, dict(old), {"statement": _text(statement)})
            if rc is not None:
                old = conn.execute("SELECT * FROM runs WHERE run_id = ?", (run,)).fetchone()
                if old is None:
                    conn.execute("INSERT INTO runs VALUES (?, ?, ?, ?)", (run, _text(command), rc, now))
                    conn.executemany("INSERT INTO artifacts VALUES (?, ?, ?, ?, ?)",
                                     [(run, name, f["sha256"], f["bytes"], f["mtime_ns"]) for name, f in files.items()])
                else:
                    known = {r["path"]: r["sha256"] for r in conn.execute("SELECT * FROM artifacts WHERE run_id = ?", (run,))}
                    _same_or_refuse("run", run, {**dict(old), "artifacts": known},
                                    {"command": _text(command), "rc": rc, "artifacts": {n: f["sha256"] for n, f in files.items()}})
            gates = {"decoy_passed": GATE.get(decoy), "perturbation_passed": GATE.get(perturbation),
                     "smoothed_slice_geomean": geomean or None}
            old = conn.execute("SELECT * FROM evidence WHERE claim_id = ? AND run_id = ? ORDER BY seq DESC LIMIT 1", (claim, run)).fetchone()
            if old is not None:  # A gate result can be added later but never changed.
                _same_or_refuse("evidence for", f"{claim} <- {run}", dict(old), {k: v for k, v in gates.items() if None not in (v, old[k])})
                gates = {k: old[k] if v is None else v for k, v in gates.items()}
            if old is None or any(old[k] != v for k, v in gates.items()):
                conn.execute("INSERT INTO evidence (claim_id, run_id, decoy_passed, perturbation_passed, smoothed_slice_geomean, cited_utc) "
                             "VALUES (?, ?, ?, ?, ?, ?)", (claim, run, *gates.values(), now))
            conn.execute("COMMIT")
    except sqlite3.Error as exc:
        raise ClaimLedgerError(f"write failed: {exc}") from exc
    return {"schema": SCHEMA, "claim": claim, "run": run, "artifacts": {name: f["sha256"] for name, f in files.items()}}


def _artifact_problem(row: sqlite3.Row, root: Path, quick: bool) -> str:
    path = root / row["path"]  # An absolute stored path replaces the root.
    try:
        info = os.stat(path)
        if quick and stat.S_ISREG(info.st_mode) and (info.st_size, info.st_mtime_ns) == (row["bytes"], row["mtime_ns"]):
            return ""
        return "" if _hash_file(path)[0] == row["sha256"] else f"HASH_MISMATCH {row['path']}"
    except OSError:
        return f"MISSING_ARTIFACT {row['path']}"


def verify(db: Path, root: Path, *, claim: str = "", quick: bool = False, require_gates: bool = False) -> dict[str, Any]:
    """State of every claim (or of one), read-only."""
    try:
        with closing(_connect(db, write=False)) as conn:
            conn.execute("BEGIN")  # One snapshot for all queries.
            links = conn.execute("SELECT e.*, r.rc FROM evidence e LEFT JOIN runs r USING (run_id) "
                                 "WHERE seq IN (SELECT max(seq) FROM evidence GROUP BY claim_id) AND ? IN ('', claim_id) ORDER BY claim_id",
                                 (claim,)).fetchall()
            files: dict[str, list[sqlite3.Row]] = {}
            for row in conn.execute("SELECT * FROM artifacts ORDER BY run_id, path"):
                files.setdefault(row["run_id"], []).append(row)
    except sqlite3.Error as exc:
        raise ClaimLedgerError(f"read failed: {exc}") from exc
    if claim and not links:
        raise ClaimLedgerError(f"unknown claim {claim!r}")
    base = root.resolve()
    checked: dict[str, list[str]] = {}  # Claims can share a run; hash its files once.
    rows = []
    for link in links:
        run = link["run_id"]
        if run not in checked:
            if link["rc"] is None:
                checked[run] = [f"MISSING_RUN {run}"]
            else:
                checked[run] = [p for p in (_artifact_problem(f, base, quick) for f in files.get(run, [])) if p]
                checked[run] += [f"RUN_FAILED rc={link['rc']}"] if link["rc"] else []
                checked[run] += [] if run in files else ["NO_ARTIFACT"]
        problems = list(checked[run])
        problems += [f"{name}_FAILED" for name, value in (("DECOY", link["decoy_passed"]), ("PERTURBATION", link["perturbation_passed"])) if value == 0]
        ungated = [name for name in ("decoy_passed", "perturbation_passed") if link[name] is None]
        if ungated and require_gates:
            problems.append("UNGATED " + ",".join(ungated))
        rows.append({
            "claim": link["claim_id"], "run": run, "state": "FAILED" if problems else "UNGATED" if ungated else "VERIFIED", "problems": problems,
            **{name: None if link[name] is None else bool(link[name]) for name in ("decoy_passed", "perturbation_passed")},
            "smoothed_slice_geomean": link["smoothed_slice_geomean"], "artifacts": len(files.get(run, [])),
        })
    return {"schema": SCHEMA, "mode": "quick" if quick else "full", "claims": rows,
            "counts": {state: sum(1 for r in rows if r["state"] == state) for state in ("VERIFIED", "UNGATED", "FAILED")}}


def inspect_ledger(db: Path = DEFAULT_DB, root: Path = DEFAULT_ROOT) -> dict[str, Any]:
    """Quick check for `runtime_doctor.py`: a missing ledger is fine, a broken one is a problem, never an exception."""
    if not os.path.lexists(db):
        return {"present": False, "counts": {}, "problems": []}
    try:
        report = verify(db, root, quick=True)
    except ClaimLedgerError as exc:
        return {"present": True, "counts": {}, "problems": [f"claim ledger: {exc}"]}
    return {"present": True, "counts": report["counts"],
            "problems": [f"claim {r['claim']} (run {r['run']}): {'; '.join(r['problems'][:3])}" for r in report["claims"] if r["problems"]]}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Claims linked to recorded runs, artifact hashes and gate results.")
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--db", type=Path, default=DEFAULT_DB)
    common.add_argument("--root", type=Path, default=DEFAULT_ROOT, help="artifact paths are stored relative to this directory")
    common.add_argument("--json", action="store_true")
    sub = ap.add_subparsers(dest="action", required=True)
    rec = sub.add_parser("record", parents=[common], help="store a claim, its run and artifact hashes")
    rec.add_argument("--claim", required=True)
    rec.add_argument("--statement", default="")
    rec.add_argument("--run", required=True)
    rec.add_argument("--rc", type=int, help="exit code of the run; omit it to cite a run without recording it")
    rec.add_argument("--command", default="")
    rec.add_argument("--artifact", action="append", default=[], metavar="PATH")
    rec.add_argument("--decoy", choices=sorted(GATE), default="")
    rec.add_argument("--perturbation", choices=sorted(GATE), default="")
    rec.add_argument("--geomean", default="", help="smoothed slice geomean, a decimal from 0 to 1")
    ver = sub.add_parser("verify", parents=[common], help="recheck runs, hashes and gates")
    ver.add_argument("--claim", default="")
    ver.add_argument("--quick", action="store_true", help="rehash only files whose size or mtime changed")
    ver.add_argument("--require-gates", action="store_true", help="fail claims whose gates were never run")
    sub.add_parser("summary", parents=[common], help="counts only, from a quick check")
    ns = ap.parse_args(argv)
    try:
        if ns.action == "record":
            result = record(ns.db, ns.root, ns.claim, ns.run, statement=ns.statement, rc=ns.rc, command=ns.command, artifacts=ns.artifact,
                            decoy=ns.decoy, perturbation=ns.perturbation, geomean=ns.geomean)
            print(json.dumps(result) if ns.json else f"recorded claim={ns.claim} run={ns.run} artifacts={len(result['artifacts'])}")
            return 0
        full = ns.action == "verify"
        report = verify(ns.db, ns.root, claim=ns.claim if full else "", quick=ns.quick if full else True, require_gates=full and ns.require_gates)
    except ClaimLedgerError as exc:
        print(f"[claim-ledger] ERROR {exc}", file=sys.stderr)
        return 2
    if ns.json:
        print(json.dumps(report if full else {k: report[k] for k in ("schema", "mode", "counts")}))
    else:
        for row in report["claims"] if full else []:
            print(f"{row['state']:<8} {row['claim']} run={row['run']} artifacts={row['artifacts']} {'; '.join(row['problems'])}".rstrip())
        print(f"[claim-ledger] mode={report['mode']} " + " ".join(f"{k.lower()}={v}" for k, v in report["counts"].items()))
    return 1 if report["counts"]["FAILED"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
