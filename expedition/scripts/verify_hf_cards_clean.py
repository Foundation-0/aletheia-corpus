#!/usr/bin/env python3
"""Fail-closed linter for the ahrazzle Hugging Face model/dataset/space cards.

Reusable W18-R3 / LPI-223 hygiene gate. It checks a card body for the retired
brand and internal leakage while keeping the heritage ``Silicon Concordat`` /
``siliconcordat`` names, which refer to a distinct organisation:

  * ``(?i)\\bsili(?!con\\s*cordat)``            stale Sili* brand
  * ``(?i)transverse-interp``                   retired GitHub repo name
  * ``\\b(LPI|SOP|CS|EXP-Q|KG|AUDIT)-\\d+``      internal campaign IDs
  * ``\\bW1[0-9]-[A-Z]``                        internal wave IDs (e.g. W18-R3)
  * ``/home/``                                 local absolute paths

Modes
-----
``--live`` (default)
    Fetch the live ``README.md`` of every repo listed in
    ``scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json`` (67 repos:
    62 models + 4 datasets + 1 space) and print a per-card verdict.
``--local DIR``
    Check every ``*.md`` under DIR instead (e.g. the staged cleaned cards in
    ``scratch/lpi206_ml_campaign/w18r3_work/cleaned``).

A fetch or read error is a FAILED card, never a silent skip: exit status is 0
only when every expected card was checked and zero hits were found. Contains
zero bare ``assert`` statements (explicit checks and exit codes only).

Examples
--------
  HF_HUB_OFFLINE=0 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B \\
      scripts/verify_hf_cards_clean.py --live --expect 67
  python3 -I -B scripts/verify_hf_cards_clean.py --local \\
      scratch/lpi206_ml_campaign/w18r3_work/cleaned --expect 67
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
RENAME_LOG = PROJECT / "scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json"

GATE_PATTERNS = {
    "sili": re.compile(r"(?i)\bsili(?!con\s*cordat)"),
    "transverse-interp": re.compile(r"(?i)transverse-interp"),
    "internal-id": re.compile(r"\b(LPI|SOP|CS|EXP-Q|KG|AUDIT)-\d+|\bW1[0-9]-[A-Z]"),
    "home-path": re.compile(r"/home/"),
}
HERITAGE_RE = re.compile(r"(?i)silicon[\s_-]*concordat")
TOKEN_LEFT = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-./")
TOKEN_RIGHT = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-./")


def contexts(text: str, rx: re.Pattern, width: int = 45) -> list[tuple[str, str]]:
    """Return (matched token, short context) for every non-heritage hit."""
    out: list[tuple[str, str]] = []
    for m in rx.finditer(text):
        a, b = m.start(), m.end()
        ta, tb = a, b
        while ta > 0 and text[ta - 1] in TOKEN_LEFT:
            ta -= 1
        while tb < len(text) and text[tb] in TOKEN_RIGHT:
            tb += 1
        token = text[ta:tb]
        if HERITAGE_RE.search(token):
            continue
        lo, hi = max(0, a - width), min(len(text), b + width)
        snippet = text[lo:hi].replace("\n", "\\n")
        out.append((token, snippet))
    return out


def check_text(text: str) -> list[dict[str, str]]:
    hits: list[dict[str, str]] = []
    for kind, rx in GATE_PATTERNS.items():
        for token, snippet in contexts(text, rx):
            hits.append({"kind": kind, "token": token, "context": snippet})
    return hits


def load_repos() -> list[dict[str, str]]:
    if not RENAME_LOG.exists():
        raise SystemExit(f"FAIL: rename log not found: {RENAME_LOG}")
    log = json.loads(RENAME_LOG.read_text())
    moves = log.get("huggingface", {}).get("moves", [])
    if not moves:
        raise SystemExit(f"FAIL: no huggingface.moves in {RENAME_LOG}")
    return [{"repo_id": m["new"], "repo_type": m.get("repo_type", "model")}
            for m in moves]


def with_retry(fn, what: str, attempts: int = 6):
    delay = 5.0
    for i in range(attempts):
        try:
            return fn()
        except Exception as exc:  # noqa: BLE001 - transient HF/network errors
            if i == attempts - 1:
                raise
            print(f"  retry {i + 1}/{attempts - 1} {what}: "
                  f"{type(exc).__name__}: {exc}", file=sys.stderr)
            time.sleep(delay)
            delay = min(delay * 2, 120.0)
    raise RuntimeError("unreachable")


def check_local(directory: Path, expect: int | None) -> int:
    if not directory.is_dir():
        print(f"FAIL: not a directory: {directory}", file=sys.stderr)
        return 2
    files = sorted(directory.glob("*.md"))
    if expect is not None and len(files) != expect:
        print(f"FAIL: expected {expect} cards in {directory}, found {len(files)}",
              file=sys.stderr)
        return 2
    return report(files, expect, source=str(directory))


def check_live(expect: int | None) -> int:
    os.environ["HF_HUB_OFFLINE"] = "0"
    from huggingface_hub import HfApi  # imported lazily so --local needs no HF

    repos = load_repos()
    if expect is not None and len(repos) != expect:
        print(f"FAIL: expected {expect} repos in rename log, found {len(repos)}",
              file=sys.stderr)
        return 2
    api = HfApi()
    failures: list[str] = []
    cards: list[Path] = []
    for i, repo in enumerate(repos, 1):
        rid, rtype = repo["repo_id"], repo["repo_type"]
        try:
            path = with_retry(
                lambda: api.hf_hub_download(repo_id=rid, filename="README.md",
                                           repo_type=rtype),
                f"README of {rid}",
            )
        except Exception as exc:  # noqa: BLE001 - any fetch error fails closed
            failures.append(f"{rid}: fetch failed: {type(exc).__name__}: {exc}")
            print(f"[{i:2d}/{len(repos)}] FETCH-FAIL {rid}", flush=True)
            continue
        target = Path(path)
        cards.append(target)
        print(f"[{i:2d}/{len(repos)}] fetched {rid}", flush=True)
    rc = report(cards, expect, source="live Hugging Face")
    if failures:
        for f in failures:
            print("  " + f, file=sys.stderr)
        return 1
    return rc


def report(cards: list[Path], expect: int | None, source: str) -> int:
    bad = 0
    total_hits = 0
    for card in cards:
        try:
            text = card.read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            print(f"FAIL: cannot read {card}: {exc}", file=sys.stderr)
            bad += 1
            continue
        hits = check_text(text)
        if hits:
            bad += 1
            total_hits += len(hits)
            print(f"\nFAIL {card.name} ({len(hits)} hits)")
            for h in hits[:20]:
                print(f"  [{h['kind']}] {h['token']!r} ...{h['context']}...")
    n = len(cards)
    if bad:
        print(f"\nFAIL ({bad}/{n} cards with hits; {total_hits} hits) from {source}")
        return 1
    if expect is not None and n != expect:
        print(f"\nFAIL ({n}/{expect} cards checked) from {source}")
        return 1
    print(f"\nPASS (0/{n}) from {source}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--live", action="store_true",
                      help="check all live ahrazzle cards (default)")
    mode.add_argument("--local", metavar="DIR", type=Path,
                      help="check a directory of staged README.md cards")
    ap.add_argument("--expect", type=int, default=None,
                    help="require exactly this many cards (e.g. 67)")
    args = ap.parse_args()
    if args.local is not None:
        return check_local(args.local, args.expect)
    return check_live(args.expect)


if __name__ == "__main__":
    raise SystemExit(main())
