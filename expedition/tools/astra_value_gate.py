#!/usr/bin/env python3
"""SOP-26 / LPI-39 Tangible-Value & Frontier-Novelty Admission Gate.

Fail-closed guard preventing rote textbook-certificate repos and rote Lean
re-codification of known mathematics from consuming frontier Astra 6.3 Ultra
or swarm compute. Every brief must declare a concrete tangible deliverable
(production code/kernel/model/product or genuinely open N1/N2 conjecture)
and explain why frontier intelligence is required.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ALLOWED_CATEGORIES = frozenset(
    {
        "PRODUCTION_SYSTEM",
        "HACKATHON_BENCHMARK",
        "COMMERCIAL_PRODUCT",
        "FRONTIER_OPEN_PROBLEM",
        "DISCOVERY_FRAMEWORK",
    }
)

BANNED_PATTERNS = (
    (
        "rote_standalone_certs_repo",
        re.compile(
            r"brand-new,\s+standalone,\s+public\s+\*\*Apache-2\.0\*\*\s+repository[\s\S]{0,160}-certs\b",
            re.IGNORECASE,
        ),
    ),
    (
        "rote_lean_foundation_wave",
        re.compile(
            r"packages/exact-cert-foundations-\d+-lean",
            re.IGNORECASE,
        ),
    ),
    (
        "rote_theorem_count_quota",
        re.compile(
            r"shattering\s+\d[\d,]+\+?\s*\[\]\s*hosted|targeting\s*>=\s*\d{3,}\s+public\s+\[\]",
            re.IGNORECASE,
        ),
    ),
)

REQUIRED_METADATA_KEYS = (
    "VALUE_GATE_CATEGORY",
    "TANGIBLE_DELIVERABLE",
    "WHY_FRONTIER_ULTRA",
    "ANTI_ROTE_CONFIRMATION",
)


def parse_gate_headers(text: str) -> dict[str, str]:
    found: dict[str, str] = {}
    for line in text.splitlines()[:40]:
        stripped = line.strip().lstrip("-* ").strip()
        for key in REQUIRED_METADATA_KEYS:
            prefix = f"{key}:"
            if stripped.startswith(prefix):
                found[key] = stripped[len(prefix) :].strip()
    return found


def evaluate_brief(text: str) -> tuple[bool, list[str], dict[str, str]]:
    errors: list[str] = []
    for code, pattern in BANNED_PATTERNS:
        if pattern.search(text):
            errors.append(f"BANNED_PATTERN:{code}")

    headers = parse_gate_headers(text)
    for key in REQUIRED_METADATA_KEYS:
        val = headers.get(key, "")
        if not val:
            errors.append(f"MISSING_HEADER:{key}")
        elif key == "VALUE_GATE_CATEGORY" and val not in ALLOWED_CATEGORIES:
            errors.append(
                f"INVALID_CATEGORY:{val} (allowed: {sorted(ALLOWED_CATEGORIES)})"
            )
        elif key != "VALUE_GATE_CATEGORY" and len(val) < 20:
            errors.append(f"TOO_SHORT:{key} (<20 chars)")

    return (len(errors) == 0), errors, headers


def run_self_test() -> int:
    bad_cert = (
        "# Exact Certificate\n"
        "Build, verify, benchmark, and publish a brand-new, standalone, public "
        "**Apache-2.0** repository under `Foundation-0/foo-bar-certs`.\n"
    )
    ok1, errs1, _ = evaluate_brief(bad_cert)
    if ok1 or not any("rote_standalone_certs_repo" in e for e in errs1):
        sys.stderr.write(f"SELF_TEST_FAIL bad_cert: ok={ok1} errs={errs1}\n")
        return 1

    bad_lean = (
        "VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM\n"
        "TANGIBLE_DELIVERABLE: Add packages/exact-cert-foundations-12-lean theorems\n"
        "WHY_FRONTIER_ULTRA: Long enough explanation for testing purposes here.\n"
        "ANTI_ROTE_CONFIRMATION: Verified no textbook cert factory involved here.\n"
    )
    ok2, errs2, _ = evaluate_brief(bad_lean)
    if ok2 or not any("rote_lean_foundation_wave" in e for e in errs2):
        sys.stderr.write(f"SELF_TEST_FAIL bad_lean: ok={ok2} errs={errs2}\n")
        return 1

    good = (
        "VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM\n"
        "TANGIBLE_DELIVERABLE: Solve Hone-X E8 readout quantization drop and ship GPU training code.\n"
        "WHY_FRONTIER_ULTRA: Requires diagnosing recurrent state-readout quantization collapse and proving a new fix.\n"
        "ANTI_ROTE_CONFIRMATION: Zero standalone textbook cert repos and zero rote Lean codification.\n"
        "\n# Mission body\n"
    )
    ok3, errs3, _ = evaluate_brief(good)
    if not ok3 or errs3:
        sys.stderr.write(f"SELF_TEST_FAIL good: ok={ok3} errs={errs3}\n")
        return 1

    sys.stdout.write(json.dumps({"self_test": "PASS", "cases": 3}) + "\n")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Enforce LPI-39 Tangible-Value & Frontier-Novelty Gate."
    )
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("brief_paths", nargs="*", type=Path)
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()
    if not args.brief_paths:
        parser.error("Provide --self-test or at least one brief path.")

    all_ok = True
    results = []
    for path in args.brief_paths:
        text = path.read_text(encoding="utf-8")
        ok, errors, headers = evaluate_brief(text)
        all_ok = all_ok and ok
        results.append(
            {
                "path": str(path),
                "ok": ok,
                "category": headers.get("VALUE_GATE_CATEGORY", ""),
                "errors": errors,
            }
        )

    sys.stdout.write(json.dumps({"all_ok": all_ok, "results": results}) + "\n")
    return 0 if all_ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
