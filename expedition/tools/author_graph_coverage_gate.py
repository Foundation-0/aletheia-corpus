#!/usr/bin/env python3
"""Fail a claimed public author-graph census if its evidence is incomplete.

This is a standalone preflight, not a globally installed portal hook.
The expected count must come from an independently fetched public profile.
"""
import argparse
import json
import sys
from pathlib import Path


def main():
    p = argparse.ArgumentParser()
    p.add_argument("graph", type=Path)
    p.add_argument("--expected-public", required=True, type=int)
    args = p.parse_args()
    try:
        rows = json.loads(args.graph.read_text())
        if not isinstance(rows, list):
            raise ValueError("graph must be a list")
        if args.expected_public < 0 or len(rows) != args.expected_public:
            raise ValueError(f"count {len(rows)} != expected {args.expected_public}")
        if any(not isinstance(r, dict) or r.get("isPrivate") is not False for r in rows):
            raise ValueError("every entry must be explicitly public")
        names = [r.get("name") for r in rows]
        if any(not isinstance(n, str) or not n for n in names) or len(set(names)) != len(names):
            raise ValueError("missing or duplicate repository name")
    except (OSError, ValueError, TypeError) as exc:
        print(f"INCOMPLETE: {exc}", file=sys.stderr)
        return 1
    print(f"PASS: {len(rows)} public repositories; manual triage still required")
    return 0


if __name__ == "__main__":
    sys.exit(main())
