#!/usr/bin/env python3
"""Reusable hygiene and frontmatter auditor for public repos and math0 blog posts."""
import pathlib
import re
import sys

PAT_HOME = re.compile(r"/home/[a-zA-Z0-9_.-]+|\bshahid\b")
PAT_ID = re.compile(
    r"\b(?:LPI-\d+|SOP-\d+[a-z]?|CS-\d+|EXP-[A-Z0-9-]+|AUDIT-\d+|Track\s+S\d+|SGQ4|G[1-4]-R\d+|KG-\d+)\b"
)
PAT_PRIV = re.compile(r"\b[REDACTED_SECRET:private_org_ref]\b|[REDACTED_SECRET:private_org_ref]\b|[REDACTED_SECRET:private_org_ref]\b|opus56_full_export")
PAT_DASH = re.compile(r"[\u2013\u2014]")


def audit_file(path: pathlib.Path, check_dash: bool = True) -> dict:
    text = path.read_text(encoding="utf-8", errors="replace")
    return {
        "home": PAT_HOME.findall(text)[:5],
        "id": PAT_ID.findall(text)[:5],
        "priv": PAT_PRIV.findall(text)[:5],
        "dash": len(PAT_DASH.findall(text)) if check_dash else 0,
        "words": len(text.split()),
        "bytes": path.stat().st_size,
    }


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: audit_hygiene.py <path> [paths...]")
        return 2
    fail = 0
    for arg in argv[1:]:
        p = pathlib.Path(arg)
        if p.is_dir():
            pyc = sum(1 for _ in p.rglob("__pycache__"))
            hits = {"home": 0, "id": 0, "priv": 0, "dash": 0, "pyc": pyc, "files": 0}
            details = []
            for f in sorted(p.rglob("*")):
                if not f.is_file():
                    continue
                if any(part in {".git", ".lake", "__pycache__", "node_modules"} for part in f.parts):
                    continue
                if f.suffix not in {".py", ".md", ".lean", ".yml", ".yaml", ".json", ".toml"}:
                    continue
                hits["files"] += 1
                res = audit_file(f, check_dash=(f.suffix in {".py", ".md", ".lean"}))
                for k in ("home", "id", "priv"):
                    if res[k]:
                        hits[k] += 1
                        details.append(f"{f.name}:{k}={res[k]}")
                if res["dash"]:
                    hits["dash"] += res["dash"]
                    details.append(f"{f.name}:dash={res['dash']}")
            print(f"DIR {p.name}: {hits}")
            for d in details[:10]:
                print(f"  HIT {d}")
            if hits["home"] or hits["id"] or hits["priv"] or hits["dash"] or hits["pyc"]:
                fail = 1
        elif p.is_file():
            res = audit_file(p, check_dash=True)
            ok = not (res["home"] or res["id"] or res["priv"] or res["dash"])
            print(f"FILE {p.name}: ok={ok} words={res['words']} bytes={res['bytes']} home={res['home']} id={res['id']} priv={res['priv']} dash={res['dash']}")
            if not ok:
                fail = 1
        else:
            print(f"MISSING {p}")
            fail = 1
    return fail


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
