#!/usr/bin/env python3
"""Verify 3x R4 byte-identical SHA-256 parity for W18-A5C Base (B) and Instruct (I) and merge."""
import hashlib
import json
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
SCRIPT = BASE / "scripts" / "probe_w18a5c_fast_cached.py"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_triplet(tag: str) -> tuple[dict, str, dict[str, str]]:
    files = {
        "r1_-I_-B": BASE / f"w18a5c_{tag}_r1.json",
        "r2_-I_-O_-B": BASE / f"w18a5c_{tag}_r2.json",
        "r3_-I_-B_-W_error": BASE / f"w18a5c_{tag}_r3.json",
    }
    shas: dict[str, str] = {}
    for label, path in files.items():
        if not path.is_file():
            raise RuntimeError(f"Missing {tag} output: {path}")
        shas[label] = sha256_file(path)
    unique_shas = set(shas.values())
    if len(unique_shas) != 1:
        raise RuntimeError(f"3x R4 SHA mismatch for {tag}: {shas}")
    data = json.loads(files["r1_-I_-B"].read_text(encoding="utf-8"))
    if data.get("status") != "COMPLETE":
        raise RuntimeError(f"{tag} status not COMPLETE: {data.get('status')}")
    return data, next(iter(unique_shas)), shas


def main() -> int:
    script_sha = sha256_file(SCRIPT)
    if len(sys.argv) == 3 and sys.argv[1] == "--check":
        p = Path(sys.argv[2])
        if not p.is_file():
            return 1
        d = json.loads(p.read_text(encoding="utf-8"))
        return 0 if d.get("status") == "COMPLETE" and d.get("script_sha256") == script_sha else 1
    b_data, b_sha, b_shas = verify_triplet("B")
    i_data, i_sha, i_shas = verify_triplet("I")
    if b_data.get("script_sha256") != script_sha or i_data.get("script_sha256") != script_sha:
        raise RuntimeError("script_sha256 mismatch across runs")
    merged = {
        "suite": "W18-A5C",
        "status": "COMPLETE",
        "script": str(SCRIPT.name),
        "script_sha256": script_sha,
        "r4_parity": {
            "B": {"identical": True, "sha256": b_sha, "runs": b_shas},
            "I": {"identical": True, "sha256": i_sha, "runs": i_shas},
        },
        "models": {
            "B": b_data,
            "I": i_data,
        },
    }
    out = BASE / "w18a5c_results_complete.json"
    out.write_text(json.dumps(merged, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    merged_sha = sha256_file(out)
    print(f"MERGED_OK script_sha={script_sha[:12]} B_sha={b_sha[:12]} I_sha={i_sha[:12]} merged_sha={merged_sha[:12]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
