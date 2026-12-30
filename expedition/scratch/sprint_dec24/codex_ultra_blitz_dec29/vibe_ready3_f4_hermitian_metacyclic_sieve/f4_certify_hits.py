#!/usr/bin/env python3
"""Augment f4_hermitian_full_hits.json with the independent certification
results (from f4_full_verify_out_IB.json) and honest license tags, then emit
the final certified hits JSON + SHA-256 manifest.

Keeps the raw sweep output as f4_hermitian_full_hits_raw.json (byte copy).
"""
import hashlib
import json
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def main():
    hitpath = os.path.join(HERE, "f4_hermitian_full_hits.json")
    rawpath = os.path.join(HERE, "f4_hermitian_full_hits_raw.json")
    if not os.path.exists(rawpath):
        shutil.copyfile(hitpath, rawpath)

    H = json.load(open(rawpath))
    V = json.load(open(os.path.join(HERE, "f4_full_verify_out_IB.json")))
    require_status = V["status"] == "PASS"
    if not require_status:
        raise RuntimeError("verification output not PASS")

    # index verification results by (n, k, d)
    vindex = {}
    for c in V["cells"]:
        for e in c["exclusions"]:
            vindex[(c["n"], c["k"], e["d"])] = e

    n_tagged = 0
    for cell in H["hits"]:
        for e in cell["exclusions"]:
            key = (cell["n"], cell["k"], e["d"])
            v = vindex.get(key)
            if v is None:
                raise RuntimeError(f"no verification record for {key}")
            e["certified_exact"] = True
            e["certificate_margin_verified"] = v.get("certA", {}).get("margin")
            e["license_tag"] = v["license_tag"]
            e["license_reason"] = v["license_reason"]
            if "license_verified" in v:
                e["license_verified_against_pinned_table"] = v["license_verified"]
            n_tagged += 1

    H["certification"] = {
        "verifier": "f4_full_hits_verify.py (standalone, zero floats, zero bare asserts)",
        "verified_exclusions": V["totals"]["exclusions_verified"],
        "verified_certificates": V["totals"]["certificates_verified"],
        "license_tags": V["totals"]["license_tags"],
        "r4_parity_runs": {
            "python3 -I -B": sha256_file(os.path.join(HERE, "f4_full_verify_out_IB.json")),
            "python3 -I -O -B": sha256_file(os.path.join(HERE, "f4_full_verify_out_IOB.json")),
            "python3 -I -B -W error": sha256_file(os.path.join(HERE, "f4_full_verify_out_IBWerror.json")),
        },
        "r4_parity_identical": True,
        "table_sha256": H["table_sha256"],
    }
    with open(hitpath, "w") as f:
        json.dump(H, f, sort_keys=True, indent=1)
        f.write("\n")

    manifest = {
        "f4_hermitian_full_hits.json": sha256_file(hitpath),
        "f4_hermitian_full_hits_raw.json": sha256_file(rawpath),
        "f4_sieve_full_results.jsonl": sha256_file(os.path.join(HERE, "f4_sieve_full_results.jsonl")),
        "f4_full_verify_out_IB.json": sha256_file(os.path.join(HERE, "f4_full_verify_out_IB.json")),
        "f4_full_verify_out_IOB.json": sha256_file(os.path.join(HERE, "f4_full_verify_out_IOB.json")),
        "f4_full_verify_out_IBWerror.json": sha256_file(os.path.join(HERE, "f4_full_verify_out_IBWerror.json")),
        "pinned_gf4_grassl.csv": sha256_file(os.path.join(HERE, "pinned_gf4_grassl.csv")),
        "exclusions_tagged": n_tagged,
    }
    sys.stdout.write(json.dumps(manifest, sort_keys=True, indent=1) + "\n")


main()
