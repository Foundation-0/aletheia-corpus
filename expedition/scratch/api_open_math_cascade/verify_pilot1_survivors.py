"""Independent $0 re-verification of Pilot-1 survivors (3x -I bit-exact parity target).

Re-runs the exact oracle on (a) every Stage-2 SURVIVOR, (b) every Stage-3
re-verified identity, plus (c) the oracle self-test anchors, and checks that the
fresh verdicts match the recorded ones exactly.  Writes a deterministic
(sort_keys, timestamp-free) SURVIVOR_VERIFY_CERT.json and prints its SHA-256.
Zero bare asserts; pure stdlib; no network; no secrets touched.
"""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import oracle_filter as OF  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)


def main():
    s2 = json.loads((HERE / "STAGE2_ORACLE_VERDICTS.json").read_text(encoding="utf-8"))
    s3p = HERE / "STAGE3_OPUS_SYNTHESIS.json"
    s3 = json.loads(s3p.read_text(encoding="utf-8")) if s3p.exists() else {"reverified_identities": []}
    selftest = OF.self_test()
    check(all(ok for _, ok in selftest), "oracle self-test")
    rows = []
    for v in s2["verdicts"]:
        if v["verdict"] != "SURVIVOR":
            continue
        fresh = OF.evaluate_oracle(v["python_oracle_expr"])
        same = (fresh["verdict"] == v["verdict"] and fresh["instances_checked"] == v["instances_checked"]
                and fresh["steps"] == v["steps"])
        check(same, "stage2 parity " + v["hypothesis_id"])
        rows.append({"id": v["hypothesis_id"], "kind": "stage2_survivor", "verdict": fresh["verdict"],
                     "instances": fresh["instances_checked"], "steps": fresh["steps"], "parity": same})
    for x in s3.get("reverified_identities", []):
        fresh = OF.evaluate_oracle(x.get("python_oracle_expr"))
        same = fresh["verdict"] == x["verdict"] and fresh["instances_checked"] == x["instances_checked"]
        check(same, "stage3 parity %s/%s" % (x.get("source"), x.get("id")))
        rows.append({"id": "%s/%s" % (x.get("source"), x.get("id")), "kind": "stage3_identity",
                     "verdict": fresh["verdict"], "instances": fresh["instances_checked"],
                     "steps": fresh["steps"], "parity": same,
                     "counterexample": fresh.get("counterexample")})
    cert = {
        "selftest": {"pass": sum(ok for _, ok in selftest), "total": len(selftest)},
        "rows": rows,
        "n_stage2_survivors": sum(r["kind"] == "stage2_survivor" for r in rows),
        "n_stage3_identities": sum(r["kind"] == "stage3_identity" for r in rows),
        "n_stage3_identity_survivors": sum(r["kind"] == "stage3_identity" and r["verdict"] == "SURVIVOR"
                                           for r in rows),
        "parity_failures": FAIL,
        "status": "PASS" if not FAIL else "FAIL",
    }
    blob = json.dumps(cert, sort_keys=True, indent=1) + "\n"
    (HERE / "SURVIVOR_VERIFY_CERT.json").write_text(blob, encoding="utf-8")
    print("SURVIVOR_VERIFY status=%s survivors=%d stage3_ids=%d sha256=%s" % (
        cert["status"], cert["n_stage2_survivors"], cert["n_stage3_identities"],
        hashlib.sha256(blob.encode()).hexdigest()))
    return 0 if not FAIL else 1


if __name__ == "__main__":
    sys.exit(main())
