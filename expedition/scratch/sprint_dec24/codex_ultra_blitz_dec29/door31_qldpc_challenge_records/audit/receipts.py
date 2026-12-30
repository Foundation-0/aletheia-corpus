"""Check every local submission and proof receipt against the staged files."""

from pathlib import Path
import json
import hashlib
import os
import sys
import re

root = Path(__file__).resolve().parent.parent
os.chdir(root)
r = Path("receipts")
pin = Path("audit/pin.txt").read_text().strip()


def need(ok, why):
    if not ok:
        raise ValueError(why)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def ok(folder, name):
    need((folder / (name + ".rc")).read_text().strip() == "0", str(folder / name))


def audit(slug, partial=False):
    folder = r / slug
    p = Path("pr_staging/codes", slug + ".json")
    code = load(p)
    block = load(folder / "submit.json")
    need(
        block["ok"]
        and block["exit_code"] == 0
        and block["novelty"]
        == {
            "board_advancing": True,
            "ties": [],
            "dominated_by": [],
            "side_by_side": [],
        },
        slug + " CLI",
    )
    need(
        block["slug"] == slug
        and block["entry"]["slug"] == slug.removesuffix("-b")
        and (block["n"], block["k"], block["d"])
        == (code["n"], code["k"], code["distance"]["d"]),
        "submission changed",
    )
    submit = folder / "submit.rc"
    if submit.exists():
        ok(folder, "submit")
    v = {}
    d = code["distance"]["d"]
    for key in ("verify", "circuit"):
        a = load(folder / (key + ".log"))
        need(a["ok"] and all(c["ok"] for c in a["checks"]), key)
        v[key] = len(a["checks"])
    milp = load(folder / "milp.log")
    need(
        milp["d_exact"]
        and milp["d"] == d
        and all(milp["sides"][s]["exact"] for s in "XZ"),
        "MILP",
    )
    cert = load(Path("pr_staging/certs", slug + ".json"))
    replay = (folder / "replay.log").read_text().splitlines()
    for line in replay[:2]:
        proof = json.loads(line)
        c = cert["sides"][proof["side"]]
        need(
            proof["W"] == d - 1
            and c["ladder"][-1]["cnf_sha256"] == proof["cnf_sha256"]
            and proof["outcome"] == "verified",
            "proof replay",
        )
    need(
        replay[-1].startswith("2 of 2 sides verified, 0 contradicted, 0 unfinished"),
        "replay",
    )
    need("preflight: OK" in (folder / "preflight.log").read_text(), "preflight")
    need(
        "each holds a point of its own" in (folder / "frontier.log").read_text(),
        "frontier",
    )
    need(
        "no entry of this PR matches" in (folder / "duplicates.log").read_text(),
        "pending duplicates",
    )
    checks = "verify circuit milp integrity authorship blobs tree orphans budget certs prose verify_all preflight duplicates frontier".split()
    if not partial:
        checks.extend(["budget_ci", "trusted_board", "gate"])
    if (folder / "trusted.cmd").exists():
        checks.append("trusted")
    if slug == "13-9-2" and not partial:
        checks.append("full_13")
    if slug == "76-13-5":
        checks.append("peer-audit")
        peer = load(folder / "peer-audit.json")
        need(
            peer["decision"].startswith("credible:")
            and peer["exit_code"] == 0
            and peer["pair_depth"] == 10,
            "peer",
        )
        need(load(folder / (slug + ".json"))["checks"] == code["checks"], "peer matrix")
    for item in checks:
        ok(folder, item)
    full = "full_13" if slug == "13-9-2" and not partial else "verify_all"
    log = (folder / (full + ".log")).read_text()
    need(
        "12087/12087 passed" in log
        or partial
        and slug == "13-9-2"
        and "4/4 passed" in log,
        "complete board",
    )
    need(
        any(l.startswith(f"PASS  codes/{slug}.json ") for l in log.splitlines()),
        "verdict",
    )
    if not partial:
        pr = (folder / "trusted_board.log").read_text()
        m = re.search(r"(\d+)/(\d+) passed; (\d+) unchanged", pr)
        need(
            m
            and m[1] == m[2]
            and int(m[1]) + int(m[3]) == 12087
            and f"PASS  codes/{slug}.json " in pr,
            "trusted board",
        )
    kind = "trusted" if "trusted" in checks else "gate"
    if partial and not (folder / (kind + ".rc")).exists():
        print(slug, "awaiting gate")
        return None
    receipt = folder / (kind + "-receipt") / (slug + ".json")
    record = load(receipt)
    t = record["trusted_validation"]
    sub = record["submission"]
    need(
        sub["sha256"] == digest(p)
        and sub["base_sha"] == pin
        and sub["head_sha"] == (folder / "local_commit.txt").read_text().strip(),
        "hash",
    )
    need(
        t["verifier_commit"] == pin
        and t["validator_source_sha256"]
        == digest(Path("upstream_qldpc_challenge/verify/validate_candidate.py")),
        "verifier",
    )
    need(
        t["structural_result"] == "passed"
        and record["frontier"]["board_advancing"]
        and not record["frontier"]["dominated_by"],
        "advance",
    )
    need(
        record["routing"]["status"] == "eligible_under_current_checks"
        and not any(record["deduplication"].values()),
        "eligibility",
    )
    dist = t["distance_gate"]
    circ = dist["circuit"]
    need(
        dist["deep"]
        and not dist["refuted"]
        and circ["searched"]
        and not circ["failed"]
        and not circ["refuted"]
        and len(circ["notes"]) == 2,
        "trusted gate",
    )
    print(slug, v, "eligible", record["frontier"]["cell"], sub["sha256"], flush=True)
    return dict(
        slug=slug,
        receipt=str(receipt),
        checks=v,
        gate=kind,
        full=full,
        seed=t["validator_seed"],
        trials=dist["fast_trials"],
        sha256=sub["sha256"],
        class_pair=record["frontier"]["cell"],
    )


if __name__ == "__main__":
    partial = "--partial" in sys.argv
    for test in (
        "isolated",
        "optimized",
        "warnings",
        "verify-pin",
        "history-retest",
        "transversal-retest",
        "witness-replay",
        "rotation",
        "drat",
        "dedup",
    ):
        ok(r, test)
    need("12086/12086 passed" in (r / "verify-pin.log").read_text(), "baseline")
    need((r / "drat.log").read_text().count("s VERIFIED") == 24, "retained proofs")
    need(
        digest(Path("verify_door31_qldpc.py"))
        in (r / "independent-source.txt").read_text(),
        "source",
    )
    lines = [
        (r / (name + ".log")).read_text().splitlines()
        for name in ("isolated", "optimized", "warnings")
    ]
    need(lines[0][1:] == lines[1][1:] == lines[2][1:], "independent reports differ")
    names = [json.loads(l)["slug"] for l in lines[0][1:-1]]
    need(
        len(names) == 6
        and set(names) == {f.stem for f in Path("pr_staging/codes").glob("*.json")},
        "staged set",
    )
    result = [audit(slug, partial) for slug in names]
    if not partial:
        ok(r, "suite0")
        ok(r, "io-retest")
        ok(r, "view")
        need("2 passed" in (r / "io-retest.log").read_text(), "I/O retest")
        failures = re.findall(
            r"^FAILED ([^ ]+)", (r / "suite1-clean.log").read_text(), re.M
        )
        need(
            len(failures) == 2
            and all(
                "verify/test_verifier.py::" + t in (r / "suite1-clean.log").read_text()
                for t in ("test_main", "test_board_reports_memoized_per_board_state")
            ),
            "shard 1 failures",
        )
        ok(r, "package-final")
        for which, count in [(2, 4), (3, 1)]:
            failed = re.findall(
                r"^FAILED (.*)$", (r / f"suite{which}.log").read_text(), re.M
            )
            need(
                len(failed) == count
                and all(
                    line.startswith(
                        (
                            "research/audits/test_permutation_audit.py::",
                            "research/audits/test_permutation_equivalence.py::",
                            "verify/test_transversal_gates.py::test_existing_board_files_still_validate",
                        )
                    )
                    for line in failed
                ),
                "test failures",
            )
        (r / "validated.json").write_text(json.dumps(result, indent=2) + "\n")
