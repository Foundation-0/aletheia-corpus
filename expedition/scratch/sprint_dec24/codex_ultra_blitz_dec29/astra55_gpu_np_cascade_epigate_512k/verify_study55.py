"""Offline re-derivation of both suites and the sealed validation choice."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release55 import *
from figure55 import figure


def verify():
    check_environment()
    check(
        sys.argv[1:] in ([], ["--check-local-weights"]), "usage: verify_study55.py [--check-local-weights]"
    )
    validate_release()
    local = obj("LOCAL_WEIGHTS.json")
    check_local_receipt(local)
    if sys.argv[1:]:
        check(local_check() == local, "local snapshots")
        print("Rehashed both offline snapshots, both BF16 parameter sets and the tokenizer subset.")
    shared, trials = get_tables()
    check(Path("FACTUALITY.svg").read_text() == figure(shared, trials), "figure reconstruction")
    tables = flatten(shared, trials)
    mutations = obj("MUTATIONS.json")
    verify_mutations(mutations)
    building = os.environ.get("ASTRA55_BUILD", "")
    if building == "measure":
        check(
            all(not Path(f).exists() for f in FINAL_FILES),
            "initial measurement only",
        )
    else:
        from paper55 import report

        runs = obj("R4_PARITY.json")
        modes = check_r4(runs)
        gates = all_gates(shared, trials, mutations, modes, read_receipt())
        tables.update(GATE_CRITERIA=gates, GATES=scorecard(gates))
        check(
            Path(REPORT).read_text() == report(shared, trials, gates, mutations, runs), "report reproduction"
        )
    check_tables(tables)
    check_environment()
    print(
        "ASTRA55 verified",
        sum(r["status"] == "complete" for r in shared["WORKERS"]),
        "complete of",
        len(shared["COVERAGE"]),
        "planned workers,",
        sum(r["status"] == "incomplete" for r in shared["WORKERS"]),
        "incomplete,",
        len(tables["LIVE"]),
        "branches,",
        sum(r["clauses"] for r in tables["LIVE"]),
        "replay steps, WEIGHTS=0",
    )


if __name__ == "__main__":
    verify()
