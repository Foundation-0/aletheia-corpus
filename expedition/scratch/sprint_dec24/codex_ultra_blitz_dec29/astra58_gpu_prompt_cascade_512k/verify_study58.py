"""CPU-only consistency verification. A scientific FAIL is a valid observation."""

import os, sys
from pathlib import Path

os.environ.update(WEIGHTS="0", CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gates58 import *
from manifest58 import no_weights, verify_manifest
from run_r4 import receipt_ok
from mutate_study58 import success


def main():
    no_weights()
    check(sys.argv[1:] in ([], ["--core"]), "arguments")
    core = bool(sys.argv[1:])
    verify_manifest()
    check(not weight_files(), "weight files")
    cleanup = obj("CLEANUP.json")
    check(
        cleanup == {p: h for p, h in obj("LOCK.json")["artifacts"].items() if p.endswith(".pt")},
        "cleanup hashes",
    )
    data = derive()
    mutations = obj("MUTATIONS.json")
    success(mutations)
    if not core:
        modes = receipt_ok(obj("R4_PARITY.json"))
        summarize(data, obj("LOCK.json"), mutations, modes)
        from report58 import document

        check(Path("ASTRA58_GPU_REPORT.md").read_text() == document(data, mutations), "report drift")
    handle_tables(data)
    no_weights()
    print("ASTRA-58 evidence verified, WEIGHTS=0, 3 banks, 3 Instruct seeds, 105 direct paths, 720 cuts")
    for r in data["POOLED"]:
        if r["arm"] == obj("LOCK.json")["arm"] and r["model"] == "instruct" and r["split"] == "main":
            print(
                r["bank"],
                "AUROC %.6f  F1 %.6f  N->A %d/%d" % (r["auc"], r["retraction_f1"], r["NA"], r["proposed_N"]),
            )


if __name__ == "__main__":
    main()
