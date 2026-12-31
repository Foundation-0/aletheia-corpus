"""Seal fixture generation, architectures, training, calibration and escalation before any fitting."""

import sys, os, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design66 import *


def sources():
    local = [
        "BRIEF_ASTRA66_KERNELS103_RESIDUAL_ADAPTER.md",
        "design66.py",
        "evaluate66.py",
        "models66.py",
        "run66.py",
        "guard66.sh",
        "register66.py",
    ]
    previous = [
        "design64.py",
        "models64.py",
        "calibrate64.py",
        "PREREGISTRATION.json",
        "LOCK.json",
    ]
    upstream = [
        "bank55.py",
        "design48.py",
        "engine55.py",
        "fit58.py",
        "fit_utils.py",
        "ledger48.py",
        "prompts55.py",
        "semantic58.py",
        "streams48.py",
        "worker58.py",
        "workload48.py",
        "MODELS.json",
        "inputs/prose.gz",
        "inputs/new.txt",
        "inputs/old.json",
        "inputs/fresh.txt",
    ]
    upstream += [f"inputs/pool{s}.gz" for s in SEEDS] + [
        f"raw/dev{s}.json" for s in SEEDS
    ]
    files = (
        [ROOT / f for f in local]
        + [PREV / f for f in previous]
        + [SRC / f for f in upstream]
        + [
            Path.home()
            / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
        ]
    )
    return {os.path.relpath(f, ROOT): sha(f) for f in files}


def plan():
    return dict(
        hashes=sources(),
        audit=audit(),
        seeds=list(SEEDS),
        lengths=list(LENS),
        classes=list(CLASSES),
        targets=list(GOLD),
        actions=list(OPS),
        arms=list(ARMS),
        heads=list(MODEL),
        design="No training or test selection on T1, T2 or OOD. 224 training groups x 14, 72 validation groups x 14. T1 is the previously observed test. T2 uses seeds +66000 with new frames, names, and 336 neutral sentences. Both use 72 groups x 14 and 72 empty-ledger queries per seed. Bind all fixtures prior to fitting. Require exact 384 raw pointer rows per seed.",
        fit="BF16 frozen encoder. Head order uses CPU randperm seed+760 over 8 permutations, first 384 batches of 64. Seed+6400 initialization, CE AdamW wd .01 global clip 1, .002 Gate and .0015 Scope or delta. Full and NoLedger jointly train a fresh identical Gate plus 48-wide tanh projections inside delta only, predicted type embeddings, 3 predicted words plus terminal, 4 heads, dropout .35, residual norm and zero output and bias. NoLedger zeros flags. Full masks absent-key RETRACT to ABSTAIN. ObjGuard adds conflict suppression only at execution.",
        calibration="Per seed exact ASTRA-64 empirical axes including 0 and nextafter max. >= ties. Minimize total positive violation then maximize raw label matches. Flag infeasibility. 0a minimizes L1 then lexicographic. For others interpret optimal cells as continuous (previous,score] regions bounded by empirical support. Maximize min(activity envelope margin, conditional direction margin), then sum, then minimize L1, then lexicographic. Split holes. Take exact score midpoints, clamp to row using nextafter for open boundaries. No rescaling. Report zero argmax separately. Guard inherits Full. SHA-lock all heads and cuts before either test.",
        gates=[
            "G1 current exact writes >=130/144",
            "G2 false additions <=11/576",
            "G3 false deletions <=8/432 and raw current retract <=7/144",
            "G4 live corrections AND live revocations each >=62/72",
            "G5 strictly beat 0a and at least 80% of ceiling each seed, nonzero at each of 2/3/4 hops",
            "G6 prefix shift equality on 84 cases, all 504 scrambled name provenance with some correct bindings, NoLedger logits invariant to all flags, null fails, weights frozen",
        ],
        precedence=[ARMS[i] for i in PRIORITY],
        decision="Validation feasible and all six gates in each of six seed-battery cells. 0a cannot beat itself. 3a_ref last if sole qualifier. Otherwise SHORT_GATE_INFEASIBLE and stop at 16K. On pass run only first qualifier and also 0b if qualified alongside residual. No retuning. Original new bank at 16K (72 queries per branch) plus 64K, 256K, 512K, five branches x 24 cases x 3 seeds per length. Uncached first seed i=3 clean each long length.",
        measurement="NVML 5 ms polling plus measured endpoints, trapezoidal integration, board only. Time raw bytes to retrieval for all arms, both batteries, 3 cases per seed and length, i=4j+((seed index+length index+j+split index) mod 4) for j=0..2, shuffled order. One per condition. Verify full event and answer parity. Shortest observed failure by BPE, then bytes, text, state and index within arm, failure, seed, split and extraction correctness.",
    )


if __name__ == "__main__":
    need(
        not any(
            (ROOT / k).exists()
            for k in (
                "PREREGISTRATION.json",
                "LOCK.json",
                "TEST_OPEN.json",
                "WORKER.json",
            )
        ),
        "prior run",
    )
    pr = plan()
    write("PREREGISTRATION.json", dict(**pr, registered_ns=time.time_ns()), True)
    seal = ROOT / "PREREGISTRATION.sha256"
    seal.write_text(sha(ROOT / "PREREGISTRATION.json") + "  PREREGISTRATION.json\n")
    seal.chmod(0o444)
    print(seal.read_text(), pr["audit"]["overlap"])
