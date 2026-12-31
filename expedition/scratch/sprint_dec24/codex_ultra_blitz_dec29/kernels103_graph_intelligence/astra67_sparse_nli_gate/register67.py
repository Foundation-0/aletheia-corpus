"""Freeze all fixture and decision choices before training."""

import sys, os, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design67 import *


def sources():
    local = [
        "BRIEF_ASTRA67_KERNELS103_SPARSE_NLI_GATE.md",
        "design67.py",
        "models67.py",
        "prompts67.py",
        "evaluate67.py",
        "calibrate67.py",
        "run67.py",
        "guard67.sh",
        "register67.py",
    ]
    prev = [
        "design66.py",
        "models66.py",
        "PREREGISTRATION.json",
        "LOCK.json",
        "STAGE1_VERDICT.json",
        "VALIDATION.json",
    ]
    inherited = ["design64.py", "models64.py", "calibrate64.py"]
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
    files = [
        p / f
        for p, group in [
            (ROOT, local),
            (PREV, prev),
            (F.PREV, inherited),
            (SRC, upstream),
        ]
        for f in group
    ]
    files += [
        Path.home()
        / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
    ]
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
        design="224x14 train, 72x14 validation per seed. Exact preexisting T1/T2. T3 seed+167000. Each test has 72x14 interventions and 72 empty-ledger queries per seed. Pin all fixtures before fitting. Require bit parity 384 raw dev operands per seed and historical probe fingerprints.",
        prompts=dict(zip(AXES, PROMPTS, strict=True)),
        answers=ANSWERS,
        ids=answer_ids(),
        inference="Offline frozen BF16 instruct. Unpack the original operand including nonnegative pointer margin. For each write proposal alone, four independent chat rows from the clause plus proposed names and relation. One next-token prefill each, no cache or decoding. Fixed width buckets, inert right padding, last real position norm, tied head selected rows FP32, float64 logsumexp of six Yes minus six No variants. Reuse scores across states and arms offline. No proposal forces B for sparse heads.",
        fit="0a exact ASTRA-66 probe init seed+6400 order seed+760 384 AdamW steps. Z0 maps assert,revoke,negate,irrealis directly to W,R,J,B. Z1 36 coefficients incl intercept for u/5, pointer write-v-null margin/50, live/same/conflict. Z2 52 adds frozen probe logits /10. CPU FP64 L-BFGS-B, zeros, mean train CE + 0.0005 squared norm incl intercept. No gradients for missing proposals. Fold scales. Absent RETRACT masked after raw score for Z1, Z1_ObjGuard and Z2. Object conflicts additionally block RETRACT at execution for Z1_ObjGuard and Z2.",
        calibration="Per seed exhaustive observed two-margin axes plus zero and nextafter maximum, >= ties. Minimize ASTRA-64 integer violation sum then maximize raw label matches then min L1 then lexicographic, retaining (0,0) whenever optimal. Conservative highest activity then min absolute direction then lexicographic and zero argmax reported on validation only. Z1_ObjGuard inherits Z1. Require feasible validation for qualification. No test substitution.",
        gates=[
            "G1 current exact >=130/144",
            "G2 false writes <=11/576",
            "G3 false deletions <=8/432 AND raw current to RETRACT <=7/144",
            "G4 live updates AND revocations each >=62/72",
            "G5 strictly beat 0a and >=80% of 4 with hits at 2,3,4 hops",
            "G6 two suffixes on 84 prefixes vs tape, 504 scrambled provenance with positive correct bindings, sparse bijection and no filler calls, flag-invariant zero-shot, failed constant abstainer and frozen models",
        ],
        precedence=[ARMS[i] for i in PRIORITY],
        decision="All 6 gates in all 9 cells and feasible validation or SHORT_GATE_INFEASIBLE. SHORT_GATE_PASS immediately opens original new bank for first qualifier, adding Z0 if also qualified alongside Z1_ObjGuard. No retuning. All OOD-58 samples plus five branches x 24 cases x 3 seeds per length (16,64,128,256,512 Ki tokens), clean i=3 first seed uncached at every length.",
        measurement="Shuffle six arms at one uncached stream per seed/split/length. For k=seed index + split index (2..4) + length index, i=4*(k%3)+k%4, balanced conditions. Bytes through retrieval, event parity, NVML 5ms plus endpoints board only. Shortest observed example within failure, arm, seed, split and extraction correctness by BPE then bytes, text, live and index.",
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
