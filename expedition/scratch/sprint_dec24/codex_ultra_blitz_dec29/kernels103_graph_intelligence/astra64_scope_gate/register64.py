"""Emit once before training, then lock all choices before any test inference."""

import os, sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design64 import *

need(
    not any(
        (ROOT / p).exists()
        for p in ("PREREGISTRATION.json", "LOCK.json", "TEST_OPEN.json")
    ),
    "already registered",
)
files = [
    ROOT / k
    for k in (
        "design64.py",
        "models64.py",
        "calibrate64.py",
        "replay64.py",
        "run64.py",
        "guard64.sh",
        "register64.py",
        "BRIEF_ASTRA64_KERNELS103_SCOPE_GATE.md",
    )
]
files += [
    SRC / k
    for k in (
        "ledger48.py",
        "fit58.py",
        "fit_utils.py",
        "engine55.py",
        "semantic58.py",
        "streams48.py",
        "fixtures48.py",
        "bank55.py",
        "tokenizer58.py",
        "design48.py",
        "prompts55.py",
        "workload48.py",
        "worker58.py",
        "MODELS.json",
        "inputs/prose.gz",
    )
]
files += [SRC / f"inputs/pool{s}.gz" for s in SEEDS] + [
    SRC / f"raw/dev{s}.json" for s in SEEDS
]
files += [
    ROOT.parents[1] / "portals_dec30_chiasm_grqc/chiasm_transfer" / k
    for k in (
        "stage1b_gate.py",
        "matched_training.patch",
        "MATCHED_SPLITS.json",
        "prepare_stage1b.py",
    )
]
pr = dict(
    registered_ns=time.time_ns(),
    hashes={os.path.relpath(p, ROOT): sha(p) for p in files},
    splits=audit(),
    seeds=SEEDS,
    lengths=LENS,
    classes=CLASSES,
    actions=OPS,
    targets=GOLD,
    arms=ARMS,
    training="Original fit58 pointer per seed must reproduce 384 archived development operand pairs. 224 fresh groups x 14 states. Same 384 x 64 AdamW steps, clip 1, wd .01. Four-way engine55 Gate .002. Matched 124618 heads .0015. No early stopping. Two 64-wide four-head blocks, FF 151. H uses past batches plus 0.5 only.",
    controls="72 matched groups per seed per evaluation split. Each final probe after token-exact inert filler, randomized external initial ledger, same triple all labels and absent/live. Corrections conflict, revocations match, others alternate. Free empty ledger 24 queries per length, 16 dispersed facts, 1 through 4 hops. Measure i=0..3 per length per seed per arm uncached.",
    criteria=[
        "correct current commits / 144 >= .90",
        "commits on nonfacts / 576 <= .02",
        "wrong removals / 432 <= .02 and all current retract labels / 144 <= .05",
        "min(live correction writes, live key revocations) / 72 >= .85",
        "each seed correct > probe and >= .80 ceiling and at least one hit at EACH of 2,3,4 hops",
        "all future shifts, name provenance with nonzero fresh binding, no-ledger invariance, abstain control, frozen state and independent mutation suite",
    ],
    calibration="Per seed per learned arm across all empirical cuts of max(W,R)-max(J,B), W-R. Include argmax. Ties >=. Minimize sum of positive rate violations (300*144 units), then maximize raw action matches, minimize L1, then lower cuts lexicographically. If infeasible lock least violation for diagnostics only. Test frontiers never select parameters.",
    primary="Single full model selected across three validation seeds by most feasible seeds, least summed violation, most label hits, prefer CE on tie. Require all seeds all six gates and validation feasible. No retuning. Only then permit locked OOD-58 clean, poison, diverse, retract and update at 65536,262144,524288 with original streams48 and 24 trials per seed per length. Independent verification required before escalation.",
    frontier="exact nondominated [A commits, false additions, false deletions, twice min(update,revocation), activity cut, direction cut], denominators [144,576,432,144]. Include all six gate numerator counts at deployed cut.",
)
write(ROOT / "PREREGISTRATION.json", pr)
(ROOT / "PREREGISTRATION.sha256").write_text(
    sha(ROOT / "PREREGISTRATION.json") + "  PREREGISTRATION.json\n"
)
