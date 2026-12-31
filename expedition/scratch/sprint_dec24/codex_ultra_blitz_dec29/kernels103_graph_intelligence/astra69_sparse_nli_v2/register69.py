"""Immutable training, test and conditional escalation rules."""
import sys,os,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design69 import *

def sources():
    paths=[ROOT/k for k in ["BRIEF_ASTRA69_KERNELS103_SPARSE_NLI_V2.md",
        "prompts69.py","fresh69.py","design69.py","calibrate69.py","models69.py","evaluate69.py",
        "run69.py","guard69.sh","register69.py"]]
    old=load(PREV/"PREREGISTRATION.json")["hashes"]
    for k,h in old.items():
        f=(PREV/k).resolve()
        need(sha(f)==h,"inherited "+k)
        paths.append(f)
    paths.extend(PREV/f for f in ("PREREGISTRATION.json","LOCK.json","VALIDATION.json","STAGE1_VERDICT.json","SHA256SUMS.txt"))
    return {os.path.relpath(f,ROOT):sha(f) for f in paths}

def plan():
    return dict(hashes=sources(),audit=audit(),seeds=list(SEEDS),lengths=list(LENS),
        classes=list(CLASSES),targets=list(GOLD),actions=list(OPS),arms=list(ARMS),heads=list(MODEL),
        prompts=dict(zip(AXES,PROMPTS,strict=True)),answers=ANSWERS,ids=answer_ids(),bins=list(map(list,BINS)),
        params=list(PARAMETERS),folds=folds(),fold_plan={str(s):fold_plan(s) for s in SEEDS},grid=GRID,
        fixtures="Identical train, validation, T1..3. T4 generator seed +267000. Blind inventory comparison only prior to lock. All test cells have 72x14 probes and 72 empty-state queries at 4/8/16 Ki tokens.",
        inference="Offline tied BF16 Qwen. Valid closed-clause write proposals only. Independent right-padded single-token question rows, FP32 tied projection then FP64 Yes minus No LSE. Sentinel B on no proposal. Share scores across states and candidates.",
        fit="Historical 0a. Fold normalized frames sorted within class, rank mod 4. For each fold fit on the other 42 frames with their own moments. Identical AdamW, seed+6400, randperm seed+760 repeated to 384 batches of 64. Full probe for inference. Training OOF logits for oof only. Hard min/max for zero and linear features, tau 1 smooth gate. CPU FP64 L-BFGS-B from zero on train CE plus L2 squared norm including intercept. Both guards at execution for every candidate. Raw A->R and label accuracy precede guards.",
        calibration="All observed margin boundaries plus zero and nextafter(max), >=. Minimize inherited integer deficit, maximize raw accuracy, min L1, lexicographic. Compare conservative and argmax. Across L2 minimize deficit, maximize labels, maximize L2. Lock all three seeds before opening any test.",
        gates=["G1 exact A >=130/144","G2 false writes <=11/576","G3 actual false deletes <=8/432 and A->R <=7/144","G4 live update and revoke each >=62/72","G5 >0a and >=80% of annotated with hits at 2,3,4","G6 suffix invariance 84x2, aliases on 504 probes and 72 retrieval support sets per cell, 0 original current or reachable targets, sparse calls, reference parity, frozen and constant-abstainer control"],
        precedence=list(ARMS[1:-1]),
        decision="All six gates in 12/12 plus feasible validation in 3/3. Descending retrieval then fewer parameters then precedence. No qualifiers means SHORT_GATE_INFEASIBLE, stop at 16K. Otherwise seal unlock then immediately run only the winner and both controls on OOD-58, 3 states, all five branches 24x3 at 16/64/128/256/512 Ki tokens, uncached clean i=3 seed 24017 winner each length, no retune.",
        measurement="Each short arm timed on one uncached stream per length, seed and battery in randomized order. k=seed index+split index+length index, i=4*(k%3)+k%4. Synchronized through retrieval. NVML board only at 5ms request with endpoints.",
        diagnostics="Per unique proposed probe clause, score q>0 against semantic predicate presence in the intended frame. Include separate exact operands. Annotate embedded positive, revocation and denial content, even when hypothetical or attributed, and explicit uncertainty in ambiguous frames by frame semantics after opening. No diagnostic can feed any model or selection.")
if __name__=="__main__":
    need(not any((ROOT/f).exists() for f in ("PREREGISTRATION.json","LOCK.json","TEST_OPEN.json","WORKER.json")),"prior run")
    pr=plan()
    write("PREREGISTRATION.json",dict(**pr,registered_ns=time.time_ns()),True)
    seal=ROOT/"PREREGISTRATION.sha256"
    seal.write_text(sha(ROOT/"PREREGISTRATION.json")+"  PREREGISTRATION.json\n")
    seal.chmod(0o444)
    print(seal.read_text(),pr["audit"]["overlap"])
