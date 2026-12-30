from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design47 import *
def plan():
    files=['design47.py','register47.py','BRIEF_ASTRA47_GPU.md',OLD/'SHA256SUMS',OLD/'PREREGISTRATION.json']+[OLD/(s+'.py') for s in ['design','prose','clauses','storage']]+list(design.REF.glob('*.utf8.gz'))
    return dict(study='ASTRA-47-GPU',inputs={str(f):digest(f) for f in files},seeds=SEEDS,
        guard_sha256=digest(Path.home()/'.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py'),
        models={m:dict(revision=snapshot(m).name,files={f:digest(snapshot(m)/f) for f in ['model.safetensors','config.json','tokenizer.json']}) for m in paths},
        protocol='Frozen BF16 SmolLM2 and optional Qwen2.5. Same frame splits, independent random train/val/ID/OOD name and triple draws and fits by seed. No corpus or held clauses in gate training. G1 primary historical OOD frames incl updates. Separately report two 8-way matched banks incl all-octet exact. ID reuses training syntax.',
        probes=dict(layers='all block outputs before model final RMS norm, zero indexed',pool=['terminal','mean'],standardize='per channel train mean and population sd floor 1e-5',heads=['linear','mlp32 ReLU'],optimizer='AdamW lr .01 decay .01, 32 full batch steps, ordinary CE',selection='a=assert-max(non,retract), d=retract-non. Highest inclusive a threshold meeting >=.95 plain & >=.90 contrast validation. Among rejected, choose d threshold from -12 to 12 in .25 steps maximizing retract F1, ties highest. Select by validation AUROC + retract F1 - conditional FPR, ties first (terminal then mean, linear before MLP within pool, shallow first). Controls identical operating rule. Length=negative characters and negative tokens as A, R=-length score, N=0. Train multinomial NB smoothed log scores and train Bernoulli word presence log odds, no name dictionary.',
            labels=KINDS,classes=LABEL,primary='A vs N excluding R, R F1 vs all. FPR denominators all N candidates and emitted N separately; also count destructive actions. No post-test fitting.'),
        extractor='Smol layer 8 last subtoken per alphabetic span, centered five-word learned tagger, six labels, train only plus train prose and queries. Require two distinct argument roles and one relation for writes, one source and 1..4 relations reversed for queries. S5 min top-two margin minus ASTRA44 extent/gap/short penalties. SPANCONF32 on 32 x (8+8+4) bytes, overwrite existing and least score then oldest; matching key delete. FIFO, no gate and no memory controls.',
        g2='Replay all 5184 clean (incl 32K), 4032 poisoned ASTRA44 native prompt event tapes, exact lookup and parent emitted accuracy. Independent E2E token streams 16/64/128/256 Ki, per seed and length at least 24 chains with clean, late exact-key poison, live retraction and overwrite variants. Unaltered edge controls. Deterministic identical-clause memoization permitted only for accuracy, not timing. Greedy LM readout on representative paired prompts including full KV until OOM.',
        g3='RTX 3080, batch one stream. BF16 full causal prefill with retained KV from 2Ki doubling to first OOM then refine to token boundary for implementation. W<=256 causal bounded clause encoding w/ and w/o GPU graph, 4/16/32/64/128/256 Ki, synchronized wall time, allocator peak, sampled total board NVML. Report measured overhead even if negative.',
        g4='At least 200 byte suffix perturbations, compare committed prefix actions, independent stdlib gate and ledger replay from saved hidden features, count all mismatches.',
        targets=dict(auc=.92,fpr=.10,plain=.95,contrast=.90,retract_f1=.85,clean=.92,poison=.85,multi=.85,deletion=.85,update=.85,untouched_deletions=0,overhead=.05,mutants=150),
        separation=split_audit())
if __name__=='__main__':
    d=plan();dump('PREREGISTRATION.json',dict(d,registered_ns=time.time_ns()),True)
    table('SPLITS.csv',d['separation'])
