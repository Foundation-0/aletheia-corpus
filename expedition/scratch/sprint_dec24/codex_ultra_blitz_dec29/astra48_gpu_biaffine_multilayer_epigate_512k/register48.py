from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design48 import *
PREV=Path('../astra47_gpu_pretrained_graph_epigate_256k')
LAYERS={'smol':[12,20,25],'qwen':[9,15,19],'base':[10,17,22],'instruct':[10,17,22]}
def plan():
    files=['design48.py','register48.py','streams48.py','workload48.py','ledger48.py','ledger48.cu','BRIEF_ASTRA48_GPU.md',
           PREV/'ASTRA47_GPU_REPORT.md',PREV/'SHA256SUMS',OLD/'PREREGISTRATION.json']+[OLD/(s+'.py') for s in ['design','prose','clauses','storage']]+sorted(design.REF.glob('*.utf8.gz'))
    return dict(study='ASTRA-48-GPU',inputs={str(f):digest(f) for f in files},seeds=list(SEEDS),
        implementation={f:digest(f) for f in ['guard.sh','worker48.py','engine48.py','fit48.py']},
        guard_sha256=digest(Path.home()/'Projects/expedition/scripts/host_resource_guard.py'),
        models={m:dict(repository=paths[m],layers=LAYERS[m],revision=snapshot(m).name,files={f:digest(snapshot(m)/f) for f in ['model.safetensors','config.json','tokenizer.json']}) for m in paths},
        data='47 generator, retain train and OOD tasks. Validation frames further filtered vs train, distinct validation questions. Exclude opposite dev cues from development prose. Train-only label supervision, raw text at inference. ID shares train syntax with fresh names. Structural checks before fitting, no held scoring before opening.',
        heads=dict(frozen='BF16, zero-based pre-final-norm block outputs. Last subtoken per alphabetic word and clause terminal. All pairs, no lexical decoding rules. Up to 48 spans, 256 tokens, names up to 7 ASCII bytes.',
            optimizer='AdamW lr .002 decay .01 clip 1 batch 128. Gate 8 epochs, pointer 12. Exact dimensions and losses as in engine48 & fit48.',
            gate='learned 3-layer softmax mix on train-standardized states, terminal + learned attention on words, dropout .35, 3-class linear CE. Smol middle tapped layer alone with same readout as ablation.',
            pointer='average upper two taps, 96 channels + case, contextual roles, 3 x 25 x 25 biaffine with affine tags and intent, joint CE incl NULL plus 2x auxiliary tag CE and intent CE. 720 query / 1000 prose extra. Query chain in reverse textual order. SPANCONF32 based on winning joint margin less extent/gap/short penalties.',
            calibration='Temperature min validation CE from [.5,.75,1,1.5,2,3,4,6,8]. A if (A-max(N,R))/T >= a else R if (R-N)/T >= d else N. a,d each -4..4 step .25 incl endpoints. Maximize mean of plain,contrast,update recalls,1-FPR,R F1 then minimize sum absolute margins then larger a and d. Controls same rule.',
            selection='winner highest mean over seeds of (validation AUC + 5-term calibration mean + exact triples over all task clauses + query exact + prose no-write)/5. Ties smol,qwen,base,instruct. Controls chars/tokens and train multinomial unigram and Bernoulli keyword. AUROC seed means, rates pool counts. FPR conditional on proposals. Retraction F1 vs all.'),
        streams='ASTRA47 tasks, seeds x 24 trials x lengths, 16 facts, 1..4 hops. Smol through 256 Ki and winner through 512 Ki. Learned 5 tails, no-gate SPANCONF32 control. Memoize identical closed clauses only for grid. Direct byte trigger replay winner seed 24017 trial 3 common prefix and all tails at 256 and 512 Ki, no memoization. Live edit requires exact prior value. Count other correct live edges lost.',
        hardware='Winner seed 24017. Flash SDPA batch-one retained KV doubling through first OOM then bisect, repeat adjacent boundary. Synchronized same-workload LOCAL/GATE and FULL prefill, pretokenized transfers and all blocks, board NVML trapezoid. Ki lengths 4 16 32 64 128 256 512 where feasible. Compare archived Smol cliff.',
        verification='At least 240 cuts inside unfinished clauses with changed continuations, compare prefix bits, CUDA vs Python ledger plus capacity stress. >=250 mutation kills. R4 isolated optimized warning-error and hidden CUDA.',
        targets=dict(auc=.975,conditional=.05,contrast=.9,f1=.88,delete_plain=.01,delete_update=0,clean_operands=.95,retract_operands=.85,false_prose=.001,
                     clean=.9,poison=.9,diverse=.85,live_delete=.8,live_update=.92,collateral=0,discrepancies=0),
        separation=split_audit())
if __name__=='__main__':
    d=plan()
    dump('PREREGISTRATION.json',dict(d,registered_ns=time.time_ns()),True)
    table('SPLITS.csv',d['separation'])
    print(digest('PREREGISTRATION.json'))
