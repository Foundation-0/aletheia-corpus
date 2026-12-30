"""Check only structural split metadata before the opening. No held examples scored here."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design48 import *
from prompt52 import *
PREV=Path('../astra48_gpu_biaffine_multilayer_epigate_512k')
MODELS=['instruct','base']
def prompt_audit():
    held=forms('ood')+[('query','-',q) for q in QTEST]
    sig=signatures(held)
    check(len(sig['cues'])==37,'cue count')
    rows=[]
    for j,s in enumerate(OPTIONS+[DIRECTION]):
        template=wrap(s)
        vocab=set(words(template))
        extra=set('formerly fantasy lacks false double ended no longer used to'.split())
        # Include placeholders and delimiters. Check normalized templates and variable slots as wildcards.
        normalized=' '+norm(template)+' '
        matches=[f for f in sig['frames'] if re.search(' '+ ' '.join('[a-z]+' if w in 'xyr' and len(w)==1 else w for w in f.split())+' ',normalized)]
        item=dict(template=f'P{j+1}' if j<3 else 'DIR',sha256=sha(template.encode()),vocabulary=' '.join(sorted(vocab)),n_cues=len(sig['cues']),
            common=len(sig['cues']&vocab),extra_hits=len(extra&vocab),frames=len(held),frame_hits=len(matches),cue_set_sha256=sha(' '.join(sorted(sig['cues'])).encode()))
        check(not (item['common'] or item['frame_hits'] or item['extra_hits']),'prompt leakage')
        rows.append(item)
    return rows
def plan():
    prev=obj(PREV/'PREREGISTRATION.json')
    check(digest(PREV/'PREREGISTRATION.json')==(PREV/'PREREGISTRATION.sha256').read_text().split()[0],'archive seal')
    files={f:h for f,h in prev['inputs'].items() if 'astra47_' not in f and 'BRIEF_' not in f and 'register48' not in f}
    for f,h in files.items():check(digest(f)==h,'generator '+f)
    for f in ['BRIEF_ASTRA52_GPU.md','register52.py','prompt52.py','engine52.py','fit52.py','worker52.py','guard.sh','compile.sh','metrics48.py','causes48.py','pressure48.py','fixtures48.py',PREV/'PREREGISTRATION.json',PREV/'OOM.csv']:
        files[str(f)]=digest(f)
    separation=split_audit()
    check(separation==prev['separation'],'split equality')
    models={m:prev['models'][m] for m in MODELS}
    for m,info in models.items():
        check(snapshot(m).name==info['revision'] and obj(snapshot(m)/'config.json')['tie_word_embeddings'],'lm_head')
        for f,h in info['files'].items():check(digest(snapshot(m)/f)==h,'model identity')
    return dict(study='ASTRA-52-GPU',inputs=files,models=models,guard_sha256=prev['guard_sha256'],seeds=SEEDS,lengths=LENGTHS,
        separation=separation,prompt_audit=prompt_audit(),prompts=[wrap(s) for s in OPTIONS],direction=wrap(DIRECTION),
        quarantine='Inherited structural split and automated cue and frame exclusion only. Sealed generator, no held draws before opening. Strictly one locked test protocol.',
        training='Train only. ASTRA48 ML estimator plus GELU MLP, same features. First/mean/last upper taps, relation attention, joint biaffine, source/destination auxiliary. Exact code pinned. Tied unmodified BF16 lm_head projected on letters. A,N,R order.',
        calibration=prev['heads']['calibration'],
        choice='One shared prompt maximizing Instruct mean over seeds of (balanced + AUC)/2 with ties earliest. Same prompt on base, independent validation calibrations. Hybrid uses raw prompt logits plus w*linear logits, w in [0,.125,.25,.5,1,2,4], same calibration. Highest mean (balanced+AUC)/2 by model, ties smallest w. w=0 is prompt fallback. Instruct cascade deployed even if an auxiliary arm is better. Direction use B-A > threshold for swap; maximize Instruct validation exact triples among off,0,1,2,4,6,8 with ties off then largest threshold. Report unconditional check at 0 too. Every gate on identical isolated task banks for scientific diagnosis. In streams only proposed edges invoke prompt.',
        grid='Exact ASTRA48 three seeds, 24 cases/length/seed, five tails. Factor identical closed clauses for exhaustive reference grid with every ledger action replayed. Independently raw-byte unmemoized forward all occurrences, common-prefix fork and all tails on seed 24017 trial 3 all lengths plus seed 24043 trial 1 and 24089 trial 2 at 512K (all earlier direct cases). Compare exact slots, reads and answers, report tables. 240 cut pairs and 49152 pressure steps. Historical clean operand denominator uses lengths through 256K. Also report 512K.',
        measurement='Paired LOCAL/CASCADE-512K using actual clean seed 24017 trial 3 streams. No memoization, same pretokenized clause batches, full 28 layers, transfer and downstream work timed, all sparse prompts including tokenization. One warmed synchronized pass per cell, alternate order, NVML trapezoid. Prior OOM archived. Report sparse load, paired time/energy overhead. Bounds on allocated PyTorch bytes only.',
        targets=dict(auc=.985,above_controls=True,conditional=.03,contrast=.92,r_f1=.90,delete_plain=.01,delete_update=0,n_to_r=.01,
            clean_grid=.95,plain=.95,retraction=.92,prose=0,clean512=.90,poison512=.90,varied512=.85,live_delete_min=.85,live_update_min=.92,collateral=0,
            direct=0,flat_peak_MiB=3550,time_and_energy_overhead_strict=.05,cut_and_ledger_diffs=0,mutations=250,R4=3,idle_MiB=5))
if __name__=='__main__':
    p=plan()
    table('SPLITS.csv',p['separation']);table('PROMPT_AUDIT.csv',p['prompt_audit'])
    dump('PREREGISTRATION.json',dict(p,registered_ns=time.time_ns()),True)
    print(digest('PREREGISTRATION.json'))
