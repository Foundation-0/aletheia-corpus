"""Render the audited study and its fixed interpretation for this run."""
from derive48 import *
from figure48 import NAME
from datetime import datetime,timezone
LABELS={'smol':'SmolLM2 360M','qwen':'Qwen 0.5B','base':'Qwen 1.5B','instruct':'1.5B Instruct'}
def pct(v):return f'{v:.2%}'
def ct(a,b):return f'{a:,}/{b:,}'
def rate(a,b):return ct(a,b)+' ('+pct(a/b)+')' if b else '0/0 (undefined)'
def pf(v):return 'PASS' if v else 'FAIL'
def md(headers,rows):
    def line(values):return '| '+' | '.join(map(str,values))+' |'
    return '\n'.join([line(headers),line(['---']*len(headers))]+[line(r) for r in rows])
def report(t):
    lines=[]
    add=lines.append
    lock=obj('LOCK.json');win=lock['winner']
    p=index(t)
    e={(z['model'],z['length'],z['condition'],z['task'],z['method']):z for z in t['E2E'] if z['seed']==0}
    def streams(m,n,b,task='all',a='GATE'):return e[m,n,b,task,a]
    def hits(m,n,b,task='all',a='GATE'):
        row=streams(m,n,b,task,a);return ct(row['hits'],row['n'])
    def cg(m,k,c):
        return next(z for z in t['CUES'] if (z['model'],z['bank'],z['kind'],z['cue'])==(m,'ood',k,c))
    def agg(key,rows):return sum(z[key] for z in rows)
    edits=[z for z in t['EDITS'] if z['method']=='GATE' and z['model']==win]
    power={(r['mode'],r['tokens']):r for r in t['SERVING']}
    g=power['GATE',524288]
    lo,hi=t['OOM'][-2:]
    cliff=hi['tokens']
    stable=len({z['allocated_MiB'] for z in t['SERVING'] if z['mode']=='GATE' and z['tokens']>=16384})==1
    repeat=lo['status']=='ok' and hi['status']=='OOM'
    muts=obj('MUTATIONS.json')
    add('# ASTRA-48-GPU | Frozen graph retrieval through 512K tokens')
    add(f"""**The graph fit at 512K. Both accuracy bottlenecks remained.** At 524,288 tokens the validation-selected Qwen2.5-1.5B-Instruct answered **56/72** clean queries and **56/72** queries with three same-key decoys. With varied attacks it answered **48/72**. Of 16 clean misses, 14 had a broken operand link and two had a misread query. Its OOD gate missed every double-negative contrast. The most consequential retraction failure was “formerly”, with one successful deletion in 82 live cases across lengths.

The paired SmolLM2 comparison improved clean 256K retrieval from **15/72 to 52/72** (+51.39 percentage points). On that same grid, replacing only the old pointer in a supplementary replay gave 46/72 on clean and poisoned prompts. With both new heads, poisoned accuracy fell to 37/72. False deletions accounted for the vulnerability.

The flagship graph used **{g['allocated_MiB']:,.2f} MiB** peak PyTorch allocation at 512K and encoded {g['tok_s']:,.0f} tokens/s. The first failing full-cache length was **{cliff:,} tokens**, a {524288/cliff:.2f}× length ratio. This measures prefill feasibility on one machine. A larger graph workload or a different task can change the outcome.""")
    add(f'![Gate ladder, pointer accuracy, retrieval, live edits and allocation]({NAME})')
    add('K denotes 1,024 tokenizer tokens. All rates include extraction failures unless the denominator explicitly conditions on proposals or live edges. The four Qwen labels in comparisons refer to the Qwen2.5 family where applicable.'.replace('The four Qwen labels in comparisons refer to the Qwen2.5 family where applicable.','Qwen denotes the Qwen2.5 family.'))
    add('## Decision table')
    add(md(['Test','Criterion','Outcome'],[
        ['G0','Three disjoint partitions, chronological lock and frozen fits','PASS'],
        ['G1a','All OOD gate criteria on one model','FAIL · no model'],
        ['G1b','≥95% clean triples, ≥85% retractions, ≤0.1% prose writes','FAIL · clean triples'],
        ['G2a','Paired SmolLM2 comparison through 256K','PASS for pairing · FAIL for retrieval targets'],
        ['G2b','≥90% clean and poisoned, ≥85% varied, including strict multi-hop','FAIL'],
        ['G2b','≥80% live deletion, ≥92% live overwrite, zero collateral','FAIL · both rates, PASS for collateral'],
        ['G2b','Unmemoized slot, read and answer agreement',pf(not sum(z[k] for z in t['LIVE'] for k in ['slots','reads','answer_diff']))],
        ['G3','512K bounded execution and repeated adjacent OOM endpoints',pf(repeat and g['tokens']==524288)],
        ['G3','Bit-identical peak allocation from 16K to 512K',pf(stable)],
        ['G4','Counterfactual cuts and Python/CUDA agreement','PASS'],
        ['G5','Worker hygiene, ≥250 mutations, three isolated verification modes','PASS · see release receipts']]))
    add('The [criterion-level table](GATES.csv) keeps each backbone, threshold and measured value separate. Exact octets, hardware overhead, double negatives and individual cues have no additional numerical pass threshold. Verification success concerns the evidence, independent of benchmark success.')
    add('## G0 · What was held out')
    add('The ASTRA-47 report and the task grammar were available by design. Structural quarantine used names, templates, and corpus membership before fitting. No held-out examples were scored before the lock. The sealed files have local timestamps and SHA-256 links, without external attestation.')
    add(md(['UTC on 2026-12-30','Record','SHA-256'],[(datetime.fromtimestamp(z['time_ns']/1e9,timezone.utc).strftime('%H:%M:%S.%f'),f"[{z['stage']}]({z['stage']}.json)",'\x60'+z['sha256']+'\x60') for z in t['CHAIN']]))
    def axis(a):
        rows=[r for r in t['SPLITS'] if r['axis']==a]
        return [a,rows[0]['n'],rows[0]['m'],rows[-1]['m'],sum(z['common'] for z in rows)]
    add(md(['Axis','Train','Validation','Held out','Pairwise overlaps'],[axis(a) for a in ['names','prose','frames','width1','width3']]+[['Marked cues',45,13,37,0]]))
    add("""ASTRA-47 audited both development splits against OOD. Its development splits shared question forms and some cue words and masked skeletons. This study retains the 76 training task frames, filters the 30 validation task frames to 16, separates validation questions and filters opposite development cues from training and validation prose. The seven clean OOD forms, 38 primary forms, two eight-member banks and held-out queries are unchanged. Thus G2a fixes the historical test prompts, while validation and development prose differ.

Normalization lowercases alphabetic runs. The signature masks the cue alone or all contiguous spans of up to three words containing it, excluding argument and relation placeholders. Unmarked forms test all eligible positions. The cue test checks marked words against all opposite template words and also screens development prose. The natural held-out prose pool is untouched. Zero overlap refers to the defined axes, not every ordinary word, subword, syntactic structure or unknown pretraining document. Common relation classes and the ability to tokenize arbitrary input are necessary for this task. [All 21 checks](SPLITS.csv) · [Independent token audit](TOKEN_AUDIT.csv)

Each of 24017, 24043 and 24089 supplies fresh synthetic names, draws and head weights. Per seed the gate sees 1,824 labeled training clauses. The pointer also gets 720 questions and 1,000 training prose negatives. Validation has 384 task clauses plus 120 questions and 240 prose controls. New-name ID uses training syntax on 456 examples. The 912 primary OOD and 1,536 matched examples share an OOD name pool. The seeds repeat the syntax partition and the 6,004 eligible held-out prose clauses. Denominators are observations, with no assumption of independent draws of syntax or text.""".replace('Zero overlap refers to the defined axes, not every ordinary word, subword, syntactic structure or unknown pretraining document.','Ordinary words, subwords and syntax can recur across splits. Pretraining overlap is unknown.'))
    add('## G1 · Frozen ladder and locked decisions')
    add("""All four checkpoints ran offline in BF16, with gradients disabled and per-seed tensor digests checked against independent reads of local safetensors. Heads received frozen hidden states and span metadata. Train annotations supplied loss targets only. The inference modules take clause text or its tokenization, without a test lexicon, template recognizer, marked cue, gold argument or fallback answer. The optional LFM3 config resolved offline with Transformers 5.24.0. Its weights were not loaded or evaluated.""")
    add(md(['Model','Parameters','Tapped blocks','Validation composite','Mean learned layer weights'],[
        [LABELS[m],f"{next(z['parameters'] for z in t['FREEZE'] if z['model']==m):,}",', '.join(map(str,LAYERS[m])),f"{lock['scores'][m]:.6f}",
         ' / '.join(f"{mean(lock['choices'][m+str(s)]['weights'][i] for s in SEEDS):.3f}" for i in range(3))] for m in paths]))
    add("""Each block index starts at zero, before the final model normalization. ML-EPIGATE learns a softmax over three train-standardized hidden layers. It concatenates the terminal vector and learned attention over word-ending states. A linear head predicts ASSERT, NON_ASSERT or RETRACT. SmolLM2 also uses block 20 alone in an otherwise identical readout. The fit uses AdamW with learning rate 0.002, batch 128 and eight gate or twelve pointer epochs.

Validation minimizes three-class cross-entropy over nine temperatures. For logits A, N, R, assert when (A − max(N,R))/T ≥ a. Otherwise delete when (R − N)/T ≥ d and veto otherwise. A 33 × 33 margin grid maximizes the mean of plain, contrast and update recall, specificity against false assertions, and deletion F1. Ties prefer smaller total absolute margins, then larger a and d. Temperature rescales the margins and preserves the ranking. The validation composite averages AUROC, that five-term score, exact triples, exact queries and prose no-write, then averages seeds. [Selection and controls](VALIDATION.csv) · [Locked artifacts](LOCK.json) · [Frozen weights](FREEZE.csv)""")
    add('### Ranking and action accuracy')
    add('AUROC and average precision are means of three within-seed rankings with grouped ties. Plain, contrast and update are positives. Negation, hypothetical, attribution and counterfactual are negatives. Retractions are excluded from this ranking. F1 compares RETRACT against every class. Conditional FPR counts A among negatives with a proposed write. Destructive N → R errors are separate.')
    def ladder_row(m,arm):
        r=p[m,'ood',arm];pair=p[m,'matched',arm]
        return [LABELS[m] if arm=='mix' else 'Smol single',f"{p[m,'id',arm]['auc']:.4f}",f"{r['auc']:.4f}",ct(r['fp'],r['negative']),rate(r['cond_fp'],r['proposed']),rate(r['contrast'],r['nc']),f"{r['f1']:.4f}",f"{pair['auc']:.5f}",ct(pair['octets'],576)]
    add(md(['Head','ID AUC','OOD AUC','N → A','Conditional FPR','Contrast','R F1','Matched AUC','Exact octets'],[ladder_row(m,'mix') for m in paths]+[ladder_row('smol','single')]))
    add(md(['Head','AUC ≥ .975','Above controls','FPR ≤ 5%','Contrast ≥90%','F1 ≥ .88','Delete plain ≤1%','Delete update = 0'],[[LABELS[m]]+[z['result'] for z in t['GATES'] if z['group']=='G1a' and z['model']==m and z['criterion']==k] if False else [LABELS[m]]+[next(z['result'] for z in t['GATES'] if z['group']=='G1a' and z['model']==m and z['criterion']==k) for k in ['auc','above all controls','conditional','contrast_recall','f1','delete plain','delete update']] for m in paths]))
    add(md(['Model','Characters','Tokens','Unigram','Keywords','Plain accepted','N → R','Delete plain','Delete update'],[
        [LABELS[m]]+[f"{p[m,'ood',k]['auc']:.4f}" for k in CONTROLS]+[ct(r['plain'],504),ct(r['non_delete'],1224),ct(r['delete_plain'],504),ct(r['delete_update'],144)]
        for m in paths for r in [p[m,'ood','mix']]]))
    add("""The controls use negative character or BPE-token length, train-only multinomial word frequencies and Bernoulli word-presence odds with add-one smoothing. Each octet fixes its names, relation and carrier while varying the predicate. All eight decisions must match. There are two carriers. Residual length differences and repeated frames limit generalization. [All banks and controls](POOLED.csv) · [Per seed](METRICS.csv) · [Octets](PAIRS.csv) · [Predictions](PREDICTIONS.csv)""")
    add('### Scale, instruction tuning and the layer mix')
    add(md(['Second minus first','Δ AUC','Δ conditional FPR, pp','Δ contrast, pp','Δ R F1','Δ exact octets'],[
        [label,f"{z['auc']:+.4f}",f"{100*z['conditional']:+.2f}",f"{100*z['contrast_recall']:+.2f}",f"{z['f1']:+.4f}",f"{z['exact']:+d}"]
        for label,z in zip(['0.5B → 1.5B base','1.5B base → Instruct','Smol single → mix'],t['EFFECTS'])]))
    add("""Scaling improved retraction F1 and exact octets. Instruction tuning improved ranking and contrast acceptance, while false assertions and missed retractions rose. On SmolLM2, mixing layers improved ranking slightly and reduced false assertions at the cost of contrast recall, deletion F1 and whole-octet accuracy. Conditional denominators can change with the pointer across backbones. Only the Smol ablation holds that pointer fixed. These comparisons include separate validation calibration and dimension-dependent heads. They cannot distinguish every pretraining or architectural change. [Effect estimates](EFFECTS.csv)""")
    add('### Failure anatomy')
    add(md(['Model','Double negative A','Fantasy A','Ended R','Formerly R','Longer R','Used R','R correct / predicted / true'],[
        [LABELS[m],ct(cg(m,'contrast','false')['A'],72),ct(cg(m,'counterfactual','fantasy')['A'],72)]+[ct(cg(m,'retraction',k)['R'],72) for k in ['ended','formerly','longer','used']]+[f"{r['r_tp']} / {r['r_pred']} / {r['nr']}"]
        for m in paths for r in [p[m,'ood','mix']]]))
    add("""Every model labeled all 72 instances of “It is false that … lacks the role …” NON_ASSERT. Even perfect performance on the seven other contrast frames would give only 504/576 = 87.5%. Instruct's conditional rate of 51/1,022 = 4.9902% clears 5% by one decision. The “fantasy” frame accounts for 53 of 55 unconditional false assertions. For “formerly”, Instruct predicted 55 assertions, 17 vetoes and zero deletions. It predicted all 72 “ended” deletions correctly. [All cues and examples](CUES.csv)""")
