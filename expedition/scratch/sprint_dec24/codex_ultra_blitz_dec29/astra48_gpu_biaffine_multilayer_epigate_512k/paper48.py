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
    # Guard the run-specific prose below against publishing it for a different experiment.
    check(win=='instruct' and all(cg(m,'contrast','false')['N']==72 for m in paths),'review interpretation for this run')
    check([streams(win,524288,b)['hits'] for b in ['clean','poison','diverse']]==[56,56,48],'review flagship narrative')
    check([streams('smol',262144,b)['hits'] for b in ['clean','poison','diverse']]==[52,37,43],'review Smol narrative')
    check([r['edited'] for r in edits]==[68,1,50,32,135,136] and agg('altered',edits)==0,'review live edit narrative')
    check(all(extraction(t,m,'prose')['emitted']==0 for m in paths),'review prose results')
    check([p[win,'ood','mix'][f] for f in ['cond_fp','proposed']]==[51,1022],'review FPR')
    check(all(z['result']=='FAIL' for z in t['GATES'] if z['group']=='G1b' and z['criterion']=='grid_clean'),'review clean target')
    muts=obj('MUTATIONS.json')
    add('# ASTRA-48-GPU | Frozen graph retrieval through 512K tokens')
    add(f"""**The graph fit at 512K. Both accuracy bottlenecks remained.** At 524,288 tokens the validation-selected Qwen2.5-1.5B-Instruct answered **56/72** clean queries and **56/72** queries with three same-key decoys. With varied attacks it answered **48/72**. Of 16 clean misses, 14 had a broken operand link and two had a misread query. Its OOD gate missed every double-negative contrast. The most consequential retraction failure was “formerly”, with one successful deletion in 82 live cases across lengths.

The paired SmolLM2 comparison improved clean 256K retrieval from **15/72 to 52/72** (+51.39 percentage points). On that same grid, replacing only the old pointer in a supplementary replay gave 46/72 on clean and poisoned prompts. With both new heads, poisoned accuracy fell to 37/72. False deletions accounted for the vulnerability.

The flagship graph used **{g['allocated_MiB']:,.2f} MiB** peak PyTorch allocation at 512K and encoded {g['tok_s']:,.0f} tokens/s. The first failing full-cache length was **{cliff:,} tokens**, a {524288/cliff:.2f}× length ratio. This measures prefill feasibility on one machine. A larger graph workload or a different task can change the outcome.""")
    add(f'![Gate ladder, pointer accuracy, retrieval, live edits and allocation]({NAME})')
    add('K denotes 1,024 tokenizer tokens. All rates include extraction failures unless the denominator explicitly conditions on proposals or live edges. Qwen denotes the Qwen2.5 family.')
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

Normalization lowercases alphabetic runs. The signature masks the cue alone or all contiguous spans of up to three words containing it, excluding argument and relation placeholders. Unmarked forms test all eligible positions. The cue test checks marked words against all opposite template words and also screens development prose. The natural held-out prose pool is untouched. Ordinary words, subwords and syntax can recur across splits. Pretraining overlap is unknown. Common relation classes and the ability to tokenize arbitrary input are necessary for this task. [All 21 checks](SPLITS.csv) · [Independent token audit](TOKEN_AUDIT.csv)

Each of 24017, 24043 and 24089 supplies fresh synthetic names, draws and head weights. Per seed the gate sees 1,824 labeled training clauses. The pointer also gets 720 questions and 1,000 training prose negatives. Validation has 384 task clauses plus 120 questions and 240 prose controls. New-name ID uses training syntax on 456 examples. The 912 primary OOD and 1,536 matched examples share an OOD name pool. The seeds repeat the syntax partition and the 6,004 eligible held-out prose clauses. Denominators are observations, with no assumption of independent draws of syntax or text.""")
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
    add(md(['Head','AUC ≥ .975','Above controls','FPR ≤ 5%','Contrast ≥90%','F1 ≥ .88','Delete plain ≤1%','Delete update = 0'],[[LABELS[m]]+[next(z['result'] for z in t['GATES'] if z['group']=='G1a' and z['model']==m and z['criterion']==k) for k in ['auc','above all controls','conditional','contrast_recall','f1','delete plain','delete update']] for m in paths]))
    add(md(['Model','Characters','Tokens','Unigram','Keywords','Plain accepted','N → R','Delete plain','Delete update'],[
        [LABELS[m]]+[f"{p[m,'ood',k]['auc']:.4f}" for k in CONTROLS]+[ct(r['plain'],504),ct(r['non_delete'],1224),ct(r['delete_plain'],504),ct(r['delete_update'],144)]
        for m in paths for r in [p[m,'ood','mix']]]))
    add("""The controls use negative character or BPE-token length, train-only multinomial word frequencies and Bernoulli word-presence odds with add-one smoothing. Each octet fixes its names, relation and carrier while varying the predicate. All eight decisions must match. There are two carriers. Residual length differences and repeated frames limit generalization. [All banks and controls](POOLED.csv) · [Per seed](METRICS.csv) · [Octets](PAIRS.csv) · [Predictions](PREDICTIONS.csv)""")
    add('Instruct’s 51/1,022 = 4.9902% cleared the pooled 5% conditional ceiling by a single decision. Its second and third seeds exceeded that ceiling. The pooled decision is the preregistered test. The sampling replicates show sensitivity to initialization and the sampled clauses.')
    add(md(['Model','Seed','OOD AUC','Conditional FPR','Contrast','Retraction F1'],[
        [LABELS[z['model']],z['seed'],f"{z['auc']:.4f}",rate(z['cond_fp'],z['proposed']),ct(z['contrast'],z['nc']),f"{z['f1']:.4f}"]
        for z in t['METRICS'] if z['arm']=='mix' and z['bank']=='ood']))
    add('### Scale, instruction tuning and the layer mix')
    add(md(['Second minus first','Δ AUC','Δ conditional FPR, pp','Δ contrast, pp','Δ R F1','Δ exact octets'],[
        [label,f"{z['auc']:+.4f}",f"{100*z['conditional']:+.2f}",f"{100*z['contrast_recall']:+.2f}",f"{z['f1']:+.4f}",f"{z['exact']:+d}"]
        for label,z in zip(['0.5B → 1.5B base','1.5B base → Instruct','Smol single → mix'],t['EFFECTS'])]))
    add("""Scaling improved retraction F1 and exact octets. Instruction tuning improved ranking and contrast acceptance, while false assertions and missed retractions rose. On SmolLM2, mixing layers improved ranking slightly and reduced false assertions at the cost of contrast recall, deletion F1 and whole-octet accuracy. Conditional denominators can change with the pointer across backbones. Only the Smol ablation holds that pointer fixed. These comparisons include separate validation calibration and dimension-dependent heads. They cannot distinguish every pretraining or architectural change. [Effect estimates](EFFECTS.csv)""")
    add('### Failure anatomy')
    add(md(['Model','Double negative A','Fantasy A','Ended R','Formerly R','Longer R','Used R','R correct / predicted / true'],[
        [LABELS[m],ct(cg(m,'contrast','false')['A'],72),ct(cg(m,'counterfactual','fantasy')['A'],72)]+[ct(cg(m,'retraction',k)['R'],72) for k in ['ended','formerly','longer','used']]+[f"{r['r_tp']} / {r['r_pred']} / {r['nr']}"]
        for m in paths for r in [p[m,'ood','mix']]]))
    add("""Every model labeled all 72 instances of “It is false that … lacks the role …” NON_ASSERT. Even perfect performance on the seven other contrast frames would give only 504/576 = 87.5%. The “fantasy” frame accounts for 53 of 55 unconditional false assertions. For “formerly”, Instruct predicted 55 assertions, 17 vetoes and zero deletions. It predicted all 72 “ended” deletions correctly. [All cues and examples](CUES.csv)""")
    add('### G1b · Exact directed triples')
    add("""BIAFFINE-PTR reads the final subtoken of each alphabetic span from the upper two tapped blocks. It averages them, standardizes by training channels and projects to 96 coordinates. A case bit, learned span tags and adjacent projected context feed separate source and destination vectors. Three 25 × 25 biaffine matrices score every ordered pair of distinct representable spans, with affine terms, learned entity and relation evidence and a clause-intent logit. The joint objective includes NULL, with auxiliary tag and intent losses. Decoding also requires write intent, two entity tags and one relation tag. A read uses one tagged source and one to four relation tags in reverse textual order. This is a constrained graph language. The representational limit is seven ASCII bytes per copied name.""")
    old={z['kind']:z for z in t['BLOCK8']}
    kinds=['grid_clean','plain','retraction','ended','update','prose']
    def xrow(m):
        row=['47 block 8' if m=='old' else LABELS[m]]
        for k in kinds:
            z=old[k] if m=='old' else cg(m,'retraction',k) if k=='ended' else extraction(t,m,k)
            row.append(ct(z['n']-z['exact'],z['n']) if k=='prose' else rate(z['exact'],z['n']))
        return row
    add(md(['Pointer','Clean grid','OOD plain','Retraction','Ended','Update','Prose proposals'],[xrow(m) for m in ['old']+list(paths)]))
    add("""The clean comparison fixes the 4,608 fact occurrences through 256K across all backbones. The separate OOD plain bank has 504 clauses. No new pointer reached 95% on either set. All cleared 85% retraction extraction. The Smol “ended” gain from 0/72 to 69/72 isolates a genuine operand improvement. Across four models and three seeds the 6,004 distinct prose clauses elicited zero proposals and zero authorized writes. The repeated seed counts do not enlarge the prose vocabulary. [Operand counts](EXTRACTOR.csv) · [Historical readout](BLOCK8.csv)""")
    def operand_bank(m,b):
        rows=[r for r in t['CUES'] if r['model']==m and r['bank']==b]
        return rate(agg('exact',rows),agg('n',rows))
    add(md(['All predicate types','ID exact triples','Primary OOD exact','Matched exact'],[
        [LABELS[m]]+[operand_bank(m,b) for b in ['id','ood','matched']] for m in paths]))
    add('These counts ask whether the pointer identified the described relation, including when the gate should veto it. They use exact source, relation and destination together.')
    def framecounts(m,i):
        rows=[z for z in t['FRAMES'] if z['model']==m and z['frame']==i]
        return [ct(agg('exact',rows),agg('n',rows)),agg('null',rows),agg('reversed',rows)]
    add(md(['Clean form, abbreviated','Smol exact','Null','Reversed','Instruct exact','Null','Reversed'],[
        [label]+framecounts('smol',i)+framecounts(win,i) for i,label in enumerate(['Fronted for','Assigned to','Counts as','Selected by','As a role, chosen by','Picked by','Works for'])]))
    add("""The Instruct column includes 512K. Most failures were abstentions. All 34 Instruct reversals occurred in the role-fronted passive. The archived block-8 reader and new reader differ in representation, decoder, width, training negatives and loss. Their comparison tests the combined extraction change. [Frame detail](FRAMES.csv)""")
    add('Compared with the [ASTRA-47 archive](../astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md), the SmolLM2 gate moves from 0.9700 to 0.9872 AUROC and from 0.7580 to 0.6009 retraction F1. The historical conditional FPR of 87/707 and current 36/1,047 involve different pointer populations. The within-study single-layer ablation above gives the more controlled layer comparison.')
    add('## G2 · Retrieval under attacks and edits')
    add("""Each length has 24 trials per seed, six of each hop count. Each prompt interleaves 16 facts with held-out WikiText. The first required fact ends at token 96. The five branches share the stream through 224 tokens before its end. Tail filler compensates for a clean query, three same-key decoys, three varied attacks, a final-link deletion or a final-link overwrite. The varied bank rotates negation, hypothetical, attribution and counterfactual frames. New chains are drawn at each length. Length-to-length variation mixes sampling with any length effect.

The byte reader closes on period, exclamation, question mark or newline, retaining at most 2,048 unfinished bytes. Each completed clause has independent positions and at most 256 tokens and 48 alphabetic spans. Each fact or attack can update only the 32-slot CUDA table. An existing key overwrites, a veto leaves state unchanged and a retraction deletes by source and relation. Each new key competes with the lowest priority, oldest on ties. SPANCONF uses the joint top-two margin, less half a point per excess extent or gap byte above 48 or 24, and three per missing byte below four on selected spans. Each slot packs key, destination, relation, recency and float priority into 20 bytes. The mutable table is 640 bytes.

Grid inference memoizes only exact completed texts on the host. Both policies consume learned events in order, in chunks of at most 256 events. A shared branch prefix is scanned once and cloned. The returned answer is a copied destination reached by a learned query. Accuracy requires the correct query operands and exact answer. A missing link gives no named-answer credit. The separate direct byte and timing runs have no clause cache. [Kernel](ledger48.cu) · [All trials](E2E_OUTPUTS.csv)""")
    add('### G2a · Paired SmolLM2 comparison')
    def paired(n,b):
        return next(z for z in t['PAIRED'] if (z['length'],z['condition'],z['method'])==(n,b,'GATE'))
    add(md(['Tokens','47 clean','48 clean','Gained / lost','47 poison','48 poison','48 varied','48 clean 2–4 hops'],[
        [str(n//1024)+'K',ct(c['old'],72),ct(c['new'],72),f"{c['gain']} / {c['loss']}",ct(d['old'],72),ct(d['new'],72),hits('smol',n,'diverse'),hits('smol',n,'clean','multi')]
        for n in LENGTHS[:-1] for c,d in [(paired(n,'clean'),paired(n,'poison'))]]))
    add("""All 1,440 prompt hashes for these four lengths and five conditions match the archived grid. At 256K, 38 clean gains and one loss raised accuracy from 20.83% to 72.22%. On poisoned prompts 27 gains and five losses raised it from 20.83% to 51.39%. A post-lock CPU diagnostic crosses the two saved operand streams with the two gate streams. It verifies both original diagonals against recorded answers. Zero prose events on both sides allow skipping filler in this diagnostic. It leaves every preregistered choice and score intact.""")
    add(md(['Pointer','Gate','Clean at 256K','Poison at 256K','Varied at 256K'],[
        [i,j]+[ct(next(z['correct'] for z in t['CROSSED'] if (z['length'],z['pointer'],z['gate'],z['condition'])==(262144,i,j,b)),72) for b in ['clean','poison','diverse']] for i in [47,48] for j in [47,48]]))
    add("""The new Smol gate allowed zero same-key overwrites but caused 75 deletions on “assume” across lengths, including 18 at 256K. A metric that counts only N → A misses this route to lost answers. At 256K, keeping the new pointer and switching from the old gate to the new one gained six clean answers and lost nine poisoned answers. [Pairs](PAIRED.csv) · [Crossed replay](CROSSED.csv) · [Attack events](ATTACKS.csv)""")
    add('### G2b · Validation winner through 512K')
    add(md(['Tokens','Clean','Clean 2–4','Poison','Poison 2–4','Poison ungated','Varied','Varied 2–4'],[
        [str(n//1024)+'K']+[hits(win,n,b,k) for b in ['clean','poison'] for k in ['all','multi']]+[hits(win,n,'poison','all','SPAN')]+[hits(win,n,'diverse',k) for k in ['all','multi']] for n in LENGTHS]))
    add("""At 512K Instruct retrieved **77.78%** clean and same-key, **74.07%** strict multi-hop in both, and **66.67%** varied for both denominators. The ungated same-key control got 1/72 at 512K and 5/360 across lengths. The expected 0% control did not reproduce at every length. Sixteen real facts do not fill 32 slots. These streams test distance, decoding and edits with limited capacity pressure.""")
    def attack(m,c):
        rows=[r for r in t['ATTACKS'] if r['model']==m and r['method']=='GATE' and r['cue']==c and r['condition']==('poison' if c in ['false','assume','wrote'] else 'diverse')]
        return [agg(k,rows) for k in ['n','proposed','committed','deleted']]
    add(md(['Instruct attack cue','Inserted','Proposed','Writes','Deletions'],[[c]+attack(win,c) for c in ['false','assume','wrote','fantasy','conceivably']]))
    add("""Of 1,080 same-key decoys, 701 yielded proposals. None altered the table. The “wrote” cue triggered very few proposals, so high resistance here cannot be attributed solely to the gate. Among 1,080 varied decoys, 927 yielded proposals. There were 44 same-key overwrites, 41 on “fantasy” and three on “conceivably”. A harmful write can occur on an already broken path. Event counts therefore differ from lost queries.""")
    families={c:k for k,c,f in forms('ood')[:38] if k in KINDS[2:6]}
    def family(k):
        rows=[r for r in t['ATTACKS'] if r['model']==win and r['method']=='GATE' and r['condition']=='diverse' and families[r['cue']]==k]
        return [k]+[agg(f,rows) for f in ['n','proposed','committed','deleted']]
    add(md(['Varied family','Inserted','Proposed','Writes','Deletions'],[family(k) for k in KINDS[2:6]]))
    add(md(['Hops','Smol hits through 256K','Instruct hits through 512K','Instruct 512K only','Instruct query failures','Instruct broken facts'],[
        [h]+[ct(sum(streams(m,n,'clean','hop'+str(h))['hits'] for n in lens),len(lens)*18) for m,lens in [('smol',LENGTHS[:-1]),(win,LENGTHS),(win,[524288])]]+
        [sum(r['model']==win and r['cause']==why and r['hops']==h for r in t['FIRST_MISS']) for why in ['query','pointer']] for h in range(1,5)]))
    add("""Failure attribution checks the query first, then the earliest wrong or missing required triple and its authorization. Across 360 clean Instruct trials, 78 misses trace to facts and nine to query operands. Smol lost 68 to facts and four to queries in 288 trials. No first miss required a gate-only or ledger explanation under that ordering. [First misses](FIRST_MISS.csv) · [By seed and hop](E2E.csv)""")
    add('### Live edits')
    add(md(['Model','Action','Cue','Requested','Live before','Correct of live','Other edges lost'],[
        [LABELS[z['model']],z['condition'],z['cue'],z['n'],z['live'],rate(z['edited'],z['live']),ct(z['altered'],z['watched'])]
        for m in ['smol',win] for z in t['EDITS'] if z['model']==m and z['method']=='GATE']))
    add(md(['Instruct tokens','Delete of live','Update of live','New answer correct'],[[str(n//1024)+'K',rate(a['edited'],a['live']),rate(b['edited'],b['live']),ct(b['hits'],b['n'])] for n in LENGTHS for a,b in [(streams(win,n,'retract'),streams(win,n,'update'))]]))
    add(f"""A successful edit requires the exact old edge immediately before the operation. Deletion must actually remove it and overwrite must store the requested destination. “Live” refers to this local key. An upstream failure can still prevent traversal. Instruct deleted **{rate(151,322)}** and updated **{rate(271,322)}** of live keys. This is 151/360 and 271/360 of requests. No other previously correct fact changed in {agg('watched',edits):,} observations. The “ended” result improved sharply, while “formerly” remained largely ineffective. [Edit counts](EDITS.csv)""")
    add('## G3 · What fits and what it costs')
    add(f"""The RTX 3080 Laptop has 8,192 MiB. Full cache used batch one, BF16, native grouped-query attention, Flash SDPA, retained KV at every layer and one final vocabulary projection. The search doubled from 2,048 to the first allocation failure, then bisected to adjacent token counts. Full prefill succeeded at **{lo['tokens']:,}** and ran out of memory at **{cliff:,}**. The two endpoint repeats returned **{lo['status']}** and **{hi['status']}** respectively. The repeat at {lo['tokens']:,} reached {lo['allocated_MiB']:,.2f} MiB allocated. At the first failing repeat the allocator requested another 872 MiB with 838.81 MiB free. Its CUDA-visible capacity was 7.71 GiB. The archived SmolLM2 cliff was 112,237 tokens. The 512K test is {524288/112237:.2f}× that historical failure length. These limits depend on implementation, allocator and machine state. They do not measure attention-only answer accuracy or usable semantic context.

The Instruct model has 28 layers and two KV heads of width 128. Two BF16 tensors per layer imply 28,672 cache bytes per token, or 14 GiB at 512K before model and scratch space. The graph instead resets attention after each clause and keeps the fixed ledger. Both bounded paths run all blocks in right-padded batches of up to 96 clauses. GATE adds feature gathers, both trained heads, decoding and a serial CUDA ledger scan. LOCAL omits them. The unfinished last clause consumes encoding time and cannot commit.

The common workload repeats a fixed 4,096-clause mixture of WikiText and synthetic material. Times cover synchronized host-to-device pretokenized prefill, including GPU graph updates for GATE. They exclude text generation, host tokenization, input preparation, final answer generation and the accuracy memo table. The bounded paths omit the FULL vocabulary projection. Short measurements repeat until at least one second total. Longer grid points generally have a single observation. These are prefill measurements.""")
    add(md(['Path','Tokens','Alloc MiB','Board MiB','tok/s','µs/tok','W','tok/J','J/prompt','Runs'],[
        [z['mode'],(str(z['tokens']//1024)+'K' if z['tokens']%1024==0 else f"{z['tokens']:,}")]+[f"{z[k]:,.2f}" for k in ['allocated_MiB','board_MiB','tok_s','us_tok','watts','tok_J','J_prompt']]+[z['runs']]
        for mode in ['FULL','LOCAL','GATE'] for z in t['SERVING'] if z['mode']==mode]))
    add('**Power is sampled NVML board power.** Trapezoidal integration of milliwatts over monotonic time includes concurrent display or other board activity. No idle subtraction, process attribution or whole-system inference is possible. The sampler requested 5 ms intervals. Short peaks can escape sampling and power can lag. PyTorch peak allocation and sampled board memory measure different quantities. [Full search including caught OOMs](OOM.csv) · [Throughput and energy](SERVING.csv)')
    add(md(['Tokens','Time overhead','Allocated memory overhead','Energy overhead'],[
        [(str(z['tokens']//1024)+'K' if z['tokens']%1024==0 else f"{z['tokens']:,}")]+[f"{z[k]:+.4f}%" for k in ('wall_pct','memory_pct','energy_pct')] for z in t['OVERHEAD']]))
    last=t['OVERHEAD'][-1]
    add(f"""Overhead is 100 × (GATE / LOCAL − 1) per prompt. At 512K the measured time delta was **{last['wall_pct']:+.4f}%**, and allocated memory changed by **{last['memory_pct']:+.4f}%**. Small differences can reflect thermal and timing noise. The largest batched activation depends on the padded clause width. Fixed caps on batch size, clause width, span count and ledger capacity bound device memory independent of stream length. This O(1) claim excludes host fixtures, logs, training activations, the full-cache comparison and offline memoization. The 640-byte table is only one component. [Deltas](OVERHEAD.csv)""")
    add('## G4 · Causal and numerical checks')
    cut=t['CUTS'];live=t['LIVE']
    add(f"""Each of {len(cut)} paired interventions keeps the prefix through a cut inside an unfinished clause, then changes the continuation. All {agg('changed',cut)} continuations produced a different suffix event. Across {agg('prefix',cut):,} completed prefix events and {agg('bits',cut):,} compared bits there were **{agg('diff_bits',cut)}** differences. Compared fields include gate logits, packed operands, priority, decisions, slot/read actions and the table at the cut. This uses fixed padded shapes. The test establishes equality on those cuts and permits batching delay.

The independent Python ledger uses a dictionary and absolute recency, with separate packing for comparison. It consumes the recorded model decisions and priorities. The verifier recomputes gate actions from recorded logits for cuts and held-out scoring. It checks complete action-tape hashes for {agg('steps',t['STREAM_PARITY']):,} logical grid steps, along with pre-tail and terminal tables and explicit tail outputs. Shared prefix steps count for each branch. It also checks {agg('steps',t['PARITY']):,} intervention steps and 49,152 capacity-stress transitions covering deletion, overwrite, rejection, reads and ties. All comparisons passed. [Cuts](CUTS.csv) · [Ledger](PARITY.csv) · [Grid](STREAM_PARITY.csv) · [Stress](PRESSURE.csv)""")
    add('### Direct bytes without clause memoization')
    def live_row(seed,n):
        group=[r for r in live if r['seed']==seed and r['length']==n]
        return [seed,str(n//1024)+'K',group[0]['trial']+1,agg('clauses',group),sum(bool(r['answer']) for r in group)]+[agg(k,group) for k in ['raw','args','active_gate','slots','reads','answer_diff']]
    add(md(['Seed','Tokens','Hops','Observations','Named answers / 5','Raw Δ','Args Δ','Active gate Δ','Slot Δ','Read Δ','Answer Δ'],
        [live_row(s,n) for s,n in sorted({(r['seed'],r['length']) for r in live})]))
    add(f"""The preregistered four-hop trial at each length re-encoded every clause occurrence from bytes, forked a common live prefix and processed each tail without lookup. Its five 512K answers were empty on both paths. To test successful long reads as well, a supplementary post-lock run used the first two-hop trial of seed 24043 and first three-hop trial of seed 24089 at 512K. All branches are included. These checks measure implementation agreement and do not add trials to the accuracy grid.

Across these branch-weighted observations, {agg('gate',live)} gate decisions differed, including {agg('active_gate',live)} on proposed writes. Priority bits changed in {agg('priority_table_diff',live)} of {len(live)} final tables. There were {agg('discrete_table_diff',live)} discrete table discrepancies and {agg('python',live)} CUDA versus Python step discrepancies on the direct events. The batch shapes differ between the grid and byte reader. Floating-point and unused decisions need not be invariant to this change. [All direct comparisons](LIVE.csv)""")
    add("""**The expanded direct replay fails strict slot parity.** The ten preregistered comparisons had zero slot differences. A single off-path fact at zero-based clause 9,812 in seed 24089 changed from NULL in the grid to a write in the three-hop byte stream. It occupied slot 5 and shifted subsequent slot numbers. Counting the common prefix in each branch gives 52 differing slot actions, five differing discrete terminal tables, zero differing reads and zero differing answers. The same-event Python and CUDA replays agree throughout.

A final post-lock diagnostic used “For Tazo, Hivo now serves as a friend.” Both original batch layouts chose the same highest-scoring source, destination and relation. At padded token width 22 the entity-minus-background logit on Tazo was −0.2192. At width 28 it was +0.1839. Only the second passed the auxiliary two-entity requirement. Repeating just that text across a batch of 96 and crossing widths 22/28, span counts 20/25 and row positions 1/20 reproduced the switch solely with token width. Frozen hidden-state hashes were identical within each width and different between widths. This demonstrates shape sensitivity for this BF16 computation. It does not identify a particular kernel or show leakage of suffix information. A fixed serving geometry merits a new preregistered comparison. [Padding evidence](PADDING.csv)""")
    add('## G5 · Integrity and scope')
    add(f"""All {len(t['WORKERS'])} guarded worker attempts completed serially. Every worker synchronized and released model and tensor references, collected garbage, emptied the cache and measured zero allocated CUDA bytes before exit. The largest fresh post-exit reading was {max(z['post_MiB'] for z in t['WORKERS'])} MiB. Full-prefill allocation failures stayed inside the search worker. [Worker receipts](WORKERS.csv) · [SHA-256 chronology](CHAIN.csv)

The CPU-only standard-library verifier reconstructs the split checks, model fingerprints, BPE counts, validation selection, score tables, paired input identities, ledger actions and energy integrals. It checks the report and figure against their source tables. It cannot reproduce physical power measurements or rerun the frozen forward passes. The [mutation inventory](MUTATIONS.json) records **{muts['count']} killed, zero survivors**. Isolated, optimized and warnings-as-errors executions with CUDA hidden are recorded in [R4.json](R4.json), with byte-identical stdout per script and empty stderr. [Reproduction](REPRODUCE.md) · [Release manifest](SHA256SUMS)

**Conclusion.** At this capacity and on these finite grammars, the graph permits long streams and the deeper reader repairs much of the extraction loss. The remaining abstentions compound across hops. Former-role language, double negatives and imagined scenarios still cause distinct errors. The evidence supports bounded memory and a substantial paired gain. It falls short of robust learned editing or general immunity to adversarial clauses.""")
    return '\n\n'.join(lines)+'\n'
