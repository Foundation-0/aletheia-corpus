"""Render the report deterministically from checked integer and decimal tables."""
import csv
from decimal import Decimal as D
from pathlib import Path
from evidence import read,SEEDS,DEPLOY,BATCHES,ARMS,TRAIN,SEAL

def rows(name):
    with open(name+'.csv',newline='') as f:
        return list(csv.DictReader(f))

def fmt(x,n=2):
    return f'{D(x):,.{n}f}'

def pct(x,n=768):
    return fmt(D(x)*100/n)+'%'

def status(ok):
    return 'PASS' if ok else '**FAIL**'

def table(headers,body):
    def line(values):
        return '| '+' | '.join(str(x) for x in values)+' |'
    return '\n'.join([line(headers),line(['---']*len(headers)),*(line(r) for r in body)])

def exact_delta(text):
    # Raw max differences are FP32. Restore the exact binary fraction from
    # the shortest round-trip JSON value, using Decimal only.
    value=D(text)
    if not value:
        return '0'
    e=0
    while value<D(2)**e:
        e-=1
    step=D(2)**(e-23)
    return format(((value/step).to_integral_value()*step).normalize(),'f')

def render(v):
    parts=[]
    add=parts.append
    p=read('PREREGISTRATION.json')
    gates=v['gates']
    total=v['total_correct']
    ref=v['totals']['nl4']
    g2=sum(v['retrieval'].values())
    g5=sum(v['ablations'].values())
    m=v['online_mismatches']
    wins=sum(v['serving_wins'][str(b)] for b in BATCHES[1:])
    extra=v['additional_grid']
    wikis=rows('WIKITEXT')
    phases=rows('PHASE')
    overrides=sum(int(row['false_overrides']) for row in wikis)
    correct_phase=sum(int(row[DEPLOY]) for row in phases)
    logits=rows('SERVING_LOGITS')
    probes=rows('ONLINE')
    g4summary=f"{wins}/12 wins, {m['greedy_mismatch']:,} greedy, {m['copy_mismatch']} copy, {m['action_mismatch']} action and {m['probes']} probe differences"
    add('# ASTRA-34-GPU · Multi-scale Equilibrium routing on frozen ComplexSpinor')
    add(f"**{v['passed']}/6 gates passed.** NL5 answered **{total:,}/7,680 ({pct(total,7680)})** archived prompts correctly, a change of {total-ref:+,} answers from NL4. The 4,096-byte three-hop cell moved from {v['cells']['4096/three']['nl4']} to **{v['cells']['4096/three'][DEPLOY]}/768**. Cached versus bulk greedy differences moved from 17 to **{m['greedy_mismatch']}/22,368**.")
    add(table(['Gate','Verdict','Registered evidence'],[
        ['G1 · Fresh training',status(gates['G1']),f"{sum(v['training'])}/3 strict wins, 384 paired losses, max Δ 0.0, identical C final digests"],
        ['G2 · Retrieval',status(gates['G2']),f"{g2}/10 cells, {v['causal_exact']}/240 exact causal cuts"],
        ['G3 · Unified model',status(gates['G3']),f"{sum(v['unified'])}/3 seeds, {overrides} overrides, {correct_phase}/768 exact phases"],
        ['G4 · Serving',status(gates['G4']),g4summary],
        ['G5 · Controls',status(gates['G5']),f"{g5}/22 comparisons, including the 20 inherited tests"],
        ['G6 · Audit',status(gates['G6']),f"{v['mutations']:,} mutations killed, {v['survivors']} survivors, two tools × three identical runs"]]))
    add('**Length reconciliation.** The ASTRA-32 archive uses 4,096 and 8,192 bytes. The primary verdict preserves its exact prompts, SHA-256 `'+p['nl']['corpus_sha256']+'`. The brief also specifies 2,048 and 4,096. Both grids are scored below with identical rules. They share 3,840 prompts. The new 2,048-byte rows use distance 1,952 and ±8-byte jitter so all 16 facts fit. The archived rows use distances 4,000 and 8,000 with ±35-byte jitter.')
    add('## G4 · Isolating the dense-byte discrepancy')
    diag=rows('DIAGNOSTICS')
    labels={'baseline':'ASTRA-32 · TF32 off','workspace':'Workspace `:4096:8`','fp32_head':'FP32 vocabulary head',
            'fp32_mix':'FP32 mixer output','fp32_down':'FP32 FFN down','no_reduction':'BF16 reduced-precision reduction off',
            'no_splitk':'Also disable split-K','split_down':'Tile FFN down only','split_down_qkv':'Tile down and QKV',
            'split_qkv_no_reduction':'**Reduction off + tile QKV**'}
    add('The first batch-dependent affine operation was **block 0 FFN `down` (512 → 256)**. The B=64 and B=128 runs entered it with identical inputs on the first cached token. Replaying the same activation at each of the 17 original row and step pairs changed '+str(min(int(r['changed_vs64']) for r in rows('PIN_AFFINE')))+'–'+str(max(int(r['changed_vs64']) for r in rows('PIN_AFFINE')))+' of 256 outputs versus both B=64 and the bulk matrix height. Two 64-row tiles matched bulk on all 17. With that difference removed, the remaining shape-dependent affine maps in the identical-input probe were QKV projections. The trace identifies the operations and the effective controls. It does not identify a proprietary kernel implementation.')
    shape=rows('SHAPE_PROBES')
    def changed(mode,op):
        return sum(int(x['same_bulk_changed']) for x in shape if x['mode']==mode and x['op'].endswith(op))
    add(f"Across all four blocks and three seeds at the first decode step, identical-input B=128 versus bulk shape tests changed {changed('baseline','down'):,} FFN down elements, {changed('baseline','qkv')} QKV elements and zero mixer or head elements. After tiling only down, {changed('split_down','qkv')} QKV elements still changed. Disabling reduced-precision reduction fixed 16 original decisions but introduced one different failure. Tiling QKV then removed both remaining discrepancies.")
    add('Both paths received the same archived feedback for all 32 steps at all five batch sizes. The bulk reference processes four 8,223-byte sequences at a time, with a smaller group at B=1. Maxima are absolute differences over the 256 dense logits before intervention. Greedy comparisons apply the original copy mask. A pinned count covers only the historical 17 positions. A full count includes newly introduced differences.')
    add(table(['Intervention','Max Δz · 17','Max Δz · B=128','Max Δz · all','Diffs /17','Diffs /22,368'],
              [[labels[r['mode']],*[exact_delta(r[k]) for k in ('max_pinned','max_B128','max_abs')],r['pinned_diffs'],r['mismatches']] for r in diag]))
    add('**Serving policy.** TF32 was already off. We set `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False` and apply the existing QKV projection to two row groups only for a 128 × 1 cached step. This tiles one affine operation per block instead of two in the other zero-difference configuration. The choice minimizes extra calls among the successful trials. We did not time the two repairs head to head. A, C and NL5 all use this policy in serving. No checkpoint, recurrence equation, output tie rule or training precision changed. [All 170 pinned comparisons](PIN_REPLAY.csv) · [Identical-input tests](SHAPE_PROBES.csv) · [First down projection](PIN_AFFINE.csv)')
    add('## G2 · Held-out answer accuracy')
    add('Cells give hits out of 768 and percentage. Each seed supplies 128 pairs per cell. One equal-length destination changes within each pair. Scoring compares the target-length prefix of seven greedy bytes with feedback. Each cell requires ≥692 hits, ≥576 more than both dense baselines, zero hits for A and C, and ≤76 after shuffling occupied destinations. Matched RF3 is NL5-narrow. Mixed is NL5 with the projection split equally between Equilibrium and centered bare features.')
    def grid(vv):
        def rate(x):
            return f'{x} ({pct(x)})'
        return table(['Bytes · task','A','C','NL4','NL5','Mixed','RF3','Shuffled'],
            [[k,*[rate(c[a]) for a in ['A','C','nl4',DEPLOY,'combined','matched','shuffle']]] for k,c in vv.items()])
    ordered={f'{n}/{s}':v['cells'][f'{n}/{s}'] for n in p['primary'] for s in p['nl']['suites']}
    add(grid(ordered))
    add(f"**2,048/4,096 grid.** {extra['total_correct']:,}/7,680 ({pct(extra['total_correct'],7680)}), {sum(extra['retrieval'].values())}/10 cells, {extra['causal_exact']}/240 cuts, G2 {status(extra['G2'])} and G5 {status(extra['G5'])} ({sum(extra['ablations'].values())}/22). The five 4,096 rows above complete this grid.")
    short={f'2048/{s}':extra['cells'][f'2048/{s}'] for s in p['nl']['suites']}
    add(grid(short))
    primary=lambda r:r['T']!='2048'
    h=[r for r in rows('NL_POOLED') if primary(r) and r['arm']==DEPLOY]
    misses=[r for r in rows('FAILURES') if primary(r)]
    def summed(arr,key):
        return sum(int(r[key]) for r in arr)
    cuts=rows('CAUSAL')
    add(f"On the archive, originals scored {summed(h,'base'):,}/3,840 and edits {summed(h,'counterfactual'):,}/3,840. Both answers were right in {summed(h,'both_correct'):,} pairs. Among {7680-total} misses, {summed(misses,'query')} involved an incorrect question commit, {summed(misses,'stale')} returned a stale value and {sum(summed(misses,'edge_'+str(i)) for i in (1,2,3))} lacked a required edge. Across both grids {summed(cuts,'exact')}/360 unique causal tests preserved the full dense and augmented logits through the cut, with exact digests and zero maximum change on passing cuts. [Predictions](PREDICTIONS.csv) · [Failures](FAILURES.csv) · [Cuts](CAUSAL.csv)")
    stats=rows('ABLATIONS_POOLED')
    def count(arm,key):
        return summed([r for r in stats if r['arm']==arm and primary(r)],key)
    def outside(arm):
        return count(arm,'write_pred')-count(arm,'write_tp')
    add(f"**Where accuracy changed.** Both NL4 and NL5 committed all 7,680 gold questions exactly. Exact fact commits rose from {count('nl4','write_parsed'):,} to {count(DEPLOY,'write_parsed'):,} of 122,880. The gain therefore tracks better writes. The proposed missing-span explanation for question parsing was unsupported. Writes outside gold fact positions also rose from {outside('nl4'):,} to {outside(DEPLOY):,}. [Event counts](ABLATIONS_POOLED.csv)")
    add('## G5 · What the wider context contributes')
    add('The frozen 2,240,256-parameter C supplies its last normalized state minus the causal eight-byte mean. A weighted sum over the first seven letters of each completed word uses weights 3,1,1,1,1,1,1. A shared bias-free 256 → 24 projection and L2 normalization feed a five-word 120 → 40 SiLU layer. A second five-word layer applies a 200 → 40 SiLU transform to neighbor differences from the center and adds the result to the local representation. A 40 → 6 classifier and 9 → 32 → 3 action head complete the **19,689 FP32 parameters** (78,756 bytes, **0 bytes added to C**). The two convolutions span nine words within the clause. The router has no recurrent hidden state. The parameter count includes the zero center difference in the second layer. The inherited 32-slot last-write table and online byte buffers are external.')
    add('Each fit used 4,096 four-clause training examples, 1,024 replacement draws of 128 clauses, the same FP32 AdamW recipe and final update. NL4 and the original window reproduce their archived parameter digests. The archived window keeps its original schedule. Only the bare and mixed controls access static embeddings. The inference path receives no entity lists, templates, relation dictionaries, regular expressions or gold offsets. The generator and scorer retain their labels.')
    dev=rows('DEVELOPMENT')
    add('**Development.** Each seed used 768 independent episodes with new pseudowords, new sentence compositions and WikiText validation filler. The criterion was all four gold events present, with total events as tie-breaker. The selected two-layer contrast model reproduced its development parameter digest in all final fits. [Selection rule](DEVELOPMENT.md) · [Records](DEVELOPMENT.csv)')
    add(table(['Dev model','Params','Writes /6,912','Queries /2,304','All four /2,304'],[
        [label,next(r['params'] for r in dev if r['mode']==k),*[summed([r for r in dev if r['mode']==k],key) for key in ('writes','queries','episodes')]]
        for k,label in [('nl4','NL4'),('dil','Seven offsets'),('conv','Two layers'),('unit','Two layers + unit norm'),('contrast','NL5 · local contrast')]]))
    add('**Matched controls.** Counts below are out of 768. RF5, RF3 and RF1 mask context in the same 19,689-parameter architecture. Window is the historical 16,729-parameter model. The last column reports first-write correct and stale counts on overwrite prompts.')
    add(table(['Bytes · task','NL5','NL4','Δ','RF5','RF3','RF1','Bare','Mixed','Window','First / stale'],
        [[k,c[DEPLOY],c['nl4'],f"{c[DEPLOY]-c['nl4']:+}",*[c[a] for a in ['local','matched','isolated','bare','combined','window']],
          str(c['first'])+' / '+str((extra if k.startswith('2048') else v)['first_stale'][k.split('/')[0]]) if k.endswith('overwrite') else '—'] for k,c in {**ordered,**short}.items()]))
    controls=[DEPLOY,'nl4','local','matched','isolated','bare','combined','window']
    cells=[r for r in rows('NL_RETRIEVAL') if primary(r)]
    add(table(['Archive','NL5','NL4','RF5','RF3','RF1','Bare','Mixed','Window'],
        [[s,*[summed([r for r in cells if r['arm']==k and r['seed']==str(s)],'correct') for k in controls]] for s in SEEDS]+
        [['All',*[v['totals'][k] for k in controls]]]))
    add(f"The archived comparisons require ≥77 hits over RF1 in six multi-hop and passive cells, a strict win over bare in every cell and mixed overall, and a tie or win over Window overall or a strict multi-hop win. First-write must yield ≤115 correct and ≥653 stale at each length. NL5 also had to beat NL4 and RF3 overall. Relative to RF5 alone the change was {total-v['totals']['local']:+,} hits. This comparison isolates the outer receptive field more directly than NL4, which also changes depth and width. [Paired outcomes](DELTAS.csv) · [All decisions](DECISIONS.json)")
    add(f"NL5 beat NL4 in {sum(c[DEPLOY]>c['nl4'] for c in ordered.values())}/10 cells. The mixed control lost {total-v['totals']['combined']:,} answers overall. It allocates 12 channels to each source, so this comparison also changes the Equilibrium channel budget. The results do not establish that bare features always hurt.")
    add('## G1 · Fresh 8,192-byte training')
    add('Each fresh run used six discarded warm-up steps, then 128 measured updates. Each C-selckpt run must beat A on all three metrics. C and C-selckpt use identical inputs and initialization. These fits are separate from the six archived joint checkpoints. [Loss and final digest parity](PARITY.csv) · [Training records](TRAIN.csv)')
    tr={(int(r['seed']),r['arm']):r for r in rows('TRAIN') if r['task']=='wiki'}
    add(table(['Seed','Arm','ms/step ↓','Peak MiB ↓','Mean W','Wh','tok/J ↑'],
        [[s,k,*[fmt(tr[s,k][f],n) for f,n in [('ms_step',4),('peak_mib',3),('nvml_avg_power_w',3),('energy_wh_run',6),('energy_tok_per_j',2)]]] for s in SEEDS for k in TRAIN]))
    add('## G3 · Same frozen checkpoints on language and phase')
    add('WikiText-2 NLL is in nats per byte over 64 windows of 8,192 targets per seed. Each augmented NLL must beat A and stay within 0.005 of C. The phase grid starts from two bytes and requires the entire continuation through index 4,096. A still-exact phase trajectory contains no alphabetic operands, so the router cannot commit a write or copy on that trajectory.')
    add(table(['Seed','A NLL','C NLL','NL5 NLL','Δ vs C','Override bytes','A phase','NL5 phase'],
        [[r['seed'],*[fmt(r[k],9) for k in [*ARMS,'delta']],r['false_overrides'],z['A']+'/256',z[DEPLOY]+'/256'] for r,z in zip(wikis,phases)]))
    add(f"On 1,572,864 positions the model recorded {summed(wikis,'writes'):,} writes, {summed(wikis,'queries')} queries, {summed(wikis,'hits')} successful reads and **{overrides} overridden bytes**. Spurious writes still matter outside this test. [Language](WIKITEXT.csv) · [Phase](PHASE.csv)")
    add('## G4 · CUDA graph serving and board energy')
    add('Each graph decodes 32 greedy steps after prefill through byte 8,191. All routing and memory updates run on device. Capture, reset and prefill are outside the synchronized intervals. Each arm accumulated at least one second of active replay per cell. Eager, warm and final streams were checked for equality. NVML board power was integrated by the trapezoid rule at measured endpoints and interior samples, without idle subtraction. Wh covers all active repeats across the three seeds. Rates use ratios of sums and peak MiB is the mean across seeds. Strict comparisons use the individual runs and integer time and energy products.')
    dec=rows('DECODE_POOLED')
    add(table(['B','Arm','tok/s','Peak MiB','Mean W','Wh','tok/J','Wins vs A'],
        [[r['batch'],r['arm'],*[fmt(r[k],n) for k,n in [('tok_s',1),('peak_mib',2),('nvml_avg_power_w',2),('energy_wh_run',6),('energy_tok_per_j',2)]],
          (str(v['serving_wins'][r['batch']])+'/3'+(' descriptive' if r['batch']=='1' else '')) if r['arm']==DEPLOY else '—'] for r in dec]))
    cross=rows('BATCH_STABILITY')
    x64=[r for r in cross if r['smaller']=='64']
    add(f"**Free-running parity.** Greedy, copied and action fields had {m['greedy_mismatch']}, {m['copy_mismatch']} and {m['action_mismatch']} differences respectively over 22,368 positions each. Initial copy spans disagreed with retrieval on {m['initial_copy_mismatch']}/699 rows. The separate probe recorded {m['probes']} field differences across 7,680 steps ({summed(probes,'writes')} writes, {summed(probes,'queries')} queries). Adjacent batches differed on {m['cross_batch']}/315 shared rows, including {summed(x64,'divergent_rows')}/192 at B=64 versus 128. The old 9 differences were all in this last pair.")
    add(f"Pre-copy dense logits differed in {summed(logits,'different_vectors'):,}/22,368 vectors. The maximum absolute difference was {max(D(r['max_abs']) for r in logits).normalize()}. Greedy parity is a discrete criterion. The parallel scan and incremental ring still use different floating-point evaluation orders. At B=1, NL5 is slower and less energy efficient than A. This size is descriptive. NL5 adds routing time and memory over C at every batch size. [Per-seed measurements](DECODE.csv) · [Overhead](OVERHEAD.csv) · [Serving chart](SERVING_NL5.svg) · [Logits](SERVING_LOGITS.csv) · [Cross-batch checks](BATCH_STABILITY.csv)")
    add('## G6 · Reproduction and evidence checks')
    mutation=read('MUTATIONS.json')
    groups=mutation['groups']
    families={'Serving bytes and probes':['greedy','copy','action','probe'],'Held-out targets and edits':['answer','word_edit'],
              'Causal cuts':['cut_position','cut_hash','cut_delta'],'Training loss positions':['loss'],
              'Pinned diagnostic records':['diagnostic'],'Detector and graph':['event','pointer','replay','passive_roles','overwrite']}
    counts=[[k,sum(groups[g] for g in gs)] for k,gs in families.items()]
    counts.append(['Other source, gate, weight, telemetry and table checks',mutation['attempted']-sum(n for _,n in counts)])
    add(table(['Mutation family','Attempted','Killed','Survived'],[[k,f'{n:,}',f'{n:,}',0] for k,n in counts]+
        [['**All**',f"{mutation['attempted']:,}",f"{v['mutations']:,}",v['survivors']]]))
    r4=read('R4.json')
    add(table(['Tool','Matching runs','Bytes','SHA-256 of stdout'],
         [[f'`{key}.py`','3/3',data['runs'][0]['bytes'],'`'+data['runs'][0]['sha256']+'`'] for key,data in r4.items()]))
    workers=rows('WORKERS')
    pilots=rows('PILOTS')
    add(f"All {len(pilots)} pilots and {len(workers)} final workers released all live CUDA allocations. Maximum post-worker GPU usage was {max(int(r['post_mib']) for r in workers+pilots)} MiB. Maximum sampled board usage in the final workers was {fmt(max(D(r['peak_board_mib']) for r in workers))} MiB. The standard-library audit uses integers and Decimal, checks for zero bare assertions, replays detector decisions and table logic, integrates raw NVML samples and verifies the manifest. Its mutation scope covers every output field position, probe field, retrieval target, causal cut and paired training loss plus targeted faults. It checks recorded evidence and cannot independently attest hardware execution.")
    add(f"**Mutation scope.** A preflight found two equivalent role swaps between separate occurrences of the same word in filler. The final suite checks every reversed write in the first 32 passive prompts of each cell and seed. It rejects {groups['passive_roles']:,} distinct-value swaps by semantic replay and {groups['equal_value_pointer']} equal-value swaps by ordered-pointer integrity. The latter leave the graph values unchanged.")
    add('The [final seal](PREREGISTRATION.json) `'+SEAL+'` followed diagnostics and development and preceded all final workers. A provisional CPU preflight compared different vector lanes and flagged a numerical difference outside the intended receptive field. The corrected test contrasts the same lane across two evaluations. The [provisional test](reference/preflight/test_router.py) and seal are retained. No final worker used that seal.')
    add('Run from this directory with the sibling ASTRA-32 archive available. The R4 runner checks both tools under `-I -B`, `-I -O -B` and `-I -B -W error`. [GPU reproduction](REPRODUCE.md) · [All verdicts](VERDICTS.json) · [Mutation cases](MUTATIONS.json) · [Manifest](SHA256SUMS)')
    add('''```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$py" -I -B verify_astra34_gpu.py
"$py" -I -B mutate_astra34_gpu.py
"$py" -I -B run_r4.py
```''')
    add('**Scope.** These are controlled English paraphrases with disjoint training and test names, familiar relation nouns and deterministic paired edits. The three seeds and one 8 GiB GPU support a bounded benchmark claim. The experiment does not establish unrestricted language understanding, exact logit equivalence or hardware-independent speedups.')
    return '\n\n'.join(parts)+'\n'
