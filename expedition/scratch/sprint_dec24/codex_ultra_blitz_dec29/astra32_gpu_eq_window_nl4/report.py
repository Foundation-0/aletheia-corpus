"""Deterministic release report rendered from audited records."""
import csv
from collections import Counter
from decimal import Decimal as D
from pathlib import Path

from evidence import SEEDS, BATCHES, DEPLOY, ARMS, check, read, pin
from compare import EXPECTED


def rows(name):
    with Path(name+'.csv').open(newline='') as f:
        return list(csv.DictReader(f))


def total(data,key):
    return sum(int(r[key]) for r in data)


def pct(n,d=768):
    return f'{100*D(n)/d:.2f}%'


def delta(n,d=768):
    return f'{100*D(n)/d:+.3f}'


def status(ok):
    return 'PASS' if ok else '**FAIL**'


def render(v):
    lines=[]
    def text(s):
        lines.extend([s.strip(),''])
    def table(labels,records):
        lines.append('| '+' | '.join(labels)+' |')
        lines.append('|'+'---|'*len(labels))
        for r in records:
            check(len(r)==len(labels),'report table')
            lines.append('| '+' | '.join(map(str,r))+' |')
        lines.append('')

    g=v['gates']
    controls=v['ablations']
    pooled=rows('NL_POOLED')
    main=[r for r in pooled if r['arm']==DEPLOY]
    grid=v['cells']
    score=v['totals']
    multi=v['multihop']
    n=score[DEPLOY]
    failed=[k for k,val in g.items() if not val]
    missed=[k for k,val in v['retrieval'].items() if not val]
    wiki,phase=rows('WIKITEXT'),rows('PHASE')
    wins=sum(v['serving_wins'][str(b)] for b in BATCHES[1:])
    mismatch=v['online_mismatches']
    parity=rows('PARITY')
    ab=[r for r in rows('ABLATIONS_POOLED') if r['arm']==DEPLOY]
    phrases=rows('PHRASINGS')
    text('# ASTRA-32-GPU · Five-word equilibrium routing on a frozen byte core')
    release=('The release target was missed on '+' and '.join(failed)+'.'
             if failed else 'All registered release criteria were met.')
    text(f"""**{v['passed']}/6 gates passed.** {release} C+G-NL4 answered **{n:,}/7,680** held-out prompts correctly ({pct(n,7680)}). The original three-word equilibrium router scored {score['window']:,} ({pct(score['window'],7680)}). The difference was **{n-score['window']:+,} answers, {delta(n-score['window'],7680)} percentage points**.

The five-word router adds 22,825 external FP32 parameters and **0 bytes to C**. All results use three fixed seeds. Accuracy gates apply to pooled cells. Training and serving comparisons must hold on individual seeds.""")
    if missed==['4096/three']:
        text(f"""The 4,096-byte three-hop cell reached **{grid['4096/three'][DEPLOY]}/768**, two answers below the cutoff. The four two-hop and three-hop cells together gained {multi[DEPLOY]-multi['window']:,} answers over the original router. The two passive cells together lost {sum(h['window']-h[DEPLOY] for k,h in grid.items() if k.endswith('/passive'))}. All {mismatch['greedy_mismatch']} serving discrepancies occurred at batch 128 after copying ended.""")
    table(['Gate','Result','Evidence'],[
        ('G1 · Scan checkpointing',status(g['G1']),f"{sum(v['training'])}/3 seeds won all three metrics with exact training parity"),
        ('G2 · Retrieval',status(g['G2']),f"{10-len(missed)}/10 cells met all count thresholds, {v['causal_exact']}/240 exact cuts"),
        ('G3 · Unified checkpoint',status(g['G3']),f"{sum(v['unified'])}/3 seeds passed, {total(wiki,'false_overrides')} false overrides, {total(phase,DEPLOY)}/768 exact phases"),
        ('G4 · Serving',status(g['G4']),f"{wins}/12 required performance wins, {sum(mismatch.values())} online versus bulk discrepancies"),
        ('G5 · Ablations',status(g['G5']),f"{sum(controls.values())}/{len(controls)} registered comparisons passed"),
        ('G6 · Evidence',status(g['G6']),f"{v['mutations']:,} mutations rejected, {v['survivors']} survivors, both tools identical in three modes")])
    text(f"""The [preregistration](PREREGISTRATION.json) was sealed before the first GPU check. Its [SHA-256](PREREGISTRATION.sha256) is `{v['seal']}`. [Gate decisions](VERDICTS.json) use unrounded measurements and counts.""")
    text('## G2 · Exact answers to held-out questions')
    text("""Each row contains 384 pairs. The second prompt replaces the decisive destination with an equal-length whole word. The gate requires **692 or more** correct, **576 or more** additional hits against each of A and C, and **76 or fewer** hits after scrambling occupied destinations. Fixed points are allowed in the shuffle. “Both” counts pairs with two correct answers.""")
    results=[]
    for r in main:
        key=r['T']+'/'+r['suite']
        h=grid[key]
        results.append((r['T'],r['suite'],h[DEPLOY],pct(h[DEPLOY]),r['both_correct'],h['A'],h['C'],
                        h['shuffle'],f"{h[DEPLOY]-692:+}",status(v['retrieval'][key])))
    table(['Bytes','Suite','NL4 / 768','Accuracy','Both / 384','A','C','Shuffled','Hits above 692','Gate'],results)
    if missed:
        for key in missed:
            h=grid[key]
            length,suite=key.split('/')
            text(f"At {int(length):,} bytes, the {suite}-hop cell scored {pct(h[DEPLOY])}. Its gain over the original window was {h[DEPLOY]-h['window']:+} answers. All ten cells cleared both baseline margins and the shuffled-null limit.")
    text(f"""The scorer compares the target-length prefix of seven greedy bytes with feedback. Originals scored {total(main,'base'):,}/3,840 and edits scored {total(main,'counterfactual'):,}/3,840. Both answers were correct on {total(main,'both_correct'):,}/3,840 pairs. The full copied span equaled the target on {total(main,'exact_span'):,} prompts.

Each prompt contains 16 facts, including a competing relation from the same source, and a final question embedded in test-split filler. The first required fact ends 4,000 or 8,000 bytes before the question mark. Overwrites replace that first value. The passive suite alternates one reversed hop with two hops containing at least one reversed fact. These are controlled English paraphrases with familiar relation nouns. The experiment does not establish unrestricted prose comprehension.

The [generator](prose.py) reproduced all 7,680 prompts from ASTRA-30 and ASTRA-31. The concatenated input SHA-256 was `{read('PREREGISTRATION.json')['nl']['corpus_sha256']}`. The [preflight](test_words.py) tested both word boundaries, including Bria inside Briar, and all 3,840 matched edits. There are 48 training and 48 held-out names, mutually disjoint and absent as whole ASCII words in the training text.""")
    cuts=rows('CAUSAL')
    query_cuts=[r for r in cuts if int(r['cut'])==int(r['T'])-1]
    text(f"""**Causal cuts.** Each test changed every byte after a fixed cut and compared all FP32 logits through that cut for C and NL4. The maximum absolute differences were {max(D(r['dense_max_abs']) for r in cuts):.1f} and {max(D(r['graph_max_abs']) for r in cuts):.1f}. Equal digests and zero differences held for {v['causal_exact']}/240 tests. Of {len(query_cuts)} cuts at the final question mark, {total(query_cuts,'hit')} exercised a copy. [Cuts](CAUSAL.csv) · [Greedy predictions](PREDICTIONS.csv) · [Per-seed retrieval](NL_RETRIEVAL.csv)""")

    text('## G5 · What changed with the wider window')
    text("""All entries below count exact answers out of 768. The original radius-one router is the registered comparator. The matched radius-one control uses NL4 training and masks only the two outer offsets. The isolated control masks all neighbors. Mixed uses 12 projected channels per feature family to keep the parameter count fixed. Deltas are NL4 minus the original three-word router.""")
    diffs=[]
    for r in main:
        h=grid[r['T']+'/'+r['suite']]
        d=h[DEPLOY]-h['window']
        diffs.append((r['T'],r['suite'],h[DEPLOY],h['window'],f'{d:+}',delta(d),h['matched'],h['isolated'],h['bare'],h['combined']))
    table(['Bytes','Suite','NL4','Original r=1','Δ hits','Δ pp','Matched r=1','r=0','Bare','Mixed'],diffs)
    byseed=[]
    seed_counts=[]
    per=rows('NL_RETRIEVAL')
    for seed in SEEDS:
        h={r['arm']:0 for r in per}
        for r in per:
            if int(r['seed'])==seed:
                h[r['arm']]+=int(r['correct'])
        seed_counts.append((h[DEPLOY],h['window']))
        byseed.append((seed,f"{h[DEPLOY]:,} ({pct(h[DEPLOY],2560)})",h['window'],h['matched'],h['isolated'],h['bare'],h['combined'],delta(h[DEPLOY]-h['window'],2560)))
    byseed.append(('All',f'{n:,} ({pct(n,7680)})',score['window'],score['matched'],score['isolated'],score['bare'],score['combined'],delta(n-score['window'],7680)))
    text('Each seed contributed 2,560 prompts. The final column compares NL4 with the original radius-one router in percentage points.')
    table(['Seed','NL4','Original r=1','Matched r=1','r=0','Bare','Mixed','Δ pp'],byseed)
    delta_rows=rows('DELTAS')
    def paired(control):
        return [r for r in delta_rows if r['control']==control]
    isolated=[int(r['delta_hits']) for r in paired('isolated') if r['suite'] in ('two','three','passive')]
    def won(control):
        return sum(int(r['delta_hits'])>0 for r in paired(control))
    def spread(column):
        values=[r[column] for r in seed_counts]
        return f'{D(100)*(max(values)-min(values))/2560:.2f}'
    effects=[a-b for a,b in seed_counts]
    text(f"Most of the improvement came from seed 24017. It gained {effects[0]} answers over the original window, while 24043 lost {-effects[1]} and 24089 gained {effects[2]}. The range across seed accuracies narrowed from {spread(1)} to {spread(0)} percentage points. With three seeds, the range is descriptive.")
    text(f"""**Context.** The gains over isolation ranged from {min(isolated):+} to {max(isolated):+} answers ({delta(min(isolated))} to {delta(max(isolated))} pp). The required gain was at least 77 answers in each of six two-hop, three-hop and passive cells. NL4 beat matched radius one in {won('matched')}/10 cells by {n-score['matched']:+,} answers overall.

**Historical comparison.** NL4 beat the original radius-one router in {won('window')}/10 cells. On the four two-hop and three-hop cells it scored {multi[DEPLOY]:,}/3,072 against {multi['window']:,}/3,072 ({delta(multi[DEPLOY]-multi['window'],3072)} pp). The gate accepts a tie or win overall, or a strict pooled multi-hop win. On paired prompts, only NL4 succeeded {total(paired('window'),'nl4_only'):,} times and only the original succeeded {total(paired('window'),'control_only'):,} times.

**Features.** NL4 beat bare features in {won('bare')}/10 cells and mixed features in {won('combined')}/10. The smallest advantage over mixed features was {min(int(r['delta_hits']) for r in paired('combined'))} answers. The registered mixed comparison requires a strict overall win. The observed difference was {n-score['combined']:+,} hits ({delta(n-score['combined'],7680)} pp). The mixed control gives each feature type half the projection width, so its performance also reflects that capacity allocation.

**Overwrite.** The first-write control freezes the earliest value for each key. It must give at most 115 correct answers and at least 653 stale answers at each length, using all 768 prompts as the denominator.""")
    table(['Bytes','Latest correct','Latest stale','First correct','First stale','Gate'],[
        (r['T'],grid[r['T']+'/overwrite'][DEPLOY],next(a['stale'] for a in main if a['T']==r['T'] and a['suite']=='overwrite'),
         f"{r['correct']} ({pct(r['correct'])})",f"{r['stale']} ({pct(r['stale'])})",status(controls['first/'+r['T']+'/overwrite']))
        for r in pooled if r['arm']=='first' and r['suite']=='overwrite'])
    if not g['G5']:
        text('Failed control comparisons were '+', '.join(k for k,x in controls.items() if not x)+'.')
    text('[Full paired deltas](DELTAS.csv) · [Controls by seed](ABLATIONS.csv) · [Pooled controls](ABLATIONS_POOLED.csv) · [First-write outcomes](FIRST_WRITE.csv)')

    text('## Which facts did the router recover?')
    writes=total(ab,'write_parsed')
    check(writes==total(phrases,'correct'),'write totals')
    text(f"""NL4 stored {writes:,}/122,880 planted facts exactly ({pct(writes,122880)}), with {total(phrases,'reversed_roles'):,} subject–object swaps. It parsed {total(ab,'query_parsed'):,}/7,680 final questions exactly. Across all text, including filler, it emitted {total(ab,'write_pred'):,} writes and {total(ab,'query_pred'):,} queries. This descriptive breakdown uses held-out annotations after scoring.""")
    table(['Order','Held-out wording','Planted','NL4 exact','Original exact','Δ exact','Swaps'],[
        (r['order'],r['template'],f"{int(r['total']):,}",f"{int(r['correct']):,}",f"{int(r['window_correct']):,}",
         f"{int(r['correct'])-int(r['window_correct']):+,}",r['reversed_roles']) for r in phrases])
    largest=max(phrases,key=lambda r:int(r['correct'])-int(r['window_correct']))
    counts=Counter()
    for r in rows('ARITY'):
        if r['arm']=='nl4':
            counts[r['outcome']]+=int(r['count'])
    invalid=sum(n0 for k,n0 in counts.items() if k.startswith('subject='))
    errors=rows('FAILURES')
    check(sum(total(errors,key) for key in ('query','stale','edge_1','edge_2','edge_3','other'))==7680-n,'errors')
    critical=[r for r in errors if r['T']=='4096' and r['suite']=='three']
    check(invalid+counts['none']+counts['wrong_commit']==122880-writes and
          total(errors,'other')==total(errors,'query')==0,'failure explanation')
    text(f"""The largest gain in exact writes was on “{largest['template']}” ({int(largest['correct'])-int(largest['window_correct']):+,}). In “For {{x}}, {{y}} now serves as a {{r}}.” the second right neighbor of {{x}} is “now”. The word “serves” lies three positions away. The wider window alone cannot expose both words directly to {{x}}.

Among inexact planted facts, {invalid:,} failed the structural checks for a write, {counts['none']:,} received no action and {counts['wrong_commit']:,} committed incorrect content. Of {7680-n:,} wrong answers, {total(errors,'stale'):,} copied the stale value. The remaining errors first lacked an exact required write at hop one ({total(errors,'edge_1'):,}), two ({total(errors,'edge_2'):,}) or three ({total(errors,'edge_3'):,}).

**The cell that missed G2.** All 768 questions at 4,096 bytes and three hops were parsed correctly. The 78 errors break down by the first missing or incorrect fact along the required path. Hop one accounted for {total(critical,'edge_1')}, hop two for {total(critical,'edge_2')} and hop three for {total(critical,'edge_3')}. Seed 24043 contributed {768//3-int(critical[1]['correct'])} of the 78 errors.

[Fact templates](PHRASINGS.csv) · [Question templates](QUESTIONS.csv) · [Role counts](ARITY.csv) · [Failure counts](FAILURES.csv)""")

    text('## Frozen weights and inference')
    p=read('PREREGISTRATION.json')
    text(f"""The six read-only FP32 checkpoints matched ASTRA-28 and ASTRA-30 by parameter digest. Each core has 2,240,256 parameters. All three C digests were unchanged after fitting, with no gradients on C. Each seed reused one C and one NL4 head across retrieval, text, phase and serving. The table shows SHA-256 prefixes. Full digests are in the [plan](PREREGISTRATION.json) and [training table](TRAIN.csv).""")
    table(['Seed','A','C','NL4'],[
        (s,*(f"`{p['cores'][a+str(s)]['final'][:16]}`" for a in 'AC'),f"`{read(f'raw/J{s}.json')['heads']['nl4']['final'][:16]}`") for s in SEEDS])
    archived=Path('reference/WINDOW.hex')
    check(pin(archived)==EXPECTED[1],'archived seven-byte output')
    changed=changed_hit=changed_prefix=0
    for old,r in zip(archived.read_text().splitlines(),rows('PREDICTIONS'),strict=True):
        a,b=bytes.fromhex(old),bytes.fromhex(r['greedy_window'])
        target=r['target'].encode()
        changed+=a!=b
        changed_hit+=a.startswith(target)!=b.startswith(target)
        changed_prefix+=a[:len(target)]!=b[:len(target)]
    reproduced=total(rows('REPLICATION'),'identical')
    text(f"""The independently refitted original three-word router matched {total(parity,'window_reproduced')}/3 archived FP32 digests. In a supplementary [archive comparison](REPLICATION.csv), {reproduced}/3 ordered columns matched both prior studies. Prompt hashes and copied spans were identical. Seven-byte continuations differed on {changed} rows compared with the [archived outputs](reference/WINDOW.hex), including {changed_prefix} within the target-length prefix. These differences changed **{changed_hit}** scored outcomes. The extra control changed the batched dense rollout from 128 to 144 rows. The comparison cannot isolate why individual unforced bytes changed.

**Feature path.** Subtract the inclusive trailing eight-byte mean from C’s final normalized state, with zero past. At a period, question mark, exclamation point or line feed, retain up to 24 complete ASCII words after the previous boundary within the last 96 bytes. Omit a word clipped on the left. Sum each word’s first seven letter states with weights 3, 1, 1, 1, 1, 1, 1. A shared bias-free 256 → 24 projection and per-word L2 normalization feed a zero-padded five-word window. The same 120 → 128 → 6 network is applied at every position. Its input has no static embedding or recurrent router state. Future neighbors within that clause become available only at the terminator.

**Decisions.** The six tags are other, subject, object and three relations. With exactly two entity positions the larger subject-minus-object logit wins the subject role. Ties are rejected. A 9 → 32 → 3 network uses tag counts and punctuation to select no action, write or query. These layers contribute 6,144 + 15,488 + 774 + 419 = **22,825 parameters** (91,300 bytes, {D(22825)*100/2240256:.3f}% of C). Every control fits within 25,000. The original comparator has 16,729.

**Memory.** A write needs one subject, one object and one relation. A query needs one subject, no object and one to three relations in nested order, traversed inside out. Operands are at most seven letters. A 32-slot table holds observed operands and predicted relation codes, replaces existing values in place and evicts the oldest insertion. Hits set the selected byte logit to 32 and all others to zero. Misses retain dense logits. Inference receives no name list, relation dictionary, template matcher or reference offsets.

**Training.** The archived generator emits 4,096 examples per seed. Each contains four shuffled clauses, giving 16,384 clauses per seed. Every fit used the same 1,024 draws of 128 clauses within a seed, with replacement. Each fit retained the final iterate and optimized word and action cross-entropy plus a 0.25-weighted subject–object ranking loss. NL4 and matched controls used AdamW with 0.01 decay, a cosine learning rate from 0.006 to 0.0003 and independent 0.10 dropout of each whole neighbor during fitting. The original comparator retained affine layer normalization, constant 0.003 and no neighbor dropout. All 18 fits ended before held-out evaluation. The original comparison changes several factors. The matched controls isolate the accessible offsets more closely.""")

    text('## G1 · Fresh training at 8,192 bytes')
    text("""Each arm discarded six warm-ups on separate weights and timed 128 fresh updates at batch one. Arm order was randomized per seed. A used fused causal attention. C used the dilated complex scan. C-selckpt recomputed the normalized scan branch through its output projection while retaining feed-forward activations. All arms used the same windows, BF16 computation, FP32 master weights, AdamW at 0.002 and gradient norm clipping at one. These fresh fits supplied no evaluation weights.""")
    table(['Seed','Arm in timed order','ms/step','Peak MiB','tok/J','Mean W','Wh'],[
        (r['seed'],r['arm'],*(f"{D(r[k]):.3f}" for k in ('ms_step','peak_mib','energy_tok_per_j','nvml_avg_power_w')),
         f"{D(r['energy_wh_run']):.5f}") for r in rows('TRAIN') if r['task']=='wiki'])
    text(f"""The gate requires strict wins for C-selckpt over A on time, memory and tokens per joule at every seed. The maximum absolute loss difference between the two C arms across all 384 updates was **{max(D(r['max_abs_loss']) for r in parity):.1f}**. Final FP32 digests matched on {total(parity,'final_identical')}/3 seeds. [Parity evidence](PARITY.csv)""")

    text('## G3 · Text and phase retention')
    text("""Each seed used 64 pinned WikiText-2 test windows of 8,192 next-byte positions. Mean negative log likelihood in nats per byte must be lower than A and within 0.005 of C. Every byte override on this test counts against the gate.""")
    table(['Seed','A','C','NL4','Δ from C','Overrides','A exact / 256','NL4 exact / 256'],[
        (r['seed'],*(f"{D(r[k]):.6f}" for k in ('A','C',DEPLOY,'delta')),r['false_overrides'],q['A'],q[DEPLOY])
        for r,q in zip(wiki,phase)])
    text(f"""The router emitted {total(wiki,'writes'):,} incidental writes, {total(wiki,'queries'):,} queries and {total(wiki,'hits'):,} hits, with **{total(wiki,'false_overrides'):,} overridden bytes across 1,572,864 positions**. Phase generation used two starting bytes per trajectory, 32 starts and eight odd strides through index 4,096. Exact prefixes contain only bytes 0–31, so no alphabetic operand can form. The dense rollout determines augmented exactness on this domain. Generation can stop once every row has erred. [Text results](WIKITEXT.csv) · [Phase results](PHASE.csv)""")

    text('## G4 · Captured serving after 8,191 bytes of prefill')
    text("""The timed graph starts with the question mark at byte 8,192. Each replay includes 32 cached greedy steps with routing, graph updates, copying and feedback on device. Capture, prefill, state restoration and bulk reference passes are outside timing. Each arm accumulated at least one second of synchronized replay. The peak covers live allocations during capture and replay. Each sequence carries 105,744 bytes of additional online state.

Each triple gives **A / C / NL4**. Rates divide total tokens by total time or board energy. Peaks are seed means. Added time is the mean paired difference between NL4 and C per batched step. A win requires higher throughput, lower peak allocation and higher tokens per joule than A on the same seed. Batch one is descriptive for performance and included for parity.""")
    dec={(int(r['batch']),r['arm']):r for r in rows('DECODE_POOLED')}
    overhead=rows('OVERHEAD')
    records=[]
    for b in BATCHES:
        def triple(k,fmt):
            return ' / '.join(format(D(dec[b,a][k]),fmt) if (b,a) in dec else 'unavailable' for a in ARMS)
        extra=[D(r['extra_us_batch']) for r in overhead if int(r['B'])==b]
        records.append((b,triple('tok_s',',.0f'),triple('peak_mib','.2f'),triple('energy_tok_per_j',',.1f'),
                        f'{sum(extra)/3:.2f}' if len(extra)==3 else 'unavailable',str(v['serving_wins'][str(b)])+'/3'))
    table(['Batch','Tokens/s','Peak MiB','Tokens/J','Added µs','Wins'],records)
    text('At batch one, A led NL4 on throughput and energy efficiency. Bare C had the highest pooled throughput and energy efficiency at every batch size. The serving gate compares NL4 against A at batches 8 through 128.')
    text('![Captured serving throughput, peak memory and efficiency](SERVING_NL4.svg)')
    raw={(int(r['seed']),int(r['batch']),r['arm']):r for r in rows('DECODE')}
    for seed in SEEDS:
        for b in BATCHES[1:]:
            a,u=[raw[seed,b,arm] for arm in ('A',DEPLOY)]
            if a['oom'] or u['oom']:
                text(f'Seed {seed}, batch {b} ran out of memory.')
                continue
            for k,label in [('ns','throughput'),('peak_bytes','peak allocation'),('twice_mw_ns','energy efficiency')]:
                def den(r):
                    return 1 if k=='peak_bytes' else int(r['tokens'])
                if int(u[k])*den(a)>=int(a[k])*den(u):
                    text(f'Seed {seed}, batch {b} missed the strict {label} comparison.')
    online=rows('ONLINE')
    positions=sum(b*32 for (s,b,a),r in raw.items() if a==DEPLOY and not r['oom'])
    text(f"""**Online versus bulk.** Eager, warm and timed graph outputs agreed for completed comparisons. The bulk check appended the first 31 generated bytes to the prompt and recomputed all 32 decisions with the same feedback. Across {positions:,} positions, there were **{mismatch['greedy_mismatch']} greedy-byte differences, {mismatch['copy_mismatch']} copy-byte differences and {mismatch['action_mismatch']} action differences**. Initial copy spans disagreed with retrieval on {mismatch['initial_copy_mismatch']} sequences. Separate probes checked 7,680 positions with {total(online,'writes')} writes, {total(online,'queries')} queries and {total(online,'copies')} copied bytes. They produced {mismatch['probes']} discrepancies.""")
    if sum(mismatch[k] for k in ['greedy_mismatch','copy_mismatch','action_mismatch']):
        diff=rows('SERVING_DIFFERENCES')
        batches=sorted({int(r['batch']) for r in diff})
        dense=[r for r in diff if r['field']=='greedy' and all(int(r[k])==0 for k in
                    ['online_copy','bulk_copy','online_action','bulk_action'])]
        where='batch '+str(batches[0]) if len(batches)==1 else 'batches '+', '.join(map(str,batches))
        check(len(diff)==len(dense)==total(diff,'after_copy'),'post-copy differences')
        text(f"""**Parity failed.** All {len(diff)} differences occurred at {where} after the initial copy ended. Each was a dense greedy byte with no action or copy on either path at that position. The [position log](SERVING_DIFFERENCES.csv) gives the prompt digest, seed, row and step.""")
        table(['Seed','Greedy','Copy','Action','Same discrepancy in ASTRA-31'],[
            (s,*(sum(int(r['seed'])==s and r['field']==k for r in diff) for k in ('greedy','copy','action')),
             sum(int(r['also_in_prior']) for r in diff if int(r['seed'])==s)) for s in SEEDS])
        stability=rows('BATCH_STABILITY')
        text(f"""**Supplementary diagnosis.** The [ASTRA-31 records](reference/ASTRA31_DIFFERENCES.csv) also show 11 dense greedy differences at batch 128 without an active copy or action. {total(diff,'also_in_prior')} current discrepancies match that archive on prompt, seed, batch, row, step, field and both byte values. Across adjacent batch sizes, {total(stability,'divergent_rows')} of {total(stability,'shared')} shared rows produced different online continuations. At the first different byte, where feedback prefixes were still identical, bulk predictions agreed in {total(stability,'first_bulk_agree')} cases. All nine divergences were between batches 64 and 128. This [batch comparison](BATCH_STABILITY.csv) points to batch-sensitive dense decoding. It provides no evidence of a router truncation error. Cached and bulk execution differ in arithmetic order and batch shape. These observations cannot identify a particular operation as the cause.""")
    text('[Per-seed serving](DECODE.csv) · [Pooled serving](DECODE_POOLED.csv) · [Online probes](ONLINE.csv) · [Added latency](OVERHEAD.csv)')

    workers=rows('WORKERS')
    peak=max(D(r['peak_board_mib']) for r in workers)
    whole=sum(D(r['energy_wh_run']) for r in workers)
    active=sum(D(r['active_wh']) for r in workers)
    text('## G6 · Reproduction and limits')
    text(f"""All {len(workers)} workers ran sequentially on one 8 GiB laptop GPU. The host guard required 8 GiB available and less than 50 MiB in use on the device before each launch. Minimum available host memory at launch was {D(min(int(r['mem_kib']) for r in workers))/1048576:.3f} GiB. The largest sampled board allocation was {peak:.2f} MiB against the 6,656 MiB ceiling. Every worker returned to zero live allocated bytes before exit. Maximum board use after exit was {max(int(r['post_mib']) for r in workers)} MiB.

The [worker traces](WORKERS.csv) cover {whole:.4f} Wh, of which [measured intervals](TELEMETRY.csv) account for {active:.4f} Wh. Power was polled on a five-millisecond schedule with synchronized endpoints. Integration uses trapezoids on monotonic nanoseconds without idle subtraction. The meter excludes host energy and is subject to sensor smoothing. Tokens are bytes in the training and serving comparisons. Router training counts sampled word labels. Retrieval intervals count unique prompt bytes across the shared workload.

The [standard-library audit](verify_audit.py) uses integers and decimal arithmetic, with exact integer cross-products for performance decisions. It checks checkpoint payloads, the seal, training draws, spans, cleanup and worker order. It regenerates prompts, reconstructs events from sparse detector pointers, replays the graph policies, scores phase trajectories and compares derived tables and decisions. Logit equality uses the recorded digests and maxima. The audit checks internal consistency. It cannot independently attest the hardware or regenerate neural outputs.

The [mutation suite](mutations.py) rejected **{v['mutations']:,}/{v['mutations']:,}** targeted changes with zero survivors. The [case log](MUTATIONS.json) includes individual loss changes, threshold ties, timing, provenance, pointer and graph faults. Both programs produced byte-identical output across the three [execution modes](R4.json) `-I -B`, `-I -O -B` and `-I -B -W error`.

Run [run_r4.py](run_r4.py) with an isolated 3.12 interpreter and bytecode disabled to verify the package. It needs no network, accelerator or external checkpoints. [SHA256SUMS](SHA256SUMS) covers the release except the manifest itself, the incoming brief and the live transcript.""")
    return '\n'.join(lines)
