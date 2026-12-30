"""Rebuild the release report using only the locally audited records."""
from collections import Counter
import csv
from decimal import Decimal as D
from pathlib import Path

from evidence import SEEDS,DEPLOY,BATCHES,check,read


def rows(name):
    with Path(name+'.csv').open(newline='') as f:
        return list(csv.DictReader(f))


def total(data,k):
    return sum(int(r[k]) for r in data)


def pct(n,d=768):
    return f'{D(n)*100/d:.2f}%'


def pp(n,d=768):
    return f'{D(n)*100/d:+.3f}'


def show(truth):
    return 'PASS' if truth else '**FAIL**'


def render(v):
    g=[r for r in rows('NL_POOLED') if r['arm']==DEPLOY]
    hits={(r['T'],r['suite'],r['arm']):int(r['correct']) for r in rows('NL_POOLED')}
    ab=rows('ABLATIONS_POOLED')
    main=[r for r in ab if r['arm']==DEPLOY]
    writes=total(main,'write_parsed')
    phrases=rows('PHRASINGS')
    swaps=total(phrases,'reversed_roles')
    check(total(phrases,'correct')==writes,'phrase totals')
    g2=sum(v['retrieval'].values())
    g4=sum(v['serving_wins'][str(b)] for b in BATCHES[1:])
    m=v['online_mismatches']
    g5=v['ablations']
    ok=v['gates']
    tot=v['total_correct']
    overall=v['totals']
    w=rows('WIKITEXT')
    ph=rows('PHASE')
    out=[]
    def write(s=''):
        out.append(s)
    def table(header,records):
        write('| '+' | '.join(header)+' |')
        write('|'+'---|'*len(header))
        for record in records:
            write('| '+' | '.join(map(str,record))+' |')
        write()
    failed_list=[k for k,x in ok.items() if not x]
    failed=', '.join(failed_list[:-1])+' and '+failed_list[-1]
    window=[r for r in ab if r['arm']=='window']
    paired=[r for r in rows('PAIRED') if r['control']=='window']
    first=rows('FIRST_WRITE')
    check(overall['window']==7111 and tot==5919 and g2==0,'review retrieval interpretation')
    write(f"""# ASTRA-31-GPU · Binding roles at clause boundaries

**{v['passed']}/6 gates passed.** {failed} failed. C+G-NL3 answered **{tot:,}/7,680** held-out questions correctly ({pct(tot,7680)}). The equilibrium three-word window scored **7,111/7,680** (92.59%) and won all ten cells. Removing bare embeddings helped within the bidirectional architecture. The clause GRU trailed the window by {pp(7111-tot,7680).lstrip('+')} percentage points.

The router stored {writes:,}/122,880 planted edges exactly ({pct(writes,122880)}), with **{swaps:,} subject–object swaps**. Its 21,353 external parameters add **0 bytes** to the frozen core. The main errors came from missing or extra entity tags. The three-word equilibrium head remains the strongest of the tested retrieval systems.
""")
    table(['Gate','Result','Decisive observations'],[
        ('G1 · Training',show(ok['G1']),f"{sum(v['training'])}/3 seeds met speed, memory, efficiency and parity requirements"),
        ('G2 · Retrieval',show(ok['G2']),f"{g2}/10 cells passed and {v['causal_exact']}/240 cuts were exact"),
        ('G3 · Shared checkpoint',show(ok['G3']),f"{sum(v['unified'])}/3 seeds passed, {total(w,'false_overrides')} false overrides, {total(ph,DEPLOY)}/768 exact trajectories"),
        ('G4 · Serving',show(ok['G4']),f"{g4}/12 required performance wins, {sum(m.values())} mismatches across the parity checks"),
        ('G5 · Controls',show(ok['G5']),f"{sum(g5.values())}/23 registered contrasts passed"),
        ('G6 · Audit',show(ok['G6']),f"{v['mutations']:,} mutations killed, zero survivors, two programs each identical in three modes")])
    write(f"""The [preregistration](PREREGISTRATION.json) was sealed before GPU execution with SHA-256 `{v['seal']}`. All three seeds used the same registered architecture, budget and thresholds. [Machine-readable verdicts](VERDICTS.json) include every contrast.

## G2 · Held-out retrieval

The [generator](prose.py) reproduced all 7,680 prompts from ASTRA-30 byte for byte. Every cell pools 128 matched pairs from each of three seeds. Only the decisive destination changes, as a whole word of equal length. The gate requires at least 692 correct, at least 576 more than each baseline and at most 76 scrambled-target hits in every cell. The null shuffles occupied values at query time and permits fixed points. “Both” counts pairs with two successes.
""")
    results=[]
    for r in g:
        t,s=r['T'],r['suite']
        a,c,null=[hits[t,s,k] for k in ('A','C','shuffle')]
        results.append((t,s,r['correct'],pct(r['correct']),r['both_correct'],a,c,null,show(v['retrieval'][t+'/'+s])))
    table(['Bytes','Suite','NL3 / 768','Accuracy','Both / 384','A','C','Null','Gate'],results)
    write(f"""Every cell missed the accuracy threshold. The closest was one hop at 8,192 bytes, short by 46 hits. Both two-hop and both three-hop cells also missed the 576-hit margin against each baseline. Every scrambled null stayed within the limit.

Base prompts scored {total(g,'base'):,}/3,840 and their paired edits scored {total(g,'counterfactual'):,}/3,840. Both succeeded on {total(g,'both_correct'):,}/3,840 pairs. The scorer compares the reference-length prefix of seven greedy bytes with feedback. The copied span itself matched the full target on {total(g,'exact_span'):,} prompts.

Every prompt contains 16 facts, a competing relation from the same source, normalized WikiText-2 test filler and a final question. The first required fact ends 4,000 or 8,000 bytes before the question mark. For overwrite, this first fact is stale and the replacement comes later. Passive pairs alternate one reversed hop and two hops with one or both reversed. The subject owns the relation. In “Lola was selected as a trusted mentor by Opal.” the stored edge runs from Opal to Lola.

### Where errors entered

The detector parsed {total(main,'query_parsed'):,}/7,680 planted questions exactly and emitted {total(main,'query_pred'):,} queries including distractors. It emitted {total(main,'write_pred'):,} writes in total. Exact planted edges account for {pct(writes,total(main,'write_pred'))} of these.
""")
    table(['Order','Held-out template','Exact / planted','Recall','Swaps','Window exact'],
          [(r['order'],r['template'],f"{int(r['correct']):,} / {int(r['total']):,}",
            pct(r['correct'],int(r['total'])),r['reversed_roles'],f"{int(r['window_correct']):,}") for r in phrases])
    errors=rows('FAILURES')
    counts=Counter()
    for x in rows('ARITY'):
        if x['arm']=='bidir':
            counts[x['outcome']]+=int(x['count'])
    missing=counts['subject=0 object=1 relation=1']+counts['subject=1 object=0 relation=1']
    invalid=sum(n for key,n in counts.items() if key.startswith('subject='))
    check(122880-writes==counts['wrong_commit']+counts['none']+counts['query']+invalid,'failure partition')
    questions=[r for r in rows('QUESTIONS') if r['arm']=='bidir']
    q=Counter()
    spurious=Counter()
    for r in questions:
        q[r['result']]+=int(r['count'])
    for r in rows('SPURIOUS'):
        spurious[r['kind'],r['word']]+=int(r['count'])
    check(q['exact']==total(main,'query_parsed') and q['extra entity']==436,'query partition')
    win_counts=Counter()
    for r in rows('ARITY'):
        if r['arm']=='window':
            win_counts[r['outcome']]+=int(r['count'])
    write(f"""Of {122880-writes:,} inexact writes, {counts['none']:,} received no action, {counts['query']:,} received a query action without a commit, {invalid:,} failed structural checks after a predicted write, and {counts['wrong_commit']:,} committed incorrect content. Among structural failures, {missing:,} kept one relation and just one operand ({counts['subject=0 object=1 relation=1']:,} missing subjects and {counts['subject=1 object=0 relation=1']:,} missing objects).

The three-word window stored {total(window,'write_parsed'):,} edges exactly and parsed {total(window,'query_parsed'):,} questions exactly. It missed exactly one operand while keeping one relation on {win_counts['subject=0 object=1 relation=1']+win_counts['subject=1 object=0 relation=1']:,} writes. The largest drop in exact writes was on “The new … assigned to …”, where NL3 lost 3,179 edges. NL3 also produced {counts['subject=2 object=1 relation=1']+counts['subject=1 object=2 relation=1']:,} predicted writes with three entities and one relation. Among non-abstaining decisions on planted writes, “The” received an entity tag {spurious['write','The']:,} times and “For” received one {spurious['write','For']:,} times.

The 522 inexact questions comprised {q['extra entity']} query actions with extra entities, {q['no action']} abstentions, {q['no entity']} queries without an entity and {q['write action']} write actions. The “Could you …” form accounted for 386 misses and the “Do you …” form for 136. The detector assigned an entity role to “Could” {spurious['query','Could']} times. The [question breakdown](QUESTIONS.csv) groups clauses, while [spurious tags](SPURIOUS.csv) lists individual words.

There were **{7680-tot:,} wrong answers**. In priority order, {total(errors,'query'):,} lacked an exact query, {total(errors,'stale'):,} copied a stale value, and {total(errors,'edge_1'):,}, {total(errors,'edge_2'):,} and {total(errors,'edge_3'):,} first lacked a required exact write at hops one, two and three. These groups account for all errors. A missing write at more than one hop counts only at the earliest failed hop.

[Individual predictions](PREDICTIONS.csv) · [Scores by seed](NL_RETRIEVAL.csv) · [Failure counts](FAILURES.csv) · [Role counts](ARITY.csv) · [Template controls](PHRASINGS.csv)

## G5 · What changed with context and features

All entries are correct answers out of 768. The first three columns of scores use equilibrium features. “Bare” and “Both” keep the bidirectional architecture while changing its input to centered embeddings or the concatenation of the two features. Differences are percentage points relative to the named control.
""")
    grid=[]
    for r in g:
        t,s=r['T'],r['suite']
        n,i,l,b,c=[hits[t,s,k] for k in (DEPLOY,'isolated','window','bare','combined')]
        grid.append((t,s,n,i,l,b,c,pp(n-i),pp(n-l),pp(n-b),pp(n-c)))
    table(['Bytes','Suite','NL3','Isolated','Window','Bare','Both','Δ isolated','Δ window','Δ bare','Δ both'],grid)
    def wins(which):
        return sum(val for k,val in g5.items() if k.startswith(which+'/'))
    write(f"""**Context.** NL3 and the window both succeeded on {total(paired,'both'):,} prompts. The window alone succeeded on {total(paired,'control_only'):,}, NL3 alone on {total(paired,'bidir_only'):,}, and neither on {total(paired,'neither'):,}. NL3 gained at least 10 percentage points over isolated tagging in {wins('isolated')}/6 two-hop, three-hop and passive cells. It strictly beat the three-word window in {wins('window')}/4 two-hop and three-hop cells. The window and isolated heads share a 24-channel projection and a 72 → 128 → 6 network. The latter zeroes both neighbors throughout fitting and inference. Their 16,729 parameters differ from NL3's 21,353, so the comparison also changes capacity and the form of the classifier.

**Features.** NL3 beat the bare-only and combined inputs in all ten cells. Overall it scored {tot:,} against {overall['bare']:,} for bare and {overall['combined']:,} for both features. Its advantage over the combined input was **{tot-overall['combined']:+,} hits ({pp(tot-overall['combined'],7680)} pp)**. The registered tolerance was −0.5 pp, equivalent to at most 38 fewer hits. This comparison tests held-out performance. It cannot by itself identify memorization as the mechanism.
""")
    per_seed=rows('NL_RETRIEVAL')
    by_seed=[]
    for seed in SEEDS:
        def correct(arm):
            return total([r for r in per_seed if int(r['seed'])==seed and r['arm']==arm],'correct')
        by_seed.append((seed,correct(DEPLOY),correct('window'),correct('combined'),correct('bare'),correct('isolated')))
    write("The window led on each seed. Each entry below counts exact answers out of 2,560.\n")
    table(['Seed','NL3','Window','Both','Bare','Isolated'],by_seed)
    failed_controls=[k for k,val in g5.items() if not val]
    if failed_controls:
        write('**Failed controls**\n')
        for k in failed_controls:
            name,*parts=k.split('/')
            if name=='combined':
                write(f"- The overall feature contrast fell {overall['combined']-tot-38} hits short of the allowed margin.")
            else:
                t,s=parts
                n=hits[t,s,DEPLOY]
                c=hits[t,s,name]
                if name=='first':
                    write(f"- At {int(t):,} bytes the first-write policy returned the stale answer {v['first_stale'][t]} times, {653-v['first_stale'][t]} short of the required 653.")
                else:
                    target=77 if name=='isolated' else 1
                    write(f'- At {int(t):,} bytes, {s}-hop retrieval scored {n} for NL3 against {c} for the {name}, {c+target-n} hits short of the required difference.')
        write()
    write('**Overwrite.** The first-write policy must answer correctly on at most 115 prompts and return the stale value on at least 653. Each denominator is 768.\n')
    table(['Bytes','Latest correct','First correct','First stale','Gate'],
        [(r['T'],hits[r['T'],'overwrite',DEPLOY],r['correct']+' ('+pct(r['correct'])+')',
          r['stale']+' ('+pct(r['stale'])+')',show(g5['first/'+r['T']+'/overwrite']))
         for r in ab if r['arm']=='first' and r['suite']=='overwrite'])
    check([(total([z for z in first if int(z['T'])==t],'query'),total([z for z in first if int(z['T'])==t],'initial_write')) for t in (4096,8192)]==[(44,88),(42,90)],'first-write partition')
    write(f"""In each length group, 132 first-write outputs missed the stale value. At 4,096 bytes, 44 lacked an exact query and the other 88 lacked the original write. At 8,192 bytes those counts were 42 and 90. This control depends on recognizing the stale fact and the question in the first place. [First-write breakdown](FIRST_WRITE.csv)

[Pooled controls](ABLATIONS_POOLED.csv) · [Per-seed controls](ABLATIONS.csv) · [Paired disagreements](PAIRED.csv)

## Frozen cores and byte causality

The six read-only A and C arrays matched the final FP32 digests from ASTRA-28 and ASTRA-30. Each core has 2,240,256 parameters. Only the external router was fitted for retrieval, text evaluation, phase rollouts and serving. Each seed used one C array and one deployed router throughout. All C gradients remained absent and the post-fit core digests were unchanged.
""")
    p=read('PREREGISTRATION.json')
    table(['Seed','A digest prefix','C digest prefix','NL3 digest prefix'],
        [(s,p['cores']['A'+str(s)]['final'][:16],p['cores']['C'+str(s)]['final'][:16],
          read(f'raw/J{s}.json')['heads']['bidir']['final'][:16]) for s in SEEDS])
    cuts=rows('CAUSAL')
    write(f"""The external router has **21,353 FP32 parameters** (85,412 bytes, {D(21353)*100/2240256:.3f}% of C). Its projection, affine normalization, bias-free one-layer bidirectional GRU, role classifier and action classifier contribute 8,192 + 64 + 12,288 + 390 + 419. The combined and bare controls have 29,545 and 21,353 parameters. All are below 32,768.

Each byte contributes the final normalized state minus its trailing eight-position mean, including the current byte with zero past. At a period, exclamation point, question mark or line feed, the router takes up to 24 complete ASCII words since the preceding boundary within 96 bytes including the terminator. A word spanning the left edge is excluded. It pools the first seven letters with first-letter weight three and remaining weights one, projects 256 → 32 and applies layer normalization. The two recurrent directions each have 32 channels. The 64 → 6 head predicts other, subject, object and three relations. For two entity predictions the larger subject-minus-object logit wins the subject role. Ties are rejected. Five role counts and four punctuation flags feed a 9 → 32 → 3 action head. Inference has no name list, relation dictionary or sentence matcher.

One subject, one object and one relation permit a write. A query needs one subject, no object and one to three relations, traversed inside out. Operands are limited to seven letters. The 32-slot graph replaces existing keys in place and evicts in insertion order. A hit assigns logit 32 to the copied byte and zero to all others. A miss retains dense logits.

The GRU sees later words only within an already completed clause. Graph changes first affect next-byte logits at its boundary. Each [causal test](CAUSAL.csv) changed every subsequent byte and compared all FP32 logits through the cut for dense and augmented C. **{v['causal_exact']}/240** had equal hash pairs and zero maximum absolute difference in both streams. Of 120 query cuts, {sum(int(r['hit']) for r in cuts if int(r['cut'])==int(r['T'])-1)} had an active copy.

Within each seed, all five fits used the same 4,096 short annotated examples, 1,024 AdamW updates of 128 clauses, learning rate 0.003, decay 0.01 scaled by 256/input width on the projection, and the final iterate. The loss adds word and action cross-entropies and a 0.25-weighted pair ranking term. Training and held-out lists each have 48 names, disjoint from one another and from case-insensitive whole ASCII words in WikiText-2 train. [Preflight tests](test_words.py) cover Bria inside Briar, exact equal-length edits and all 3,840 pairs. These controlled English paraphrases reuse relation nouns and nested question syntax. Generalization to unrestricted prose remains untested.
""")
    write("""## G1 · Fresh training comparison

With batch size one and 8,192 bytes, each arm discarded six warm-ups on separate fresh weights and timed 128 updates. Arm order was randomized per seed. All used BF16 computation, FP32 master parameters, AdamW at 0.002, norm clipping at one and the same pinned windows. A used fused causal attention. Selective checkpointing recomputed the normalized scan branch through the output projection and retained feed-forward activations. These separate training runs never supplied evaluation weights.
""")
    table(['Seed','Arm','ms/step','Peak MiB','tok/J','Board W','Wh'],
          [(r['seed'],r['arm'],*(f"{D(r[k]):.3f}" for k in ('ms_step','peak_mib','energy_tok_per_j','nvml_avg_power_w')),
            f"{D(r['energy_wh_run']):.5f}") for r in rows('TRAIN') if r['task']=='wiki'])
    parity=rows('PARITY')
    write(f"""The maximum absolute difference across 384 paired losses was {max(D(r['max_abs_loss']) for r in parity):.1f}. Final FP32 parameter digests matched for {total(parity,'final_identical')}/3 seeds. [Per-fit measurements](TRAIN.csv) · [Parity](PARITY.csv)

## G3 · Text and phase retention

Each seed used 64 pinned WikiText-2 test windows of 8,192 bytes. Mean negative log likelihood is in nats per byte. The augmented loss must beat A and differ from C by at most 0.005. Every graph override on this test counts against the gate.
""")
    table(['Seed','A','C','NL3','Δ from C','Overrides','A exact / 256','NL3 exact / 256'],
         [(r['seed'],*(f"{D(r[k]):.6f}" for k in ('A','C',DEPLOY,'delta')),r['false_overrides'],q['A'],q[DEPLOY]) for r,q in zip(w,ph)])
    write(f"""Across 1,572,864 positions there were {total(w,'writes'):,} incidental writes, {total(w,'queries'):,} queries, {total(w,'hits'):,} graph hits and **{total(w,'false_overrides'):,} overridden bytes**. The phase test rolls out 32 starts and eight odd strides from two supplied bytes at length 4,096. A still-exact prefix contains only values 0 through 31, so no alphabetic operand can exist. The dense trajectory therefore determines exactness for the augmented system. Generation can stop once all rows are wrong. [Text results](WIKITEXT.csv) · [Phase results](PHASE.csv)

## G4 · Captured serving at 8,192 bytes

The measured path starts at the question mark, after 8,191 bytes of prefill. Each captured replay includes 32 cached greedy steps with routing, graph updates, copying and feedback on device. Prefill, capture, state restoration and bulk reference checks are outside timing. Each arm accumulated at least one second of synchronized active replay. Peak live allocation covers capture and replay. The router carries {96*8+95*256*4+7*256*4+2*32*8+16:,} extra state bytes per sequence.

Rates below divide pooled tokens by pooled seconds or board joules. Peaks are seed means. Added time is the mean paired difference between NL3 and bare C per batched step. Strict wins require all three metrics to beat A on an individual seed. Batch one is descriptive.
""")
    dec={(int(r['batch']),r['arm']):r for r in rows('DECODE_POOLED')}
    overhead=rows('OVERHEAD')
    grid=[]
    for b in BATCHES:
        def triple(k,fmt):
            return ' / '.join(format(D(dec[b,a][k]),fmt) if (b,a) in dec else 'unavailable' for a in ('A','C',DEPLOY))
        extra=sum(D(r['extra_us_batch']) for r in overhead if int(r['B'])==b)/3
        grid.append((b,triple('tok_s',',.0f'),triple('peak_mib','.2f'),triple('energy_tok_per_j',',.1f'),
                     f'{extra:.2f}',str(v['serving_wins'][str(b)])+'/3'))
    table(['Batch','tok/s A / C / NL3','Peak MiB A / C / NL3','tok/J A / C / NL3','Added µs','Wins'],grid)
    online=rows('ONLINE')
    write(f"""Eager, warm and timed streams agreed. The independent bulk pass appended the first 31 generated bytes to each prompt and recomputed all 32 decisions. Over {sum(BATCHES)*3*32:,} positions there were **{m['greedy_mismatch']} greedy byte, {m['copy_mismatch']} copy byte and {m['action_mismatch']} action mismatches**. Initial copy spans differed from retrieval on {m['initial_copy_mismatch']} sequences. Separate online probes checked 7,680 positions, including {total(online,'writes')} writes, {total(online,'queries')} queries and {total(online,'copies')} copied bytes, with {m['probes']} discrepancies.
""")
    if m['greedy_mismatch']+m['copy_mismatch']+m['action_mismatch']:
        detail=rows('SERVING_DIFFERENCES')
        uncovered=[r for r in detail if r['field']=='greedy' and r['online_copy']==r['bulk_copy']=='0']
        check(len(detail)==sum(m[k] for k in ('greedy_mismatch','copy_mismatch','action_mismatch')),'stream differences')
        counts_by_seed=Counter(r['seed'] for r in detail)
        check({r['batch'] for r in detail}=={'128'} and len(uncovered)==len(detail),'dense parity detail')
        for seed in SEEDS:
            cell=next(c for c in read(f'raw/D{seed}.json')['cells'] if c['batch']==128 and c['arm']==DEPLOY)
            data=bytes.fromhex(cell['stream'])
            for r in detail:
                if r['seed']==str(seed):
                    i=int(r['row'])*96+32
                    span=data[i:i+32].rstrip(bytes(1))
                    check(span and len(span)<=int(r['step']),'mismatch after copy')
        write(f'''**Serving parity failed.** All {len(uncovered)} differences occurred at batch 128 after the answer copy had ended. Seeds 24017, 24043 and 24089 contributed {counts_by_seed['24017']}, {counts_by_seed['24043']} and {counts_by_seed['24089']} respectively. The differences were dense predictions, with no copy or graph action on either path at the affected positions. The cached recurrence and parallel scan use different arithmetic orders and batch shapes. The recorded outputs cannot isolate the responsible operation. [Every differing position](SERVING_DIFFERENCES.csv) includes the prompt digest, zero-based step and both paths' actions and bytes.\n''')
    decraw={(r['seed'],r['batch'],r['arm']):r for r in rows('DECODE')}
    for seed in SEEDS:
        for b in BATCHES[1:]:
            a,u=[decraw[str(seed),str(b),arm] for arm in ('A',DEPLOY)]
            if a['oom'] or u['oom']:
                write(f'- Seed {seed}, batch {b} ran out of memory.')
                continue
            for k,label in [('ns','throughput'),('peak_bytes','peak allocation'),('twice_mw_ns','energy efficiency')]:
                den=lambda r: 1 if k=='peak_bytes' else int(r['tokens'])
                if int(u[k])*den(a)>=int(a[k])*den(u):
                    write(f"- Seed {seed}, batch {b} missed the strict {label} comparison.")
    write("""
![Batched serving throughput, peak allocation and energy efficiency](SERVING_NL3.svg)

[Serving rows](DECODE.csv) · [Online probes](ONLINE.csv) · [Incremental latency](OVERHEAD.csv)
""")
    workers=rows('WORKERS')
    peak=max(D(r['peak_board_mib']) for r in workers)
    whole=sum(D(r['energy_wh_run']) for r in workers)
    write(f"""## G6 · Measurement limits and reproduction

The {len(workers)} completed workers ran sequentially on one 8 GiB laptop GPU. Before each launch, the guard required at least 8 GiB available host memory and less than 50 MiB of device use. The queue paused before retrieval until host memory recovered. The lowest prelaunch reading was {D(min(int(r['mem_kib']) for r in workers))/1048576:.3f} GiB available. The largest sampled board allocation was {peak:.2f} MiB, below the 6,656 MiB ceiling. Every worker recorded zero live allocated bytes after cleanup and at most {max(int(r['post_mib']) for r in workers)} MiB of board use after exit.

Board power was polled at roughly 5 ms intervals plus synchronized endpoints. Trapezoidal integration used monotonic nanoseconds with no idle subtraction. Whole-worker traces total {whole:.4f} Wh, including setup inside those traces. Energy estimates exclude the host and are subject to sensor smoothing and system activity. Training and serving tokens are bytes. Router fitting counts sampled word tags. Retrieval counts unique prompt bytes across the shared workload. [Worker traces](WORKERS.csv) · [Active intervals](TELEMETRY.csv)

The standard-library [verifier](verify_audit.py) uses integers and decimal arithmetic. It checks the seal, weights, training draws, input pins and receipts, regenerates the prompts, reconstructs events from sparse role pointers, replays graph policies, scores trajectories, integrates power and recomputes the gates. It checks recorded logits by paired digest and maximum difference. This consistency audit cannot independently recreate neural logits or attest the hardware.

The [mutation suite](mutations.py) rejected {v['mutations']:,} of {v['mutations']:,} targeted changes with zero survivors. An initial check found duplicate test labels. Adding row identifiers made the labels unique without changing the faults or scientific gates. [Mutation results](MUTATIONS.json) and [execution receipts](R4.json) record the tested faults and execution modes.

From this directory, run `verify_audit.py`, `mutations.py` and `run_r4.py` with an isolated 3.12 interpreter and bytecode output disabled. Verification needs no GPU, network, outside checkpoints or third-party packages. [Checksums](SHA256SUMS) cover the release except the manifest itself, the incoming brief and the live transcript.
""")
    return '\n'.join(out)
