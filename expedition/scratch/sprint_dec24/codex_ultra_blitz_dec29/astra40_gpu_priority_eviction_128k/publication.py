"""Render the original study report from the audited release tables."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from dataio import records
from storage import filehash

def integer(x):
    return f'{int(x):,}'

def pct(x):
    return f'{float(x):.2%}'

def render():
    def load(name):return json.loads(Path(name+'.json').read_bytes())
    p=load('PREREGISTRATION')
    decisions=load('DECISIONS')
    lock=load('LOCK')
    mutations=load('MUTATIONS')
    arms=p['arms']
    readers=arms[2:]
    tt=p['long']['lengths']
    tasks=p['long']['tasks']
    seeds=p['seeds']
    long=records('LONG')
    counts={(int(r['T']),r['task'],r['arm']):r for r in long}
    def val(t,k,field='hits',task='all'):
        return int(counts[t,task,k][field])
    def result(t,k,task='all'):
        c=counts.get((t,task,k))
        return '—' if not c else f"{integer(c['hits'])} ({pct(c['accuracy'])})"
    pool={(r['arm'],int(r['B'])):r for r in records('POOLED')}
    pre={(r['arm'],int(r['T'])):r for r in records('PREFILL')}
    out=[]
    def para(s):
        out.append(s+'\n')
    def table(header,rows):
        def row(a):return '| '+' | '.join(map(str,a))+' |'
        para('\n'.join([row(header),row(['---']+['---:']*(len(header)-1)),*(row(r) for r in rows)]))
    def more(title):para(f'<details><summary>{title}</summary>')
    def end():para('</details>')
    def size(t):return str(t//1024)+'K'
    def n(r,k):return int(r[k])
    def f(r,k):return float(r[k])
    def pick(name,**where):
        return [r for r in records(name) if all(r[k]==str(v) for k,v in where.items())]
    para('# ASTRA-40 GPU · What the frozen NL5 write margin can protect')
    para('**Use FIFO-128 for these streams if 128 slots are available.** It reached 95.40% at 64K and 95.57% at 128K. Both 128-slot policies matched unlimited replay. With a hard 32-slot budget, priority improved accuracy from 16.75% to 58.07% at 64K and from 7.12% to 19.88% at 128K. It passed the directional gate at both lengths and failed the 90% recovery gate at both. The locked scalar added no correct answers.')
    para('**The proposed confidence separation fails.** Every accepted period-ended write exposes just one of three margins per seed. Prose can receive exactly the same top score as a genuine fact. A later high-scoring relation can therefore evict a genuine lower-scoring relation, even when both are perfectly extracted.')
    para('![Retrieval, observed margins and serving efficiency](PRIORITY_EVICTION_128K.svg)')
    para('## Frozen experiment and decision rule')
    para('Three paired seeds (24017, 24043, 24089), six suites and 32 minimal-edit pairs per suite give 1,152 prompts per length. Each prompt has 16 gold writes and one question. K means 1,024 bytes. A hit requires the complete target as the prefix of seven greedy bytes. The four-hop reader and the ComplexSpinor cache persist across every 4,096-byte slab. Prompt generation and supervision labels were kept outside inference. Original FP32 parameters were retained. The 2,240,256-parameter backbone uses pre-cast BF16 affine operands and the 19,689-parameter NL5 head uses FP32. No gradients, checkpoint edits or retraining.')
    para('The native decision is a three-way argmax. We preregistered the winning margin `s = act[1] − max(act[0], act[2])` before discretization. The event MLP consumes five hard role counts and four terminator flags. A valid write already requires one source, one destination and one relation. Only the relation and terminator vary. The margin contains no continuous measure of uncertainty about the selected words.')
    para('The same single 256-thread CUDA block implements cached decode and scan. A key hit always replaces the value and score and refreshes time. A new key uses the next empty slot, then the lexicographic minimum of score and last write time. An equal score admits the newer write. A lower score is rejected. Last-write rank occupies the unused high byte of each seven-byte destination. With 32 slots the table grows from 512 to 640 bytes, exactly +128 bytes per sequence. At 128 slots the payloads are 2,048 and 2,560 bytes. Reader history, metadata and allocator rounding explain larger measured peaks.')
    para('Equal scores reproduce insertion FIFO when keys do not repeat. A hit refreshes priority recency while the original FIFO pointer stays put, so ties after hits can diverge at overflow. With at most M distinct keys, unthresholded policies return identical values. Their internal bytes differ. [No-overflow checks](NO_DRIFT.csv) compare the entire copy/action tape and all seven greedy bytes on all 2,446 eligible 32-slot prompts and all 4,608 at 128 slots. No differences were found.')
    best=next(c for c in lock['candidates'] if c['delta_tau']==lock['delta_tau'])
    base=lock['candidates'][0]
    para(f"**Validation lock.** Among {len(lock['candidates'])} pooled offsets, the selected `delta_tau = {lock['delta_tau']}` retained native writes only when `s + delta_tau > 0`. It preserved {integer(best['facts'])} exact facts and all {integer(best['hits'])} correct validation answers. Ordinary validation writes fell from {integer(base['wiki'])} to {integer(best['wiki'])} and off-position writes in validation prompts fell from {integer(base['off'])} to {integer(best['off'])}. On the long test it removed 76 of 26,462 prose writes at 64K and 198 of 53,678 at 128K. No lift, so the scalar benefit gate failed. [Selection and hashes](LOCK.json) were fixed before [test opening](TEST_OPEN.json).")
    para('## Exact retrieval and attribution')
    table(['Correct / 1,152',*map(size,tt)],[[k,*[result(t,k) for t in tt]] for k in arms]+[['Unlimited NL5 replay',*[integer(val(t,'FIFO-32','unlimited')) for t in tt]]])
    rep=decisions['A_repeat']
    para(f"The dense C control scored zero throughout. Registered A controls use the pinned ASTRA-38 FlashAttention outputs through 64K. A supplementary fresh rerun scored {rep['hits']}/{integer(rep['total'])}, with {rep['changed']} hit decisions and {rep['byte_diffs']} generated bytes different from the archive. A at 128K was timed only. [Replication evidence](A_REPLICATION.csv).")
    seedrows=records('LONG_SEEDS')
    def pooled(seed,t,k):return sum(n(r,'hits') for r in seedrows if r['seed']==str(seed) and r['T']==str(t) and r['arm']==k)
    table(['Paired hits / 384','64K FIFO-32','64K MINMARG-32','Δ','128K FIFO-32','128K MINMARG-32','Δ'],[[s,*[v for t in tt[2:] for v in (pooled(s,t,readers[0]),pooled(s,t,readers[1]),pooled(s,t,readers[1])-pooled(s,t,readers[0]))]] for s in seeds])
    para('At 64K, priority gained 484 answers over FIFO-32 and lost 8. At 128K it gained 171 and lost 24. These are paired descriptive results on three checkpoints. Pairs share almost the entire prompt, so treating 1,152 prompt outcomes as independent trials would overstate precision.')
    more('All suites and capacities · exact hits out of 192')
    table(['Length','Suite',*readers],[[size(t),task,*[val(t,k,task=task) for k in readers]] for t in tt for task in tasks])
    end()
    para('### Write accounting')
    para('Exact means a position, source, relation and destination match. Off counts emitted writes at nonfact positions before table admission. Gate counts those off-position writes rejected at a full table. Fact rejects and evictions count exact events. Rescue counts wrong answers fixed by replaying the same emitted events with unlimited storage.')
    table(['Length','Operator','Exact','Off','Gate','Fact rejects','All evictions','Facts evicted','Rescues'],
        [[size(t),k,*[integer(val(t,k,u)) for u in ('exact','off','reject_off','reject_true','evictions','true_evicted','rescued')]] for t in tt for k in readers])
    para('Every reader detected all 1,152 questions at every length. The 64K FIFO-32 reproduction matches the archived 17,990 exact facts, 6,302 evictions and 906 rescues out of 959 misses. At 64K MINMARG-32 evicted more exact facts than FIFO-32 yet preserved more answers. An evicted distractor and a missing first hop have different consequences.')
    para('### First missing link in each MINMARG-32 miss')
    para('For an unlimited-replay rescue, follow the successful path to its first unavailable link. Classify the write that displaced that link, or count its rejection. A fact-position replacement may itself follow earlier prose pressure. This accounting partitions misses without double-counting multi-hop failures.')
    table(['Length','Prose higher','Prose tie','Fact higher','Fact tie','Rejected link','Missing detection','Wrong extraction','Total misses'],
        [[size(t),*[val(t,readers[1],u) for u in ('loss_prose_higher','loss_prose_tie','loss_fact_higher','loss_fact_tie','loss_gate','absent_link','wrong_link')],1152-val(t,readers[1])] for t in tt[2:]])
    para('All 430 storage rescues at 64K and all 872 at 128K also succeeded after removing only off-position writes. At 128K, 51 misses remained because a required fact had no write. This isolates a capacity interaction with prose and ties. A strict maximum crossover alone cannot identify its causal role. [Suite counts](LONG.csv) · [Seed counts](LONG_SEEDS.csv).')
    para('## Why the tail matters')
    occ=records('OCCUPANCY')
    table(['Length','Strict crossover','Equal extrema','Both classes','Distinct keys, min–max','Above 32','Above 128'],
          [[size(t),f"{r['higher']}/1152 ({pct(r['crossover'])})",r['equal'],r['both'],o['min']+'–'+o['max'],o['over32'],o['over128']]
           for t,r,o in zip(tt,pick('TAIL',seed='all'),occ)])
    para('Crossover means max prose margin strictly exceeds min exact-fact margin, with all prompts in the denominator. Ten 16K prompts lack a prose write. The discrete upper endpoint is shared, and the prose median is higher than the true-fact median at each length. No continuous extreme-value model was fitted. The 128-slot arms never faced a full-table miss on this ladder. That result cannot establish how either would behave beyond the observed loads.')
    fields=['mean','std','p01','p05','p10','p25','p50','p75','p90','p95','p99','max']
    more('Native FP32 margin distributions · population SD and interpolated empirical quantiles')
    table(['Length','Class',*fields],[[size(n(r,'T')),r['kind'],*[f'{f(r,u):.4f}' for u in fields]] for r in pick('MARGINS',seed='all')])
    para('[Full precision and per-seed values](MARGINS.csv) · [Frequency of each score](HISTOGRAM.csv) · [Tail counts](TAIL.csv)')
    end()
    para('**Exploratory relation check.** For the last genuine write per key at 128K, the following counts separate exact extraction from the probability that the extracted value was still present at the final question. All three heads rank period-ended writes in the order friend, partner, mentor. [All lengths](RELATIONS.csv).')
    table(['Relation','Exact latest writes','Still present at 32','Retained','Prose writes'],[[r['relation'],r['extracted'],r['retained'],pct(r['survival']),r['prose']] for r in pick('RELATIONS',T=131072)])
    para('## Adversaries and archived grids')
    ow=records('OVERWRITE')
    def total(field):return sum(n(r,field) for r in ow)
    para(f"**Lower-margin hits.** The long MINMARG-32 runs contained {sum(val(t,readers[1],'gold_pair') for t in tt)} in-table exact gold overwrite pairs, none strictly lower because their relation and period were unchanged. Changing the second terminator to an exclamation mark in 192 separate frozen-text probes produced {total('both')} correctly detected pairs. Of {total('lower')} lower-margin hits, {total('updated')} updated the same slot and stored the new score. {total('lower_hit')} of those answered the question correctly. This test separates a detector failure from a table rejection. [Overwrite evidence](OVERWRITE.csv).")
    para('With 32 slots full, the synthetic hit reduced its score from 10 to 1. An incoming score of 3 evicted that updated entry. Keeping the old maximum instead preserved the new value and rejected the challenger. On the natural ladder, keeping the maximum changed zero final MINMARG-32 answers. The tie probe evicted slot 1 after slot 0 was refreshed. A score-2 challenger failed against a minimum of 5. [Interventions](PROBES.csv).')
    para('**Genuine overflow.** The injected path bypasses detection and uses the very same device update function. The text path runs the frozen detector on one distinct-key sequence per seed and size. Counts inspect every key directly. They measure retained values, without adding question-detection errors.')
    over=records('OVERFLOW')
    def overrow(num,k):
        def agg(mode,fld):return sum(n(r,fld) for r in over if n(r,'n')==num and r['arm']==k and r['mode']==mode)
        return [num,k,str(agg('injected','retained'))+'/'+str(3*num),agg('injected','first_half'),agg('injected','last_half'),
                agg('text','extracted'),agg('text','retained')]
    table(['Keys','Arm','Injected retained','Earlier half','Later half','Text exact','Text retained'],
          [overrow(num,k) for num in (40,48) for k in readers[:4]])
    para('At M = 32 the best possible retention of 40 or 48 distinct genuine values is 80% or 66.67%. Priority changes which ones survive. Both 128-slot arms retained every injected value. In the 40-fact text test they retained 115/120 because the detector missed five. In the 48-fact text test they retained 144/144. [Per-seed stress](OVERFLOW.csv).')
    para('**Archive regression.** Each grid has ten pooled cells of 768 examples. The 4K overlap was evaluated once. Each reader was rerun on all 11,520 unique prompts, plus reader-specific first-write and shuffled controls. The dense and historical ablation scores were bound to the same archived prompt hashes. The suffix tests compare every dense and augmented logit through the cut after changing all later bytes.')
    table(['Operator','Grid','Hits / 7,680','G2 / 10','G5 / 22','Exact cuts / 240','Hit changes','Span changes'],
          [[r['arm'],size(n(r,'grid'))+'–'+size(2*n(r,'grid')),integer(r['hit']),r['G2'],r['G5'],r['cuts'],r['changed'],r['span_changed']] for r in records('GRIDS')])
    para('Every arm passed both grids. Across all 11,520 unique prompts, the full seven-byte outputs of every reader agreed with the new FIFO-32 run. Even the locked scalar had zero hit or span changes against archived NL5, although it suppressed 40 writes on the shorter grid and 28 on the longer one.')
    para('[G2 details](ARCHIVE.csv) · [All 22 G5 controls](G5.csv) · [Cut hashes](CUTS.csv) · [Registered pass criteria](PREREGISTRATION.json)')
    para('## End-to-end prefill and seven-byte decode')
    para('B = 1, first paired one-hop prompt per seed. Each cell gives milliseconds, (T + 7) bytes/s and peak live MiB. Values use five synchronized repetitions after warmup, then the median of the three seed medians and the largest peak. No trace capture in the timed path.')
    def timing_cell(k,t):
        r=pre[k,t]
        return f"{f(r,'ms'):.2f} / {f(r,'tok_s'):,.0f} / {f(r,'MiB'):.3f}"
    table(['Arm · ms / tok/s / MiB',*map(size,tt)],[[k,*[timing_cell(k,t) for t in tt]] for k in arms])
    para('A uses FlashAttention and an extended RoPE table with exact overlap. Its BF16 KV cache is 4 layers × 2 tensors × B × 4 heads × (T + 7) × 64 × 2 bytes, or 4,096 B(T + 7) bytes. At B = 1 and T = 131,072 the cache is 536,899,584 bytes. The registered conservative workspace check passed and the measured peak was 1,583.721 MiB. These are allocator measurements, distinct from device-wide board memory. [Per-seed timings](TIMING.csv).')
    para('## CUDA-graph serving')
    para('Each arm used the same interleaved 8,192-byte evaluation prompts. After 8,191 prefix bytes, the timed graph generated 32 bytes beginning at the question mark. Order rotated by seed and batch. Each cell had at least 1.1 seconds of warmup and one second of synchronized active replay. Cache resets, prefix computation, trace collection and profiling were outside timing. Rates pool tokens, active time and integrated board joules. Peak is the maximum, and the CUPTI count is the median number of device operations for one separate cached question step.')
    def serve_row(k,b):
        r=pool[k,b]
        return [b,k,f"{f(r,'tok_s'):,.1f}",f"{f(r,'us_step'):,.2f}",f"{f(r,'delta_C_us'):+.2f}",f"{f(r,'delta_FIFO_us'):+.2f}",
                f"{f(r,'MiB'):,.3f}",f"{f(r,'board_W'):.2f}",f"{f(r,'tok_J'):,.2f}",f"{f(r,'J_tok'):.8f}",r['ops']]
    header=['B','Arm','tok/s','µs/step','Δ C µs','Δ FIFO-32 µs','MiB','W','tok/J','J/tok','Ops']
    table(header,[serve_row(k,b) for b in (1,128) for k in arms])
    more('Intermediate batches · 8, 32 and 64')
    table(header,[serve_row(k,b) for b in (8,32,64) for k in arms])
    end()
    b128=pool[readers[1],128]
    para(f"All five readers won 15/15 seed–batch comparisons and 5/5 pooled comparisons against A on strict simultaneous throughput, energy efficiency and peak allocation. At B = 128, MINMARG-32 achieved {f(b128,'speedup_A'):.2f}× the throughput and {f(b128,'efficiency_A'):.2f}× the tokens/J of A. Its measured cost versus FIFO-32 was {f(b128,'delta_FIFO_us'):+.2f} µs/step. Host timings include replay and synchronization overhead. Small signed deltas can reflect clock and scheduling variation. The serving prompts use 8K prefixes and provide little eviction pressure. These decode wins cannot predict long-context accuracy.")
    para('This is a fresh throughput measurement. FIFO-32 reached 4,469.6 tok/s at B = 1 and 312,638.0 tok/s at B = 128, below the prior 5,188.7 and 386,998.5. The discrete accuracy reproduction is exact. The native serving timings differ, and this experiment does not isolate the reason.')
    para('[All 105 seed cells](SERVING.csv) · [Pooled rates](POOLED.csv) · [CUPTI operations](DEVICE_OPS.csv)')
    para('## Parity, energy and audit trail')
    para('**Zero discrete differences.** Per reader, 699 sequence instances × 32 steps × three channels give 67,104 checked bytes (greedy, copy and emitted action), or 335,520 across five readers. Eager, warmed and final graph outputs agreed. PyTorch independently recomputed the prefix plus the first 31 generated bytes, then a Python dictionary replay applied the policy. FP32 logit equality was not a gate. [Serving parity](PARITY.csv).')
    para('For each reader, the Python table replay checked 283,115,520 long prompt positions, including all copy/action bytes, admission slots and final values, scores and recency. This replay shares the captured detector stream. Independent PyTorch detection was additionally checked on the first prompt of every seed, suite and length (72 prompts, 4,423,680 positions). The CPU audit recomputes the action margin from the frozen weights with a 3 × 10⁻⁶ numerical tolerance. Recorded GPU scores determine the exact distribution and tie tests. [Long replay](ONLINE.csv).')
    w=records('WORKERS')
    e=records('WORKER_ENERGY')
    j=sum(float(r['joules']) for r in e)
    para(f"**Host guard.** All {len(w)} GPU workers ran serially under the pinned guard with ≥10 GiB host availability, an idle device, offline mode, expandable segments and a 0.73 allocator fraction. Each reported zero live tensor bytes before exit. Fresh post-exit checks peaked at {max(n(r,'post_mib') for r in w)} MiB. The maximum sampled board footprint was {max(f(r,'sampled_MiB') for r in w):,.2f} MiB. The shell queue stopped between completed workers after seed 24043 and resumed at 24089. No partial run was used.")
    para(f"**Board energy.** The monitored workers integrated to {j:,.3f} J ({j/3600:.4f} Wh) including validation, warmups, profiling, audit and the additional A repeat. This excludes CPU and time outside the monitored intervals. NVML samples at nominal 5 ms spacing were integrated by the trapezoidal rule. Only synchronized replay intervals count toward serving tok/J. [Worker receipts](WORKERS.csv) · [Energy receipts](WORKER_ENERGY.csv).")
    para(f"**Integrity.** Both stdlib CPU entry points ran with CUDA hidden under `-I -B`, `-I -O -B` and `-I -B -W error`. Each program produced byte-identical stdout in all three modes, exit code zero and empty stderr. AST inspection found zero bare assertions. The declared mutation campaign killed {mutations['killed']}/{mutations['total']} with zero survivors. The finite negative tests cover the declared alterations only. [R4 receipts](R4.json) · [Mutation cases](MUTATIONS.json) · [Decisions](DECISIONS.json).")
    fam=mutations['families']
    para(f"The campaign includes {mutations['killed']-fam['csv']-fam['SHA256SUMS']} semantic and raw-evidence mutations, {fam['csv']} field edits tested against canonical CSV bytes and {fam['SHA256SUMS']} manifest attacks. [R4 verification digest](R4.json) for the verifier is `{load('R4')['verify_astra40_gpu'][0]['sha256']}` and for the mutator is `{load('R4')['mutate_astra40_gpu'][0]['sha256']}`.")
    para('The CPU verifier reconstructs the tables and checks the rendered artifacts. The unsigned [SHA256SUMS](SHA256SUMS) inventory passed strict verification. The mutable external log and compiler caches are excluded. [Reproduction instructions](REPRODUCE.md).')
    para(f"Preregistration SHA-256 `{filehash('PREREGISTRATION.json')}`  \nValidation lock SHA-256 `{filehash('LOCK.json')}`")
    return ('\n'.join(out)).encode()

if __name__=='__main__':
    Path('ASTRA40_GPU_REPORT.md').write_bytes(render())
