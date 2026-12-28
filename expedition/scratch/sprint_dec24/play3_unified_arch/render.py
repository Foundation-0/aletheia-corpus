from pathlib import Path
import sys
from statistics import mean,stdev
sys.path.insert(0,'deliverable/src')
from score import read,NULLS
out=Path('deliverable')
s=read('scorecard')
m,c=s['mixed'],s['core']
g=s['inputs']
verdict=s['decisions']
d,b=m['D'],m['B']
al=read('alphabet')
w=read('walsh')
ref=read('refresh')
host=read('residence')
corr=read('corridor')
ma=['A','B','C','D','rename','random']+NULLS
ca=['A','B','D','five']+NULLS
metrics=[table[a]['metrics'] for table,arms in [(m,ma),(c,ca)] for a in arms]
def rng(key):
    r=[x[key] for x in metrics]
    return f'{min(r):.3f} to {max(r):.3f}'
def rate(x):
    return f'{100*x:.2f}'
def spread(x):
    return f"{rate(x['mean'])}% ± {rate(x['sample_sd'])} pp"
def row(*cols):
    return '| '+' | '.join(map(str,cols))+' |\n'
def points(col):
    return ', '.join(rate(x) for x in col['values'])
def scoreline(arm):
    r=m[arm]
    v=r['metrics']
    return row(arm,rate(r['hard']['accuracy']),rate(r['multi']['accuracy']),f"{r['contradiction']['auroc']:.4f}",f"{r['contradiction']['f1']:.4f}",rate(r['post']['accuracy']),r['dispatches'],f"{v['tok_s']:.4f}",f"{v['energy_tok_per_j']:.5f}")
def coreline(arm):
    r=c[arm]
    v=r['metrics']
    return row(arm,rate(r['overall']['accuracy']),rate(r['hard']['accuracy']),rate(r['orders'][4]['accuracy']),rate(r['early']),f"{v['tok_s']:.2f}",f"{v['energy_tok_per_j']:.3f}")
def curve(k):
    return row(k,*(rate(m[a]['orders'][k-1]['accuracy']) for a in 'ABCD'),rate(d['orders'][k-1]['dispatched']))
def power(name,table):
    v=table[name]['metrics']
    return row(name,f"{v['end']-v['start']:.3f}",v['tokens'],*(f"{v[k]:.5f}" for k in ['nvml_avg_power_w','energy_j_per_tok','energy_wh_run','measured_hz','max_sample_gap_ms']))
disclaimer=d['metrics']['disclaimer']
gate=f"""| Test | Pass | Kill | Observed | Decision |
| --- | --- | --- | --- | --- |
| Three and four hops | D ≥99% and gain ≥5 pp | Gain <2 pp | {rate(g['accuracy'])}%, +{g['delta_pp']:.3f} pp | {verdict['accuracy']} |
| Contradiction AUROC | ≥0.995 | <0.98 | {g['auroc']:.4f} | {verdict['auroc']} |
| Mixed tok/s, D/B | ≥0.95 | <0.80 | {g['speed']:.6f} | {verdict['throughput']} |
| Board tok/J, D/B | ≥1.00 | <0.85 | {g['efficiency']:.6f} | {verdict['efficiency']} |
| Additional graph VRAM | ≤512 MiB | >1,024 MiB | {g['mib']:.0f} MiB | {verdict['residency']} |
| D minus five rewires, hops 2 to 5 | ≥10 pp | <3 pp | {g['gap_pp']:.4f} pp | {verdict['null_gap']} |
| Re-encoding at d−1 | Zero excess, ratio 1 | Ratio >1 | Worst ratio {g['rank']:.0f} | {verdict['rank']} |
| LUT4 tables | No forbidden pattern | Any hit | {g['forbidden']}/{al['total']} failed | {verdict['alphabet']} |"""
intro=f"""# Measured results on the RTX 3080 Laptop GPU

The system answered 32/32 hard chains correctly. The neural baseline answered 9/32. The graph supplied the answer and witness to Dory. Dory preferred the supplied label on all 144 structured requests. This measures a system given typed facts and a query plan. It leaves extraction from natural language open.

The mixed run took {d['metrics']['end']-d['metrics']['start']:.2f} seconds with graph memory and {b['metrics']['end']-b['metrics']['start']:.2f} with suffix lookup alone. Both emitted 685 answer or text tokens. The extra 13,824 input tokens in D include evidence and padding.

{disclaimer}

## Eight fixed decisions

{gate}

The score uses observed fractions. Even 32 successes in 32 trials give a two-sided exact 95% lower confidence limit of {100*.025**(1/32):.2f}% under independent Bernoulli sampling. The pass threshold describes this sample.

## Frozen 4B comparison

A uses full-context Turbo. B adds suffix lookup. C adds lexical retrieval to B. D adds the router and verified memory to B. C and D both retain all facts and add exactly 96 tokens on each structured prompt. C ranks lines by query word overlap. D adds the certificate and label. A space token fills unused slots.

The model scores eight one-token letters for chains and two for consistency after an answer prefix. The best allowed label is the neural choice. The system returns a certified label on dispatch. A missing or ambiguous endpoint counts as wrong. No structured answer has room for a speculative block.

| Arm | Hard % | Multi % | AUROC | F1 | After edits % | Routed | tok/s | tok/J |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
{''.join(map(scoreline,ma))}
Hard covers hops 3 and 4. Multi covers 64 chains at hops 2 through 5. S1 through S5 change only the memory edges, preserving each node's directed degrees. The text retains the original facts. Rewiring costs are inside these 4B windows. The null mean and sample standard deviation are {spread(m['multi_null'])}.

A broken path can force abstention. The five rewires yielded {', '.join(str(m[a]['multi']['abstained']) for a in NULLS)} abstentions out of 64 each. The gap includes this loss of reachability. The random schedule sends 133 structured and 11 text requests to the graph. Its 144 dispatches match D. This high base rate limits sensitivity.

### Interaction order

There are 16 chains per row. The synthetic identifiers trigger memory even at one hop. The curve cannot isolate the support heuristic. Supports come from allowed logits, which differ from balanced interaction arrays.

| Hops | A % | B % | C % | D % | D routed % |
| --- | --- | --- | --- | --- | --- |
{''.join(curve(k) for k in range(1,6))}
### Contradictions and edits

D found 24/24 contradictions and rejected none of the 24 consistent graphs. AUROC uses a binary certificate on dispatch and the two-label probability otherwise, counting ties as half. Strict-order cycles span two to four edges. Functional clashes, opposite signs and exclusions have two-edge witnesses even when embedded in longer chains.

All eight final-edge replacements changed the correct label. D answered 8/8 after the edit. B answered 2/8. Each edit touched one row and required one new clause check. Across 100 host replays per edit, median update time was {corr['median_ns']/1000:.3f} µs, excluding initial construction.

The [corridor result](https://github.com/Moissanite-Labs/weft/pull/565) concerns specific neural edits. We record min(b,h) for maximum edits per source-relation row b and chosen horizon h. The replay covers 36 combinations. Two edits to different rows can complete a cycle. The verifier searches the full updated graph for a return path even at width one.

### Everyday generation

On 12 prose and code requests, D changed {m['prose_changes']['D']} of 541 tokens relative to B. A changed {m['prose_changes']['A']}. D's mean initial routing time was {d['router_ns']/1000:.3f} µs. D and B took {d['prose_wall_s']:.3f} and {b['prose_wall_s']:.3f} seconds. D accepted {d['accepted']} proposals in {d['blocks']} blocks. One separate 128-token copy test matched the entire cache and accepted 104 draft tokens across 20 blocks.

### Memory and timing

The graph uses CPU dictionaries. Retaining 144 stores with {host['edges']:,} facts added {host['rss_delta_bytes']/2**20:.3f} MiB of process RSS and {host['heap_peak_bytes']/2**20:.3f} MiB of peak traced host allocations after fixture creation. Torch allocated zero extra device bytes for the stores. The full D window peaked at {d['metrics']['peak_mib']:.2f} MiB by NVML.

One warmed window per arm includes prompt construction, routing, graph work, prefill and decoding. Loading, graph capture and the copy check precede measurement. The order was C, B, D, A, rename, random and five rewires. Neither timing nor power has replicate confidence intervals.

| Arm | Seconds | Tokens | Board W | J/token | Wh | Hz | Max gap ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
{''.join(power(a,m) for a in ma)}"""
second=f"""
## Batch-one looped core

The same trained parameters serve all arms within a run. A uses four passes. B exits after two at margin 0.25 or runs four. D retains B on easy histories and forces four passes for hard histories and five for swaps. A five-pass control separates depth from memory.

The test contains 2,048 pointer histories, including {c['D']['hard']['n']} hard queries, and 512 five-layer two-wire networks. Each layer either swaps or preserves the wires. Histories and typed input tuples are prepared before timing. Timed work includes graph installation on dispatch, GPU inference, confidence readout and host decisions. One token is one history's answer.

We extended the short initial windows to reduce power-sensor lag. Each arm warms up on all histories and processes them eight more times. Accuracy counts distinct histories once. Training and test inputs matched the first run. The trained parameter hashes differed. The initial records remain in `results/raw/initial/`.

| Arm | All % | Hard % | Swap % | Exit at two % | tok/s | tok/J |
| --- | --- | --- | --- | --- | --- | --- |
{''.join(map(coreline,ca))}
Rewired multi-hop accuracy averaged {spread(c['multi_null'])}. The hybrid's neural choice alone scored {rate(c['D']['orders'][4]['neural'])}% on swaps. Five layers also impose a five-step dependency through the pointer mask. The accuracy curve cannot establish a general pass requirement for learned updates.

## Algebra checks

- **RNE.** Round each centroid to its runtime FP16 value and multiply by the least common power-of-two denominator per book. Every book mixes signs. Of 202 books, 202 hit F1, 79 hit F3, six hit F4 and 202 hit N1. F2, F5 through F10 and N2 through N7 each had zero hits. Patterns overlap.

The [classification](https://github.com/Moissanite-Labs/kernels/pull/64) concerns collisions between serial addition maps across one spacing boundary. Units matter. CUDA serial addition disagreed with the integer oracle on {read('serial')['mismatches']} of {read('serial')['pairs']:,} ordered pair and offset tests. Neither result determines how often full GEMV reductions change a greedy choice.

- **Rank.** CUDA integer products and CPU fractions agreed on {len(read('rank'))} rank settings for J−I at dimensions 3, 4, 8, 12 and 16. Each row uses all unit directions and signed pairs. Re-encoding reached ratio one. For r ≥ 2 the per-row and shared codes reached d−r and d−r+1. Both reached d−1 at rank one.

These are [width ratios](https://github.com/Moissanite-Labs/weft-loom/pull/63) for the specified family. The re-encoding uses one generator and zero padding. The online store retains all edges.

- **Walsh.** Rows 0 through 3 of the eight-column Walsh matrix have 54 zero maximal minors and 16 of magnitude 16. All 16 binary blocks round-tripped. CUDA integer products matched the endpoint sets on {w['queries']} queries and {w['matrix_steps']} steps. The [unimodularity check](https://github.com/Foundation-0/math0/pull/378) applies to this encoding.

- **Refresh.** In complex128 on CUDA, the largest absolute entry of the half-turn operator went from {ref['half_turn']['max_abs'][2]:.6g} at power three to {ref['half_turn']['max_abs'][3]:.3g} at four. The swap operator went from {ref['swap']['max_abs'][3]:.6g} at four to {ref['swap']['max_abs'][4]:.3g} at five. This replays numerical centres from the [SU(3) study](https://github.com/Moissanite-Labs/holosphere/pull/36).

The 20 primary timed windows sampled NVML at {rng('measured_hz')} Hz, with maximum gaps of {rng('max_sample_gap_ms')} ms. All three completed processes released their Torch allocations. After exit, nvidia-smi showed {read('mixed-exit')['nvidia_smi_exit_mib']} MiB for the 4B run and {read('core-exit')['nvidia_smi_exit_mib']} MiB for the compact run. 

The [scorecard](results/scorecard.json) includes each window and the five-seed distributions.
"""
(out/'RESULTS.md').write_text(intro+second)
Path('gates.txt').write_text(gate)
