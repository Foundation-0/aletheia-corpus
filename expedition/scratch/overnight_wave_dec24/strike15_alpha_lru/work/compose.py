import json,sys
from pathlib import Path
d=Path(sys.argv[1])
x=json.loads((d/'STAGE1_VERDICT.json').read_text())
small,big=x['budgets']
arms=list(small["primary"]["grammar"]["scores"])
cases=[b['primary'][c] for b in [small,big] for c in ('grammar','cpython')]
def mean(i,arm=-1,key='bpb'):
 return cases[i]['scores'][arms[arm]][key]['mean']
def delta(i,arm):
 return cases[i]['control_minus_full'][arms[arm]]['mean']
def score(c,a):
 s=c['scores'][a]['bpb']
 return f'{s["mean"]:.6f} ± {s["sd"]:.6f}'
def diff(c,a):
 p=c['control_minus_full'][a]
 return f'{p["mean"]:+.6f} ({p["p"]:.5g})'
def table(names,get):
 lines=['| Arm | Grammar 171k | CPython 171k | Grammar 1.51M | CPython 1.51M |','|:--|--:|--:|--:|--:|']
 for a in names:
  lines.append('| `'+a+'` | '+' | '.join(get(c,a) for c in cases)+' |')
 return '\n'.join(lines)
scores=table(arms,score)
pairs=table(arms[:-1],diff)
def flag(value):
 return 'PASS' if value else 'FAIL'
gates=', '.join(f'{n} {flag(c["gate_b"])}' for n,c in zip(('grammar 171k','CPython 171k','grammar 1.51M','CPython 1.51M'),cases))
meter='''| Parameters | NVML samples | Seconds | Mean W | Wh | Device peak MiB | Torch peak MiB | Exit bytes | Post MiB |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|'''
for b in (small,big):
 t=b['telemetry']
 meter+=f'\n| {b["runs"][0]["params"]:,} | {t["samples"]:,} | {t["wall_seconds"]:.3f} | {t["nvml_avg_power_w"]:.3f} | {t["energy_wh_run"]:.6f} | {t["sampled_device_peak_mib"]:.4f} | {b["peak_allocated_mib"]:.4f} | {b["exit_allocated_bytes"]} | {b["post_smi_mib"]} |'
def parts(i,a=-1):
 return f'{mean(i,a,"macro_bpb"):.6f} + {mean(i,a,"fiber_bpb"):.6f} = {mean(i,a):.6f}'
breakdown='''| Corpus and arm | 171,136 parameters | 1,514,656 parameters |
|:--|--:|--:|'''
for i,n in enumerate(['Grammar','CPython']):
 for j in (3,4,5):
  breakdown+=f'\n| {n} `{arms[j]}` | {parts(i,j)} | {parts(i+2,j)} |'
verdict=f'Gate B {flag(x["gate_b"])}. Results by corpus and size are {gates}.'
source=f'On CPython, merging changed the cost relative to pointers alone by {-delta(1,4):+.6f} BPB at 171k and {-delta(3,4):+.6f} at 1.51M. Compared with entropy routing, the changes were {-delta(1,2):+.6f} and {-delta(3,2):+.6f} BPB.'
intro=f'''# Do pointers to recent tokens save bits?

This tool tests a lossless way to represent repeated names in code. It lets people building tokenisers compare the cost of predicting the pattern with the cost of spelling out the names.

**The joint claim failed.** At 171k parameters the method beat all four controls on the scoped grammar. On CPython, pointers and merging cost {mean(1):.6f} and {mean(3):.6f} bits per original byte (BPB). Direct prediction cost {mean(1,0):.6f} and {mean(3,0):.6f}. Lower is better.

## Gate A failed on cache hits

Calibration used the last tenth of the training stream. It chose 16 closed tokens and 16 cache slots on CPython. The score used the cost of predicting the next event and any literal from one previous token. It favoured the smallest cache. The [protocol](PROTOCOL.md) fixes this choice before test scoring. The result applies to the selected setting.

| Held-out data | Hits | Misses | Hit rate | Miss rate | Merged symbols / Layer 1 | Ratio |
|:--|--:|--:|--:|--:|--:|--:|
| Grammar | 18,531 | 4,096 | 81.8977% | 18.1023% | 7,949 / 47,302 | 0.168048 |
| CPython | 35,519 | 118,865 | 23.0069% | 76.9931% | 102,721 / 233,462 | 0.439990 |

On CPython, merging raw tokens gave 216,155 symbols (0.925868). The pointer method cleared the 0.72 length threshold. It fell short of the required 50% hit rate among open tokens. The grammar used ten closed syntax tokens and 16 cache slots. It paid exactly two literals per function.

## Gate B and total cost

{verdict} Each cell gives mean ± sample standard deviation across seeds 17, 29, 43, 71 and 101. Each fit uses 171,136 or 1,514,656 trainable parameters.

{scores}

At 1.51M the grammar gain over entropy routing was {delta(2,2):.6f} BPB. It missed the 0.05 margin despite a small p value. The merged method had the lowest mean on the grammar at both sizes.

{source}

The next table gives the cost of the other arm minus the cost of merged pointers. Positive values favour merged pointers. Parentheses give two-sided paired Student p values against zero. The five pairs measure seed variation on one fixed split. With so few pairs the test depends on the normality assumption. The p values are unadjusted.

{pairs}

The grammar needs savings of at least 0.05 BPB against each of the first four arms. CPython needs positive savings against direct prediction, raw merging and anonymous grouping. Each required p must be below 0.01. Both sizes must pass. Pointers alone are an extra comparison on both corpora, as is entropy routing on CPython.

## Where the bits went

Each cell gives main stream + identity recovery including overhead = total BPB. Components are rounded independently.

{breakdown}

On CPython at 171k, pointers saved {mean(1,3,"fiber_bpb")-mean(1,5,"fiber_bpb"):.6f} BPB in recovery compared with anonymous grouping. The merged main stream cost {mean(1,5,"macro_bpb")-mean(1,3,"macro_bpb"):.6f} more. The two effects nearly cancelled.

'''
end=f'''
## Reproduce the checks

From this directory, the standard library checks cover the exact examples, the report and both GPU traces.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check_exact.py
python3 -I -B verify_results.py
```

The exact check runs `verify_alpha_lru_exact_q.py` with `-I -B`, `-I -O -B` and `-I -B -W error`. All three outputs have SHA-256 `697fbee0bbc0d721db5bee91a9469471f01aa75f73edc8736bbe7d17b640be56`. It checks 131,070 round trips, 30 scope settings, 4,224 cyclic settings and eight invalid streams.

For CPU replay, use Python 3.12, NumPy 2.5.5, SciPy 1.18.1 and PyTorch 2.15.0+cu132. The source files must match the hashes in `benchmark.py` under `/usr/lib/python3.14`. Run `OPENBLAS_NUM_THREADS=1 python3 -I -B check_codecs.py`. It checks recovery of every original byte and uses a separate cache to verify each rank and miss context.

For a new GPU run use a separate copy. The launcher writes new data and replaces the traces. Set `HOST_GUARD` to the external `host_resource_guard.py` and `PYTHON` to the interpreter with these dependencies. The guard requires an idle GPU and at least 10 GiB available host memory. Each size runs separately with a 900-second timeout.

```sh
./run_guarded.sh
python3 -I -B verify_results.py --build
```

## RTX 3080 Laptop GPU

The meter reads device power and memory through the NVIDIA Management Library (NVML) about every 50 ms. It integrates power over elapsed time including preparation, training and scoring. Sampled device memory can miss brief spikes. PyTorch also records its peak allocation and checks for zero allocated bytes at exit. The last column comes from nvidia-smi after the process exits.

{meter}

[Full per-seed results](STAGE1_VERDICT.json) include the calibration scores, codebooks for grouped and merged pointer events, input hashes, score counts, paired differences and telemetry checksums.
'''
(d/'README.md').write_text(intro+Path('theory.md').read_text()+end)
summary=f'''# Recency pointers and Layer 2 | {x["verdict"]}
Gate A FAIL on CPython. Ratio 102721/233462 = 0.439990 ≤ 0.72. Hits 35519/154384 = 23.0069% < 50%, misses 118865. F=16, K=16.
Grammar ratio 7949/47302 = 0.168048, 18531 hits (81.8977%), 4096 misses. F=10, K=16. Calibration used training only.
{verdict} Paired two-sided p < 0.01, grammar margin 0.05 BPB.
Total bits per original byte, mean ± sample SD across 17, 29, 43, 71, 101. Both sizes include every head.

{scores}

{source}
Grammar at 1.51M missed the entropy margin with a gain of {delta(2,2):.6f} BPB (p = {cases[2]["control_minus_full"][arms[2]]["p"]:.6g}).
Merged CPython macro + recovery including 96 bits overhead is {parts(1)} and {parts(3)} BPB.
Ideal model costs assume shared weights and codebooks. The exact cyclic threshold does not generalise to all access orders.
Guarded RTX 3080 Laptop GPU. All 120 fits, 20 paired comparisons, both traces and byte round trips verified.

{meter}

Three exact modes agree, eight planted faults caught. [Report](verified/STAGE1_VERDICT.json) and [README](verified/README.md). SHA256SUMS PASS. WEIGHTS=0.
'''
Path('summary_base.md').write_text(summary)
