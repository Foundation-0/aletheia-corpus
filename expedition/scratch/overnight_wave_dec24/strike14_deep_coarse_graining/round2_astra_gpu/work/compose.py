from pathlib import Path
import json
D=Path('/tmp/wt_strike14_lhsq_gpu/tools/deep-coarse-graining')
doc=json.loads((D/'STAGE1_VERDICT.json').read_text())
runs=doc['budgets']
cases=[d['primary'][k] for d in runs for k in ('grammar','cpython')]
arms=list(cases[0]['scores'])
head='| Arm | Grammar 171k | CPython 171k | Grammar 1.51M | CPython 1.51M |\n|:--|--:|--:|--:|--:|'
def score(p,a):
 s=p['scores'][a]['bpb']
 return f"{s['mean']:.6f} ± {s['sd']:.6f}"
def gain(p,a):
 g=p['control_minus_full'][a]
 return f"{g['mean']:+.6f} ({g['p']:.4g})"
def table(fn,rows):
 return head+'\n'+'\n'.join('| `'+a+'` | '+' | '.join(fn(p,a) for p in cases)+' |' for a in rows)
means=table(score,arms)
pairs=table(gain,arms[:-1]).replace("+0.000000 (1)", "0.000000 (tie)")
def breakdown(p):
 s=p['scores'][arms[-1]]
 return ' + '.join(f"{s[k]['mean']:.7f}" for k in ['macro_bpb','fiber_bpb'])+' = '+f"{s['bpb']['mean']:.7f}"
def receipt(d):
 t=d['telemetry']
 return f"""| {d['runs'][0]['params']:,} | {t['samples']:,} | {t['wall_seconds']:.3f} | {t['nvml_avg_power_w']:.3f} | {t['energy_wh_run']:.6f} | {t['sampled_device_peak_mib']:.4f} | {d['peak_allocated_mib']:.4f} | {d['exit_allocated_bytes']} | {d['post_smi_mib']} |"""
receipts='\n'.join(map(receipt,runs))
text=f"""# Does grouping tokens before merging them save bits?

This tool measures how many bits a language model needs to recover every byte of a program. It tests a simple idea for people building tokenisers. If several names appear in the same places, predict the pattern first and then specify which name filled each slot.

**Both gates failed.** Grouping shortened the stream that the main model saw. On held-out CPython, the extra bits needed to recover the individual tokens cost more than the main model saved.

## What the decoder needs

Consider `(a12 +)` and `(a7 +)`. A model could learn one pattern for both. The decoder still needs to know which name appeared. We call the pattern a macro symbol and the set of tokens in each class its fiber. The full method (LHSQ) groups tokens by the distributions of their left and right neighbours, then merges common sequences of classes.

The Layer 1 baseline predicts tokens directly. The second arm merges frequent pairs and triples of those tokens, with 31 codes and a fixed decoder. The entropy arm cuts triples after the more surprising of the first two inputs and pools the other pair in the middle layers. It predicts all original tokens. This is the surprise rule used in [the earlier study](https://github.com/Moissanite-Labs/weft/pull/518), which differs from ranking openers by the entropy of their successors.

The three spatial arms use the same merger and local model. One shuffles labels within frequency bands, preserving class counts in each band. Another averages incoming and outgoing transition probabilities before clustering. The full version keeps them separate. See [the fixed protocol](PROTOCOL.md) for the grammar, split and training choices.

## Gate A

* **CPython passed.** The full method used 63,270 macro symbols for 233,462 tokens, a ratio of 0.271008 against a maximum of 0.65. Merging raw tokens reproduced 216,155 symbols (0.925868).
* **Grammar failed.** Among 13,570 matched openers, entropy routing cut immediately after 8,358 (61.59%). The full method cut after 1,362 (10.04%). The relative reduction was 83.70%, below 90%.

## Gate B

Both corpora failed at both sizes. Entries are total test bits per original byte (BPB), mean ± sample standard deviation over the same five seeds. Lower is better.

{means}

The full model must save at least 0.030 BPB on grammar and 0.015 on CPython against each alternative. Each cell below gives the other arm's BPB minus the full model's BPB, with the two-sided paired p value in parentheses. Positive values favour the full model. Both the margin and p < 0.01 must hold.

{pairs}

At the larger size, all five grammar differences against the reversible model are zero. A paired t statistic is undefined with zero variance. The report uses p = 1 as a conservative convention for that exact tie. The gain also misses the margin.

## Where the bits went

| Corpus | 171,136 parameters, macro + fiber = total | 1,514,656 parameters, macro + fiber = total |
|:--|--:|--:|
| Grammar | {breakdown(cases[0])} | {breakdown(cases[2])} |
| CPython | {breakdown(cases[1])} | {breakdown(cases[3])} |

At the smaller budget on CPython, separating directions saved 0.130853 macro BPB relative to the reversible average. The fiber cost rose by 0.135244 BPB. That left the full method 0.004391 BPB worse. One class absorbed 1,882,096 of 2,987,207 training tokens. Its local predictor has only the last two tokens to help decide which member to emit.

On the grammar the two clustering rules produced identical maps and dictionaries. This comparison cannot tell us whether direction helps. Small differences between repeated fits of that same representation reflect training variability. The frequency control uses one fixed shuffle, so variation across seeds covers training only.

## Accounting and scope

The training files are the top-level Python modules under `/usr/lib/python3.14`. Test files come from its `email` directory. The code checks the earlier study's split hashes before fitting. It learns the byte pairs, classes and longer patterns solely on train. The grammar uses a fixed lexer for variable-length names and punctuation.

The decoder starts with a 64-bit original length. For each macro symbol it expands the dictionary entry, then reads the token choices in order. Each choice uses a softmax restricted to the decoded class. Every byte projected to DEL carries an eight-bit literal, including DEL itself. Four literals restore the held-out source. Stop at the original byte count. No separate boundary or class stream is needed.

The score is the sum of negative log probabilities in bits, including partial windows, plus the length and literals. The fiber column includes these fixed costs for every arm. This measures ideal code length given shared models and training dictionaries. It excludes model transmission and finite precision coder overhead. The checks reconstruct bytes from the symbols and ranks. No weights are saved.

Each fit takes 320 updates. Dense training matrix operations including both backward products total 2,138,088,407,040 at width 64 and 8,774,316,195,840 at width 208. PyTorch counts each batch shape. The local head takes half the embedding and output parameters, leaving the Transformer blocks unchanged. The two heads use independent batches. Equal dense work allows different amounts of text per update.

## Reproduce

Run these checks from this directory with Python 3.12 or newer. These checks use the standard library and the checksum utility. The exact verifier checks finite examples using rational arithmetic. It does not establish a performance bound for CPython.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_results.py
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
python3 -I -B verify_deep_coarse_graining_exact_q.py
python3 -I -O -B verify_deep_coarse_graining_exact_q.py
python3 -I -B -W error verify_deep_coarse_graining_exact_q.py
```

All three modes pass 627 checks and detect six planted errors with identical stdout (SHA-256 `2b46d8a2682ee81bc587e6f85c6c243277bc6569c74e827aeea7e96d5b9554e0`). The report checker independently recomputes the scores, both gates, all 20 paired tests and the energy integrals.

The CPU codec replay needs the source tree above, NumPy {runs[0]['numpy']}, SciPy {runs[0]['scipy']} and PyTorch {runs[0]['torch']}. Run `OPENBLAS_NUM_THREADS=1 python3 -I -B check_codecs.py`. The benchmark and meter adapt code from commit `9cef22fd848f6bdfdaa5d6de36dc6d35a05c0e53` of the earlier study.

For a fresh GPU run use a separate copy since the commands write new traces and a report. The launcher requires the external `host_resource_guard.py` with a heavy pool and idle GPU check. Set `HOST_GUARD` to its absolute path. Each budget runs under a separate 900-second timeout with 10 GiB of available host RAM required.

```sh
unset CUDA_VISIBLE_DEVICES
./run_guarded.sh
python3 -I -B verify_results.py --build
```

## RTX 3080 Laptop GPU

The NVML traces sample the whole device roughly every 50 ms, including preparation and evaluation. Energy uses trapezoidal integration with no idle subtraction. The final column comes from `nvidia-smi` after the training process exits. [The report](STAGE1_VERDICT.json) includes each fit, both traces' hashes and the script hashes.

| Parameters | Samples | Seconds | Mean W | Wh | NVML peak MiB | Torch peak MiB | Exit bytes | Post MiB |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
{receipts}
"""
(D/'README.md').write_text(text)
Path('summary_base.md').write_text(f"""# Grouping tokens before merging them | FALSIFIED
Gate A FAIL. Grammar opener cuts 8358/13570 to 1362/13570, down 83.704235% (needed 90%). CPython PASS 63270/233462 = 0.2710077015 (limit 0.65), raw 0.9258680213.
Gate B FAIL on grammar and CPython at both sizes. Paired two-sided p < 0.01 and gains of 0.030 / 0.015 BPB required against all five controls.
Total bits per original byte, mean ± sample SD for seeds 17, 29, 43, 71, 101. Models have 171,136 and 1,514,656 parameters.
{means}

Full grammar macro + fiber (small, large) is {breakdown(cases[0])} and {breakdown(cases[2])}. Full and reversible maps coincide.
Full CPython macro + fiber is {breakdown(cases[1])} and {breakdown(cases[3])}. Local costs exceed the savings vs Layer 1.
The fiber column includes the common 64-bit length and four CPython escape bytes. Shared models and dictionaries assumed. No weights saved.
RTX 3080 Laptop GPU, guarded separately at each budget. Verified 120 fits, 20 paired tests, both traces and 627 exact checks in three modes with six planted faults caught.
| Parameters | Samples | Seconds | Mean W | Wh | NVML peak MiB | Torch peak MiB | Exit bytes | Post MiB |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
{receipts}
""")
