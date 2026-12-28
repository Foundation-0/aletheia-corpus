"""Write the local receipt only after the release gates have completed."""
from pathlib import Path
import hashlib
import json
import sys

base=Path(__file__).resolve().parent
root=base/"deliverable"
sys.path.insert(0,str(root/"src"))
from report import read, report

checks=json.loads((base/"checks.json").read_text())
summary=read("summary")
page,parts=report(summary)
if (root/"RESULTS.md").read_text()!=page or checks["plain"]["manifest"]!=hashlib.sha256((root/"SHA256SUMS").read_bytes()).hexdigest():
    raise ValueError("regenerate checks")
if (base/"cache.name").read_text().strip() and Path((base/"cache.name").read_text().strip()).exists():
    raise ValueError("transient cache remains")
live=(base/"teardown.txt").read_text().strip()
mem,util=map(int,live.split(","))
if not 0<=mem<50 or util!=0:
    raise ValueError(live)
stages=summary["stages"]
gap_stage=max(stages,key=lambda k:stages[k]['max_sample_gap_s'])
timed=sum(t["windows"] for t in stages.values())
peak=max(stages,key=lambda k:stages[k]["nvml_peak_mib"])
pt=max(t["pytorch_peak_mib"] for t in stages.values())
old=summary["diagnostic"]
spec=summary["speculation"]
quant=summary["quality"]
vals=quant['values']
dev=quant['dev']
lang=summary["language"]
rates=quant["paired"]["chosen"]["ratios"]
ss=spec["24"]["fresh"]
bytecount=checks["size"]
cols=read("columns-timing")
if checks["apros"].count("PASS")<2 or "0 failure(s), 0 warning(s)" not in checks["apros"]:raise ValueError("prose")
if summary["gates"]!=[False]*3:raise ValueError("gate interpretation")
receipt=f"""# GPU_STRIKE9 receipt

All three strict gates failed. **SphereMap v5.1 is a no-go. Keep v4.** No upload, pull request or release change was made.

PID 2061897 had already exited on inspection. The ssclv-36 log ended at `post-exit 2 MiB` and the live board was at 2 MiB and 0% utilisation. The original sweep still required width 8 at both depths. I ran ssclv-28 and ssclv-38 and added the missing isolated BF16 timing control. I did not repeat training, calibration or the final quality evaluation.

The initial read-only board query ran directly after checking the PID. All three added benchmark stages and the final live query used the host guard, idle check, 12 GiB host minimum, offline mode and expandable segments. The guard deferred admission while another host job was active.

## 1. Delta-pass and skip-tail SSCLV

**Independence PASS.** With the next input fixed, zeroing 5,474,304 later history elements at depth two and 2,737,152 at depth three changed neither early states nor their caches. Both maximum absolute differences were 0.0. This is a measured intervention on one continuation per depth.

**Parity PASS. Speed and efficiency FAIL. Gate 1A FAIL.** All {parts["total_tokens"]:,} emitted positions matched across six settings, two prompt sets and three repeats. All 108 final cache hashes matched. The standard fixed controls also matched the previous tokens and hashes in 54/54 cases. Each draft head occupied {spec["24"]["head_bytes"]:,} bytes ({spec["24"]["head_bytes"]/2**20:.5f} MiB).

Settings 24, 34, 26, 36, 28 and 38 all passed parity and failed both rate thresholds. The digits give depth d and block width W. The head proposes W minus one tokens and the last position can supply a bonus. Each row gives the minimum match count in a 384-token round and all nine final hashes. The rates are medians of three rounds, pooling 128 tokens per prompt over three prompts. Ratios are medians of paired ratios. The limits were 1.15× for both rates on both sets, with a 1.25× stretch target.

{parts["decode"]}

Setting 24 gave the best paired ratios. On fresh prompts, {ss['accepted']} of {3*ss['cycles']} proposals survived. At the measured block time, {ss['need']:.4f} committed tokens per block would have reached the speed target. The decoder managed {ss['committed']:.4f}. Full assumes every proposal succeeds and excludes the fixed remainder. That estimate depends on the measured timing.

{parts["costs"]}

The fixed graph had {spec['24']['kernels']['fixed']:,} kernel nodes and {spec['24']['bytes']['fixed']:,} logical weight bytes per token. Proposal runs W minus one times, then the last input, verification and commit each run once. The node counts exclude copies and host operations. Weight bytes count uses of the matrices, scales, embedding row and head. No hardware counter measured physical DRAM traffic.

{parts["nodes"]}

### BF16 kernel

**Parity PASS.** {parts["projection"]} The comparisons cover widths 4, 6 and 8 in `chunk_gemv_bf16.cu`. The timing control also matched the native output bit for bit at each width.

{parts["timing"]}

Times are milliseconds per traversal of {cols["maps"]} projections ({cols["weight_bytes"]:,} weight bytes). Both graphs used the same inputs, {cols["warmups"]} warmups and five paired rounds of {cols["repeats"]} replays. The serial graph calls the original library once per vector. This measures the isolated projections, separate from acceptance and end-to-end decode.

## 2. SphereMap v5.1

**Gate 2 FAIL. No strict four-way dominance.** The selected uniform recipe used α = 0.75 with a 1% RMS floor and α = 0.375 in the output layers. Validation tested 32 grid points across uniform and surprise-weighted diagonal second moments plus two gentler output variants. The weighting is a diagonal approximation. No full Fisher matrix was fitted.

The earlier 4B run selected α = 0.25, despite the prompt's 0.75 reference. Its repeated raw PPL moved from {old["ppl"][0]:.6f} to {old["ppl"][1]:.6f}. The hardest 21 v4 targets contributed {old["v4"][0]:+.9f} nats per token and the remaining 2,027 contributed {old["v4"][1]:+.9f}. The [layer table](deliverable/RESULTS.md#single-layer-restorations) reports all 52 interventions.

Raw and fitted validation PPL fell from {dev["v4"][0]:.6f} and {dev["v4"][1]:.6f} to {dev["chosen"][0]:.6f} and {dev["chosen"][1]:.6f}. The frozen recipe then ran once on 2,048 fresh tokens in eight windows at offset 180224. Six paired 64-token generation rounds used the same decoder as v4.

{parts["quant"]}

KL and Top-1 PASS against both. Raw PPL FAIL against v4 and PASS against NF4. Fitted PPL FAIL against both. The window wins in that order were {quant["windows"]["v4"]} against v4 and {quant["windows"]["nf"]} against NF4. Speed and efficiency FAIL at {100*rates[0]:.6f}% and {100*rates[1]:.6f}% of matched v4, versus 99.5% each. The margins around this cutoff are small.

Against the original loader the ratios were {quant["native"][0]:.7f}× and {quant["native"][1]:.7f}×. The matched comparison above determines the decision.

## 3. Causal WikiText-2 and batch-one dispatch

**Gate 3 FAIL.** All three seeds passed both 1.20× rate thresholds and beat fixed four-pass B on PPL. None beat dedicated two-pass A on PPL. A had lower test PPL and higher rates than every adaptive point. The [plot](deliverable/results/pareto.svg) shows all four thresholds.

Each arm trained for one epoch on 3,156,096 targets with 16,914,432 parameters and causal 128-token blocks. Full test PPL covers 376,576 predictions. The adaptive loss used weights 0.35 and 0.65 plus 0.1 times the squared last update. Validation selected C80 for each seed. The margin thresholds for C25, C50, C65 and C80 were 1.3125, 0.625, 0.375 and 0.1875.

The C++/CUDA dispatcher used two static graphs with a four-byte pinned flag. Fixed arms used a single graph. Each paired round scored 2,048 rolling histories, one query at a time with 128 preceding tokens. The five rounds include input and output copies, polling and any second graph. All speed and energy ratios use B.

{parts["language"]}

{parts["flips"]}

Early and Switches count early exits and changes of depth between successive queries. The A and B columns count different first predictions against each separately trained control. Flips counts changed predictions where C80 exited at two passes and C25 continued to four. Compared counts those queries. C has no recorded four-pass prediction where all policies exited early.

All 288 direct-versus-graph warmup checks passed. The five timed repetitions produced identical recorded decisions, predictions and losses. No repeat flips were observed.

## Board telemetry and teardown

{parts["disclaimer"]}

{parts["telemetry"]}

The board was an RTX 3080 Laptop GPU (SM 86, 8 GiB). Peak board memory occurred in {peak}. Peak tensor allocation was {pt:.6f} MiB. The 5.8 GiB limit passed. The longest polling gap occurred in {gap_stage}. The CPU replay integrated the 100 Hz traces over {timed} timed intervals and all stage intervals. Stage work units differ, so only paired time windows support the inference comparisons.

{parts["stage_table"]}

Both public documents and all {len(stages)} stage metadata files carry the same uncontrolled-laptop board-only disclaimer. Public metadata uses a generic board label. The recorded numeric samples are unchanged. Live teardown returned {mem} MiB and {util}% GPU utilisation.

## Packaging and verification

**WEIGHTS=0 for this run and the deliverable.** I removed the run's temporary packed matrices and draft heads from its external cache. The three large language archives contained per-token losses and confidence margins. Their {18925649+18917874+18921292:,} compressed bytes were replaced by exact integer loss sums, counts and margin groups. The compact sums matched the original CPU arithmetic exactly. The largest PPL difference from the GPU reduction was 7.11e-14. All original language summary values and the SVG matched before removal.

**Repository-wide exception.** Other work in expedition already contains model weights, including `scratch/sprint_dec24/hermitian_weft_s1/cloud_out/candidate.pt`. I left unrelated checkpoints and test fixtures unchanged. A repository-wide zero-weight claim would be false.

The package contains {bytecount:,} bytes ({bytecount/2**20:.3f} MiB). The Python source scan found no bare assertions, nested loop variable reuse or prohibited calls. All four CUDA units compiled for SM 86 under C++17 with optimisation and host warnings `-Wall -Wextra -Werror -Wconversion`. Device warnings were fatal. There are no separate C++ files, conditional graph nodes, build caches, binaries or logs in the package.

The strict prose gate with duplicate checking passed both public files (apros 0/0). The sorted manifest verified {checks["count"]}/{checks["count"]} entries. No logs appear in the manifest. The standard and silent checksum commands exited 0.

| CPU mode | Summary SHA-256 |
| --- | --- |
| `-I -B` | `{checks["plain"]["report.py"]}` |
| `-I -O -B` | `{checks["optimized"]["report.py"]}` |
| `-I -B -W error` | `{checks["warnings"]["report.py"]}` |

All modes ran with bytecode writes disabled. Report generation, verification and the replay script passed. The three modes produced byte-identical summaries, results pages and figures.

| Artifact | SHA-256 |
| --- | --- |
| `reproduce_cpu.sh` | `{checks["script"]}` |
| Replay stdout | `{checks["cpu"]}` |
| `RESULTS.md` | `{checks["plain"]["page"]}` |
| `results/pareto.svg` | `{checks["plain"]["plot"]}` |
| `SHA256SUMS` | `{checks["plain"]["manifest"]}` |
"""
(base/"GPU_STRIKE9_RECEIPT.md").write_text(receipt)
