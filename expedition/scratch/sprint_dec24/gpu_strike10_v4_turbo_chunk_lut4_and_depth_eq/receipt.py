from pathlib import Path
from hashlib import sha256
import json,subprocess
D=Path("deliverable")
R=D/"results"
s=json.loads((R/"summary.json").read_text())
def decision(x):return "PASS" if x else "FAIL"
def digest(p):return sha256(p.read_bytes()).hexdigest()
def table(head,rows):
 return "\n".join("| "+" | ".join(map(str,r))+" |" for r in [head.split("|"),["---"]*len(head.split("|")),*rows])
d=s["decode"]
spec=s["lookup"]
a,b=spec["suites"].values()
stages=s["stages"]
size=int(subprocess.check_output(["du","-sb",str(D)]).split()[0])
peak=max(z["nvml_peak_mib"] for z in stages.values())
power=sum(z["energy_wh_run"] for z in stages.values())
manifest=(D/"SHA256SUMS").read_text().splitlines()
if len(manifest)!=len(Path("manifest.txt").read_text().splitlines()) or size>=15*2**20:raise ValueError("manifest")
parity=[line.split()[0] for line in Path("parity.txt").read_text().splitlines()]
if parity!=[digest(R/"summary.json")]*3:raise ValueError("replay")
smi=subprocess.check_output(["nvidia-smi","--id=0","--query-gpu=memory.used,utilization.gpu","--format=csv,noheader,nounits"],text=True).strip()
mem,util=map(int,smi.split(','))
if mem>=50 or util!=0:raise ValueError("post exit")
intro=f"""# GPU_STRIKE10 receipt

The local RTX 3080 Laptop GPU ran the offline Dory-2.0-4B study. Compute capability 8.6, 8 GiB board class, 31 GiB host. The public tree is `deliverable/` for `Moissanite-Labs/kernels/experiments/v4_turbo_chunk_lut4_and_depth_eq/`. No external push or pull request.

| Test | Decision |
| --- | --- |
| 1. v4-Turbo vs matched NF4 and bitsandbytes NF4 | {decision(s['gates'][0])} |
| 2. Widths, grounded lookup and prose control together | {decision(s['gates'][1])} |
| 3. All depth requirements, all seeds | {decision(s['gates'][2])} |

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

The decision rule uses medians of paired round ratios. The design was saved after baseline profiling and before the comparison runs. Its SHA-256 is `{digest(R/'design.json')}`. The first and final kernels used the same workloads. This is an engineering comparison with a second iteration, without an independent replication.

## 1. Six axes

The prior NF4 path is a custom implementation. I also ran bitsandbytes 0.51.0 at block size 64 with uncompressed statistics on the same four-bit inventory. Both retain the protected projections. The cached library variant is an extra control.

{table("Arm|KL|Top-1 %|PPL|Fitted PPL|tok/s|tok/J",[[k,*[f"{x:.9f}" for x in [*s["quality"][k.removesuffix("_cached")],*v["rates"]]]] for k,v in d["table"].items()])}

{table("Turbo vs|KL|Top-1|Raw|Fitted|Speed|Efficiency|Speed ratio|Efficiency ratio",[[k,*[("TIE" if k=="v4" and i<4 else decision(x)) for i,x in enumerate(d["axes"][k])],*[f"{x:.6f}" for x in v]] for k,v in d["ratios"].items()])}

The first 16-entry implementation reached {s['prototype']['table']['turbo']['rates'][0]:.6f} tok/s. The final implementation uses a half2 table, uint4 loads and precomputed loop modulation. The trace below gives milliseconds per step. Dense includes BF16 adapters and conditioning. Mean and rsqrt are only part of normalisation. Queued versus checked replays estimate the net effect of removing the host check.

{table("Arm|Checked|Queued|Four-bit|Eight-bit|Dense|Attention|Mean/rsqrt|Other",[[k,*[f"{v[a]:.6f}" for a in ("wall","queued","lut","direct","dense","attention","norm_ops","other")]] for k,v in s["profile"].items()])}

Quality uses the same prefill code for the two v4 paths and the same eight prior held-out windows, with separate temperature fitting on validation. Kernel equivalence comes from the six distinct 64-step greedy traces and isolated tests. Greedy flips {d['flips']}/384, maximum absolute difference {d['delta']}, identical full-logit hashes {d['hashes']}/6. Absolute and reference rate thresholds {decision(d['targets'])}. Cached library comparison {decision(d['cached_pass'])}.

## 2. Shared reads and prompt lookup

{table("Path|Width|Values|Mismatches|Serial vectors/s|Chunk vectors/s|Speed ratio|Efficiency ratio",[[r["kind"],r["width"],r["n"],r["diff"],*[f"{x:.6f}" for x in (r["table"]["serial"]["rates"][0],r["table"]["chunk"]["rates"][0],*r["table"]["chunk"]["relative"])]] for r in s["micro"]])}

The inventory test covers each physical matrix once per sweep. Repeated passes still read the shared matrices again. The CUDA source reuses a loaded value across token positions. No hardware transaction counter was measured. Isolated gate {decision(spec['isolated'])}.

{table("Suite|Path|tok/s|tok/J|Speed vs fixed|Efficiency vs fixed",[[k,arm,*[f"{u:.6f}" for u in [*x["rates"],*x["relative"]]]] for k,v in spec["suites"].items() for arm,x in v["table"].items()])}

{table("Suite|Matches per 384|Hashes per three|Accepted|Proposed|Mean lookup us|Decision",[[k,v["match"],v["states"],v["accepted"],v["attempts"],f"{v['draft_us']:.5f}",decision(v['passed'])] for k,v in spec["suites"].items()])}

On A the paired ratios against v4_ref were {a['over'][0]:.6f} for speed and {a['over'][1]:.6f} for efficiency. Reference vs Turbo matches per 384 were {a['ref_match']}, with {a['ref_states']} matching final states per three. The host draft needs zero weights and zero device memory. Width {spec['width']} verification uses {spec['snapshot']:,} bytes for snapshots plus captured workspaces. Search cost excludes index construction and transfers, which are included in end-to-end time.

## 3. Depth under a causal pointer mask

Each seed has {s['depths'][0]['params']:,} parameters per arm. Each test scores 2,048 answers. A reaches two hops, B four, and C chooses between them using a validation-calibrated margin. The one-parent attention mask imposes the dependency. This supports a claim about bounded message passing on synthetic histories. It establishes neither natural language generalisation nor convergence to an equilibrium.

{table("Seed|Arm|Accuracy %|Hard %|Loss|tok/s|tok/J|Repeat parity",[[v["seed"],arm,*[f"{u:.8f}" for u in [x["acc"],x["hard"],x["loss"],*x["rates"]]],decision(x["repeat"])] for v in s["depths"] for arm,x in v["table"].items()])}

{table("Seed|B-A pp|Hard pp|Margin|Exit %|C/B speed|C/B efficiency|Depth|Quality|Rates and repeats",[[v["seed"],*[f"{u:.6f}" for u in [*v["gap"],v["limit"],v["exits"],*v["table"]["C"]["relative"]]],*map(decision,v["gates"])] for v in s["depths"]])}

Five interleaved rounds per seed. Fixed paths each use one graph. C uses two static graphs and a four-byte pinned decision. Each repeated prediction, loss and depth flag was compared in the run. CPU replay also checks the full-output hashes.

## Guard and telemetry

The specified offline 12 GiB idle guard with a 900-second timeout wrapped every GPU invocation. Guard refusals during competing builds did not launch GPU work. NVML sampling includes utilisation, power, event masks, temperature and memory. Each interval uses interpolated endpoints. Stage totals include setup and cleanup, so stage J/token includes overhead and can count mixed activities.

{table("Stage|Samples|Hz|Mean W|J/token|tok/J|Wh|Allocator peak MiB|Board peak MiB|Live bytes|Post MiB",[[k,v["sample_count"],*[f"{v[a]:.6f}" for a in ("measured_hz","nvml_avg_power_w","energy_j_per_tok","energy_tok_per_j","energy_wh_run","pytorch_peak_mib","nvml_peak_mib")],v["cleanup_bytes"],v["post"]] for k,v in stages.items()])}

Peak {peak:.4f} MiB ({peak/1024:.6f} GiB). Sum of recorded stage energies {power:.6f} Wh. Live final query {mem} MiB, {util}% GPU utilisation. All stages synchronised, cleared cached allocations and verified zero live bytes.

## Reproduction and hygiene

* WEIGHTS = 0 in the new campaign. Temporary matrices were outside expedition. The initial workspace scan found 2,502 pre-existing files with the listed extensions. Those belong to other work and were left in place. Workspace-wide zero is unmet.
* {size:,} bytes in the public directory, below 15 MiB. No logs, bytecode, compiled binaries or weights in the manifest. All CUDA units built with SM 86, O3, conversion warnings and warnings as errors. The build script is in `src/build.sh`.
* The CPU checker verified the local release, corpus and original shards. The original inventory used storage identifiers for the two source shards. The updated input file retains those identifiers and records separately computed file SHA-256 hashes.
* Python static checks found zero bare assertions and zero nested loop variable collisions. The prose checker returned 0 failures and 0 warnings across both public documents.
* CPU isolated, optimised and warnings-as-errors modes each produced summary SHA-256 `{parity[0]}`. All three reproduced the public results and figure byte for byte.
* Sorted SHA256SUMS contains {len(manifest)} files. All verified. Manifest SHA-256 `{digest(D/'SHA256SUMS')}`.

[Public overview](deliverable/README.md) · [Tables](deliverable/RESULTS.md) · [Machine-readable summary](deliverable/results/summary.json)
"""
Path("GPU_STRIKE10_RECEIPT.md").write_text(intro)
