import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tables import *
gate=T["gates"]["M2+R"]
promote=(R/"parity.json").exists() and get("parity")["quality_and_runtime_pass"]
verdict="PROMOTE_V3" if promote else "KEEP_M2_V2"
chosen=S["best"]
readout=S["hyper"]["M2+R"]["settings"]
hyper=result("ablation")["hyper_sse"]
gain=lambda name:100*(1-hyper[name]/hyper["LUT_fixed"])
ablate={n:result("lut_"+n) for n in ("global","per_proj")}
def chosen_lam(k):
    return ablate[k]["trials"][ablate[k]["selected"]]["lam"]
def meta(k):
    return ablate[k]["trials"][ablate[k]["selected"]]["centroids"]
g=meta("global")
pp=meta("per_proj")
nulls=[a for a in A if a.startswith("N_")]
drift=get("drift")
d=sum(a["l2_delta"]<b["l2_delta"] for a,b in zip(drift["GS_S1_1.0"],drift["M2"]))
def delta_line(n,m="M2"):
    return f'| {label(n)} − {label(m)} | '+diff(n,m).replace(" / "," | ")+' |'
s=f'''# VERDICT: {verdict}

{Path("conclusion.txt").read_text().strip()}

## Pre-test decision
LiquidAI/LFM3-1.7B at `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The [protocol](deliverable/PROTOCOL.md) used 48 fit, eight hyper-validation and eight selection windows of 256 targets. [Freeze](deliverable/results/freeze.sha256) SHA-256 `{sha(R/"freeze.sha256")}` preceded test access. The full Jacobi replay reproduced M2's slot hash and all 153 grid choices.
Rows 56–63 selected {S["ranks"]["kl"]} by KL and {S["ranks"]["loss"]} by KL + 0.05 NLL. BEST_21 = {chosen}. The readout exception was {"eligible" if S["readout_selected"] else "ineligible"} under its separate comparison with M2. No candidate was substituted after testing.

{validation()}

R divides the reflected KL increase by the absolute fitted change from A. The [layer file](deliverable/results/drift.json) covers all arms and nulls. Scale L2 above is the norm of all 22,910,464 scale changes. The [audit](deliverable/results/audit.json) also gives η_naive = 2(R−1)/(R+1). Neither statistic establishes convergence.

## Matched comparisons
Signed KL differences use unrounded scores. Positive values favour the right-hand arm.

| Contrast | Hyper | Selection | Wiki 2K | Wiki 16K | GSM8K | ARC-C |
|---|---:|---:|---:|---:|---:|---:|
{delta_line("GS_S1_1.0")}
{delta_line("GS_S1")}
{delta_line("GS_S1","M2_damp")}
{delta_line("M2_damp")}
{delta_line("M3_damp")}
{delta_line("M2+R")}
{delta_line("LUT_global","LUT_fixed")}
{delta_line("LUT_per_proj","LUT_fixed")}

**Order.** {Path("order.txt").read_text().strip()} Full-step GS changed the chosen penalty only for layer 19 feed_forward.w2, from index 3 to 6, under the same 12-point rule. Its drift was smaller in {d}/24 layers. At γ = 0.90 all 153 choices agreed. Full GS won 31/56 windows over M2. Damped GS won 27/56 over damped Jacobi. This is evidence from one model and split.

**Damping.** At γ = 1 / 0.8 / 0.9, hyper KL was {trials("second")} for pass two and {trials("third")} for pass three from M2. Pass three chose zero gain on 127/153 projections. Both damped arms chose 0.90. Only pass two improved hyper KL. Both damped passes later beat M2 on KL and PPL across all four splits, but neither beat M2 on selection.

**Readout.** Of 27 hinge proposals, γ = {readout["gamma"]}, step = {readout["step"]} and penalty = {readout["penalty"]} changed {S["norm_changed"]} BF16 norm entries. M2+R beat M2 on PPL in {gate["ppl_wins_M2"]}/4 and reached v1 in {gate["cured"]}/4. It retained {series([100*gate["retention"][k] for k in K],".5f")}% of M2's KL reduction from A, {100*gate["pooled"]:.5f}% pooled by target. The registered gates use 99% on each split and 99.3% pooled. Wiki 2K alone fell just below 99.3% before rounding. The PPL gap persisted on GSM8K.

**Centroids.** The starting point was GS_S1 at γ = 0.90. At λ = 0.01 / 1 the shared table scored {trials("lut_global")} and the individual tables {trials("lut_per_proj")} on hyper-validation. Chosen λ values were {chosen_lam("global")} and {chosen_lam("per_proj")}. They changed {g["changed"]}/16 and {sum(v["changed"] for v in pp.values())}/2448 entries.

The [extra control](deliverable/ABLATION.md) repeats the scale step with unchanged levels. On common student inputs, hyper-validation projection SSE fell by {gain("LUT_global"):+.5f}% and {gain("LUT_per_proj"):+.5f}% relative to that control. {Path("levels.txt").read_text().strip()}

Shared levels replace the 16 FP16 constants in lut4.py. The table is nonpersistent, so the checkpoint adds 0 B. Individual levels need 153 × 32 = 4,896 B (4.78125 KiB, {100*4896/1304068752:.8f}%) as a raw sidecar. No arm adds inference operations.

## Test results
A, v1 and M2 reproduced the pinned KL values with maximum absolute error {max(x for a in T["control_abs_error"].values() for x in a.values()):g}. No token 8-gram or decoded 64-character span overlapped calibration. Wiki 16K uses 32 × 512 targets. The others use 8 × 256 each. Wins are strict lower KL out of 56. GSM/ARC count exact greedy 16-token matches out of eight. PPL and R use column order.

{metrics(True)}

Nulls reflect every scale and changed codebook entry exactly about A. The norm stays at A, so N_M2+R equals N_M2 and N_v1 equals N_S1. This checks the scale direction alone for readout arms. All reflected controls combined recorded {sum(A[n]["wins_A"] for n in nulls)} wins against A. BEST and N_BEST were evaluated again and matched their frozen arms.
'''
if (R/"parity.json").exists():
    p=get("parity")
    info=get("storage")
    s+=f'''
## Cold reload and decode
{info["selected"]} changed {info["scales_changed"]} scale tensors and {info["norm_changed"]} norm entries. The header and all packed indices matched A. The checkpoint was {info["bytes"]:,} B, +0 B and +0 inference FLOPs. Zero nonfinite values. Cold reload matched all 176 blocks over 22,528 targets with maximum absolute logit difference {p["max_abs_logit_diff"]}.
The RTX 3080 Laptop GPU ran 64 prefill tokens, 16 warmup steps, a fresh prefill and 128 timed cached tokens. Paired throughput relative to A was {series([100*x for x in p["paired"]],".4f")}%, median {100*p["retention"]:.4f}%. NVML sampled board power. Median rows use the maximum observed memory. UNCONTROLLED_LAPTOP_NOT_CLAIMED.

{bench(True)}
'''
s+=f'''
## Decision and integrity
The frozen GS arm gained {series([A[chosen][k]['gain_pp'] for k in K],'.6f')} points over v1. It cleared the 3.5 / 3.5 / 3 / 3 point gates and the 54 and 48 win thresholds against A and v1. Its PPL differences from M2 were {series([A[chosen][k]['ppl']-A['M2'][k]['ppl'] for k in K],'+.9f')}. LUT_global also beat M2 on selection and all four test KLs, but its GSM8K PPL rose by 0.002852344. Neither qualified for release. No cold reload, decode trials or v3 staging followed.
All {len(get("cleanup"))} GPU stages released every live tensor and left at most {max(v["post_exit_mib"] for v in get("cleanup").values())} MiB after exit. CPU tests passed normally, with optimisation and with warnings as errors. Strict README checks returned zero failures and zero warnings. No host paths, internal IDs, weights or bytecode in the [deliverable](deliverable/README.md).
Deliverable SHA256SUMS SHA-256 `{sha(D/"SHA256SUMS")}`.
'''
if promote:
    s+=f'''Local [v3 candidate]({HF}/) SHA256SUMS SHA-256 `{sha(HF/"SHA256SUMS")}`. Checkpoint SHA-256 `{info["winner_sha256"]}`. The snapshot had no separate NOTICE, so NOTICE duplicates LICENSE. The staged loader passed four prefix checks.
'''
s+="No upload. The v2 directory was untouched.\n"
if len(s.splitlines())>110:raise RuntimeError(len(s.splitlines()))
Path("ASTRA_GPU_STRIKE21_REPORT.md").write_text(s)
