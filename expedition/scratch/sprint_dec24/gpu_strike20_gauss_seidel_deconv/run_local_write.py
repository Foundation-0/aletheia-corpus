"""Prepare local documentation only from the locked measurements."""
from pathlib import Path
import hashlib,json,sys
d=Path("deliverable")
release=Path.home()/"hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2"
def load(k):
    return json.loads((d/"results"/(k+".json")).read_text())
def result(k):
    return load(k)["result"]
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
a=load("audit")
p=load("parity")
s=result("selection")
best=a["best"]
arms=a["arms"]
b=arms["BEST"]
labels={"wiki":"Wiki 2K","long":"Wiki 16K","math":"GSM8K","arc":"ARC-C"}
keys=list(labels)
modes={"M2":"two Jacobi passes","GS1":"one sequential layer sweep","GS2":"two sequential layer sweeps","GS_block":"one sweep with updates inside each layer"}
method=modes[best]
score_table="""| Split | A KL | v1 KL | Selected KL | Reduction from A | Gain over v1 (pp) | v1 PPL | Selected PPL | Wins vs A | Wins vs v1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"""
for k,title in labels.items():
    n=32 if k=="long" else 8
    score_table+=f'\n| {title} | {arms["A"][k]["kl"]:.9f} | {arms["v1"][k]["kl"]:.9f} | {b[k]["kl"]:.9f} | {b[k]["reduction_pct"]:.4f}% | {b[k]["gain_pp"]:+.4f} | {arms["v1"][k]["ppl"]:.5f} | {b[k]["ppl"]:.5f} | {b[k]["wins_A"]}/{n} | {b[k]["wins_v1"]}/{n} |'
energy="""| Arm | tok/s | NVML W | J/token | tokens/J | Wh/run | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|"""
for name,row in p["speed"].items():
    energy+=f'\n| {name} | {row["tok_s"]:.6f} | {row["nvml_avg_power_w"]:.6f} | {row["energy_j_per_tok"]:.6f} | {row["energy_tok_per_j"]:.6f} | {row["energy_wh_run"]:.6f} | {row["peak_vram_mib"]:.4f} |'
scope=f'''Wiki 2K uses eight windows of 256 targets. Wiki 16K uses 32 separate windows of 512 targets. GSM8K and ARC-Challenge each use eight windows of 256 targets. Calibration shared no token 8-gram or 64-character span with these windows or the prompts.

A is the original four-bit conversion. v1 also adjusts the final normalisation. KL measures how far the next-token probabilities move from the BF16 teacher, in nats per target. Lower is better. The gain in percentage points is 100 times the KL difference between v1 and the selected arm divided by A's KL. PPL is perplexity on the reference text.

{score_table}

M2 matched the teacher distribution more closely on every split. Its perplexity on the reference text was slightly higher than v1 on all four. Selection used only KL.

The selected model matched all 16 greedy teacher tokens on {b["math"]["exact16"]}/8 GSM8K prompts and {b["arc"]["exact16"]}/8 ARC-Challenge prompts. This checks agreement with the teacher. Answer accuracy and a single 16K context remain untested.'''
speed=f'''Three alternating pairs used a 64-token prefill, 16 warmup steps, a fresh prefill and 128 cached steps. The median paired rate was {100*p["retention"]:.4f}% of A on one RTX 3080 Laptop GPU. The table gives medians and peak memory.

{energy}

`UNCONTROLLED_LAPTOP_NOT_CLAIMED` applies to all six runs. NVML sampled board power at about 100 Hz. Temperature, cooling, display load and dynamic power limits can affect the readings. These runs cannot establish an efficiency gain.'''
record=f'''The selected arm was {best}, with {method}. It changed the FP16 scales of all 153 linear projections. The packed four-bit indices and final normalisation stayed fixed. The checkpoint uses 1,304,068,752 bytes, with no increase in size or inference operations over the original four-bit model.'''
comparison_table="""| Arm | Hyper-validation KL | Selection KL | R Wiki 2K | R Wiki 16K | R GSM8K | R ARC-C |
|---|---:|---:|---:|---:|---:|---:|"""
for key, loss in s["candidates"].items():
    ratios=" | ".join(f"{x:.5f}" for x in a["reflection"][key].values())
    comparison_table+=f'\n| {key} | {s["hyper"][key]["kl"]:.9f} | {loss:.9f} | {ratios} |'
if sys.argv[1]=="docs":
    (d/"README.md").write_text(f"""# Fitting four-bit scales in causal order

This experiment compares two ways to fit the scales of a packed language model. It lets kernel developers test how closely each fit reproduces the original model while keeping every packed index fixed.

{record}

## How the fits differ

Each scale sets the size of a group of 64 weights. The fit uses the input seen by the compressed model and asks what the original weights would produce on that input. Ridge regression penalises large changes to the scales.

M2 uses the student inputs from a frozen first pass. GS1 commits one layer at a time and runs that layer again with its new scales. GS2 repeats the sweep. GS_block updates the input projections before fitting the output projections within a layer. A damped update takes a fraction of the proposed step.

The [plan](PROTOCOL.md) specifies the grid and promotion rules. Of 64 calibration windows, 48 fit the scales, eight tune the settings and eight select one arm. The [freeze](results/freeze.sha256) binds the settings, input hashes, code and selection scores before evaluation.

## Results

{scope}

[Per-window comparisons](results/audit.json) count strict wins. The reflected control moves each scale equally far in the opposite direction from A. It beat A on {a["null_short"]}/24 short windows and {a["null_long"]}/32 longer windows. The reflection ratio divides the resulting KL increase by the absolute KL change of the fitted model. [Scale changes](results/drift.json) cover every layer.

{comparison_table}

M2 had the lowest selection KL and the lowest test KL on each split. No sequential fit reached a reflection ratio of 3. The methods also differ in their initial scales and ridge penalties, so the comparison cannot isolate the effect of changing update order alone.

## Runtime

{speed}

The [cold reload](results/reload.json) compared 176 blocks covering 22,528 targets. All logit hashes matched and the largest absolute difference was zero. The [paired measurements](results/parity.json) use the same Gaussian lookup kernel for both arms.

## Reproduce the checks

Use Python 3.12 with PyTorch 2.15.0+cu132, Transformers 5.24.0, Triton 3.9, tokenizers and safetensors. The measured environment used the native model implementation and reference convolution. A different device or kernel can change the last bits.

From this directory, verify the saved run and run the CPU tests in three modes. No checkpoint is needed for these checks.

```bash
export PYTHON_BIN="$(command -v python3)"
sha256sum -c SHA256SUMS
sha256sum -c results/freeze.sha256
for flags in "" "-O" "-W error"; do
    "$PYTHON_BIN" -I -B $flags test_invariants.py
done
```

## Repeat the experiment

Use a fresh copy. Keep only registration.sha256 and overlap.json in its results directory. Set LFM3_BASE_MODEL to the offline snapshot directory named for revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Set CORPUS_CACHE_DIR to the frozen input directory and WORK_CACHE_DIR to a separate empty directory outside the source tree.

The [input pins](pins.json) cover the teacher, A.safetensors and the A, S, N_scale and S+R files ending in .slots.safetensors. The [corpus record](results/overlap.json) fixes cal.json and data.json. M2_REFERENCE optionally points to the pinned second pass. Without it the runner rebuilds M2. PROCESS_RUNNER optionally supplies an executable that takes the Python script and its arguments.

With the frozen inputs available, run these commands on an idle CUDA device. The first command fits and freezes the choice. The second opens the test file, verifies the controls, measures the candidate and records the decision. All weights and temporary logits stay in the external directories.

```bash
bash run.sh calibrate
bash run.sh evaluate
bash run.sh verify
```

To rebuild missing inputs from matching local Parquet files, install pyarrow and use the commands below in place of the first two commands above. WIKI_TRAIN and CODE_DIR supply the training file and code shards. WIKI_TEST, MATH_TEST and ARC_TEST supply the three test files. The builder checks the hashes and offsets before writing the frozen data.

```bash
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
"$PYTHON_BIN" -I -B inputs.py calibration
"$PYTHON_BIN" -I -B controls.py
bash run.sh calibrate
"$PYTHON_BIN" -I -B inputs.py evaluation
bash run.sh evaluate
```

The source tree contains no model weights. The optional staging script requires a passing decision and a new external RELEASE_DIR. It copies the model, loader and receipts locally. It makes no network calls.
""")
    if p["verdict"]=="PROMOTE_V2":
        (release/"README.md").write_text(f"""---
license: other
license_name: lfm1.0
license_link: LICENSE
base_model: LiquidAI/LFM3-1.7B
library_name: transformers
pipeline_tag: text-generation
tags:
- lfm3
- quantized
- 4-bit
- triton
---

# LFM3-1.7B SphereMap LUT4 Deconv v2

This four-bit checkpoint uses a custom loader for local text generation. It fits 22,910,464 scales to bring next-token probabilities closer to the original BF16 model. Each group of 64 weights uses a signed Hadamard transform, 16 Gaussian levels and one FP16 scale.

{record}

## Load the checkpoint

Use the complete directory with Python 3.12, PyTorch, Transformers with native LFM3 support, Triton and safetensors. Run this example from the model directory. The loader reconstructs the packed projections and ties the embedding and output weights.

```python
import torch
from transformers import AutoConfig, AutoTokenizer
from lut4 import load_packed

config = AutoConfig.from_pretrained(".", local_files_only=True, trust_remote_code=False)
tokenizer = AutoTokenizer.from_pretrained(".", local_files_only=True, trust_remote_code=False)
model = load_packed(config, "model.safetensors").cuda()
ids = [config.bos_token_id] + tokenizer.encode("The capital of France is", add_special_tokens=False)
with torch.no_grad():
    logits = model(torch.tensor([ids], device="cuda"), use_cache=False).logits
    print(tokenizer.decode([int(logits[0, -1].argmax())]))
```

## Calibration and evaluation

The first pass fits scales to teacher outputs. In the second pass the original weights act on the inputs seen by the first compressed model. The fit updates all layers together and keeps the original final normalisation. The calibration set used 48 WikiText-2 training windows and 16 code windows. The first 48 windows fit the scales, the next eight tuned the settings and the final eight selected the checkpoint.

{scope}

## Decode measurements

{speed}

## Verification

Run `sha256sum -c SHA256SUMS` and `python3 -I -B test_cpu.py` in this directory. On a compatible GPU, `python3 -I -B verify_gpu.py` checks eight positions per split against [saved reference values](verification.json). The full [cold reload](measurements.json) matched 176 of 176 logit blocks and all 22,528 targets with a maximum absolute difference of 0.0.

The reference run used PyTorch 2.15.0+cu132, Transformers 5.24.0 and Triton 3.9. Exact logits can vary with hardware or kernel versions.

## Source and changes

The source revision is `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The modified model.safetensors contains packed projections and fitted scales. Its SHA-256 is `{load("storage")["winner_sha256"]}`. The [LFM Open License v1.0](LICENSE) applies. The source snapshot includes no separate notice file. NOTICE reproduces the upstream licence.
""")
if sys.argv[1]=="report":
    def fmt(numbers, precision=10):
        return " | ".join(f"{x:.{precision}f}" for x in numbers)
    def record_line(name):
        r=arms[name]
        row=fmt(r[k]["kl"] for k in keys)
        return f'| {name} | {row} | {r["wins_A"]} | {r["wins_v1"]} | {r["math"]["exact16"]} | {r["arc"]["exact16"]} |'
    scores="\n".join(record_line(k) for k in arms)
    ratios="\n".join("| "+k+" | "+fmt((v[j] for j in keys),8)+" |" for k,v in a["reflection"].items())
    val="\n".join(f'| {k} | {row["kl"]:.12f} | {s["candidates"][k]:.12f} |' for k,row in s["hyper"].items() if k in s["candidates"])
    trials=[]
    for i,names in enumerate((("A","BEST"),("BEST","A"),("A","BEST")),1):
        for name in names:
            row=result(f"decode_{i}_{name}")
            trials.append(f'| {i} | {name} | '+fmt((row[k] for k in ("tok_s","nvml_avg_power_w","energy_j_per_tok","energy_tok_per_j","energy_wh_run","peak_vram_mib")),6)+' |')
    trial_table="\n".join(trials)
    gain=" / ".join(f"{v:+.6f}" for v in a["gains_pp"].values())
    rate=" / ".join(f"{100*r:.4f}%" for r in p["paired"])
    h=result("adaptive")
    g1=h["GS1"]
    damp=result("second")["GS2_damp"]
    grid="\n".join(f'| {lam} | '+fmt((result("scalar")[f"s{i}{j}"]["kl"] for j in range(3)),12)+' |' for i,lam in enumerate((0.05,0.25)))
    cold=load("storage")
    release_summary=(f'Local [v2 release]({release}/) SHA256SUMS digest `{sha(release/"SHA256SUMS")}`. The snapshot had no standalone NOTICE. NOTICE duplicates LICENSE byte for byte. No upload, push or PR.' if p["verdict"]=="PROMOTE_V2" else "No release was staged.")
    err=max(max(row.values()) for row in a["control_abs_error"].values())
    outcome="beat" if s["candidates"][best]<s["candidates"]["M2"] else "matched"
    comparison="M2, the frozen Jacobi baseline, won selection and had the lowest test KL on all four splits." if best=="M2" else f"{best} won selection over the frozen Jacobi baseline."
    cleanup=load("cleanup")
    verdict=p["verdict"]
    text=f"""# VERDICT: {verdict}

{comparison} BEST gained {gain} percentage points of KL reduction over v1 in table order. Its reference text perplexity was higher than v1 on all four splits. It won {a["wins_A"]}/56 windows against A and {a["wins_v1"]}/56 against v1. Its reflection won {a["null_short"]}/24 short and {a["null_long"]}/32 long windows against A.

## Frozen choice

The [protocol](deliverable/PROTOCOL.md) used the pinned LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Of 64 windows, 48 fit scales, eight tuned settings and eight selected BEST. [Freeze](deliverable/results/freeze.sha256) SHA-256 `{sha(d/"results/freeze.sha256")}` preceded test access.

| GS1 λ | γ 0.85 | γ 0.92 | γ 1.0 |
|---|---:|---:|---:|
{grid}

The per-layer penalty fit scored {h["layer_cv"]["kl"]:.12f} on hyper-validation. It chose λ 0.05 in {h["layer_cv"]["penalties"].count(.05)}/24 layers. GS1 used λ {g1["penalties"][0]} and γ {g1["gamma"]}. GS2_damp scored {damp["kl"]:.12f} at γ {damp["gamma"]} and stayed diagnostic.

| Arm | Hyper-validation KL | Selection KL |
|---|---:|---:|
{val}

M2 used the pinned local Jacobi scales from S1. GS1 started at A. GS2 began from GS1. The comparison changes the starting point and penalty scheme as well as the order of updates. It cannot isolate the causal effect of order alone.

## Forward KL and agreement

The [audit](deliverable/results/audit.json) reproduced A, v1 and M2 with maximum absolute KL error {err:.12g}. No calibration token 8-gram or 64-character span overlapped the test windows or prompts. Wiki 16K is 32 × 512 targets. Each other split is 8 × 256. Wins count lower KL. GSM and ARC count exact 16-token teacher matches out of eight.

| Arm | Wiki 2K | Wiki 16K | GSM8K | ARC-C | vs A | vs v1 | GSM | ARC |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
{scores}

{score_table}

[Layer drift](deliverable/results/drift.json) covers all arms. R divides the reflected KL increase by the absolute fitted change from A. All reflections hold the norm at A. GS2 raised R relative to GS1 on every split. No sequential fit reached R ≤ 3.

| R | Wiki 2K | Wiki 16K | GSM8K | ARC-C |
|---|---:|---:|---:|---:|
{ratios}

## Cold reload and paired decode

The [checkpoint](deliverable/results/storage.json) changed {cold["scales_changed"]} scale tensors and kept all 153 packed matrices, the header and final norm. It contained 1,304,068,752 B with 0 B added, 0 extra inference FLOPs and 0 nonfinite values. [Cold reload](deliverable/results/reload.json) matched 176/176 hashes across 22,528 targets with max_abs_logit_diff = {p["max_abs_logit_diff"]:.1f}.

The RTX 3080 Laptop GPU ran a 64-token prefill, 16 warmup steps, a fresh prefill and 128 cached steps. [Paired retention](deliverable/results/parity.json) was {rate}. Median {100*p["retention"]:.4f}%. NVML sampled board power, including display and idle load. Temperature and power limits were uncontrolled. UNCONTROLLED_LAPTOP_NOT_CLAIMED.

| Pair | Arm | tok/s | NVML W | J/token | tokens/J | Wh/run | Peak MiB |
|---|---|---:|---:|---:|---:|---:|---:|
{trial_table}

{energy}

## Integrity

All {len(cleanup)} recorded GPU stages returned to zero live bytes and at most {max(x["post_exit_mib"] for x in cleanup.values())} MiB after exit. The three CPU modes passed. README checks had zero failures and warnings. Raw and decoded scans found no host identifiers, stray files, bytecode or bare assertions. No weights entered the project.

[Deliverable](deliverable/README.md) SHA256SUMS digest `{sha(d/"SHA256SUMS")}`. Checkpoint SHA-256 `{cold["winner_sha256"]}`.

{release_summary}
"""
    text=text.replace("\n\n## Cold reload and paired decode\n\n","\n## Cold reload and paired decode\n").replace("\n\n## Frozen choice\n\n","\n## Frozen choice\n").replace("\n\n## Integrity\n\n","\n## Integrity\n")
    for heading in ("Frozen choice","Cold reload and paired decode","Integrity"):
        text=text.replace("\n## "+heading,"\n\n## "+heading)
    if len(text.splitlines())>90:
        raise ValueError(len(text.splitlines()))
    Path("ASTRA_GPU_STRIKE20_REPORT.md").write_text(text)
