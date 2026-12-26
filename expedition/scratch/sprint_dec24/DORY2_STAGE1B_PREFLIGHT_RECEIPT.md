# KG-336B · Dory 2.0 4B Stage-1B Option B+ preflight

**24 December 2026, US Central · $0.00 spent · Offline CPU PASS · Paid launch on hold**

The [kit](dory2_stage1b_kit/) passed three isolated CPU runs. No paid service was called, no local GPU was used and the credential directory was untouched. The source ports and engine are unchanged. The proposed launch still requires PI approval, independently enforced billing limits, a pinned worker image and valid provider terms. There is no live H200, Nebius, CUDA graph, acceptance or quality result in this receipt.

**Recommendation.** Start with the parallel four-head sidecar and verify its first three proposals. At 3.3 emitted tokens per cycle and a 1.60 ms proposal allowance, the model projects **118.24 tok/s**. That acceptance level is a kill gate. A randomly initialized 18.87M-parameter head trained for a short pilot may fall well short. Keep the serial drafter available.

## Offline evidence

Python 3.12.16, PyTorch 2.15.0, Transformers 5.24.0, Safetensors 0.8.0, tokenizers 0.23.3 and Jinja 3.1.6. The isolated tests used a read-only root, private device tree, disconnected network namespace, temporary memory-backed output and one CPU thread. The local snapshot revision is `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`. Full-size checks used configuration, tokenizer, index and meta tensors. The only full-size draft weights were random and temporary.

| Interpreter flags | Exit | Finite gradient tensors per step | Exact checkpoint max error | Result |
|---|---:|---:|---:|---|
| `-I -B` | 0 | 84/84 | 0 | PASS |
| `-I -O -B` | 0 | 84/84 | 0 | PASS |
| `-I -B -W error` | 0 | 84/84 | 0 | PASS |

All three stdout streams were identical by `cmp`. SHA-256 was `ed9f4b860174fa17786980b60e0a6ac5b005583b4a9da0a8fea1bfd518725110`. **SHA256SUMS 7/7 OK, INPUTS.sha256 12/12 OK, bare assertions 0, PYCACHE=0, WEIGHTS=0** in the kit. Ruff checks passed with E402 excluded for isolated import setup.

| Step | Combined loss | SFT | KL 4→1 | MTP CE | Cache KL | Gradient norm |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 3.8897716999053955 | 5.822999 | 0.0000789818 | 5.589992 | 0.0000653309 | 0.687436 |
| 2 | 3.671175479888916 | 5.805872 | 0.0000761896 | 4.389804 | 0.0000660774 | 0.609221 |
| 3 | 3.512587547302246 | 5.788737 | 0.0000747109 | 3.532548 | 0.0000675566 | 0.519471 |

The tiny model imports Stage-1A directly with d=64, V=256, I/R/O=2/4/2, k=4, three GDP substeps and 4:2 query/KV heads. It repeats one seeded example and uses a 23-token auxiliary window. The cache term rose slightly while the total loss fell. This checks differentiability and alignment only. An additional BF16 step exercised cached training, FP32 master updates and offline AutoModel reload. The exported port sets strict FP32 exceptions because the default loader narrowed them in a preliminary test.

The CPU virtual-time GDP oracle matched Stage-1A forward, final state and gradients. A CPU backend stand-in checked W8 layout, logits and proposal indexing. Simulated graph replays covered prefix acceptance, rejection, rollback, near-tie replay, EOS and singleton tail. Exact restoration uses the unquantized adapter and draft. W8 is lossy and is compared separately against the decoded W8 reference.

The generator subprocess verified 20 rows in four balanced rounds, with Python, C, CUDA, arithmetic, original IF-style constraints, typed search calls and retrieval summaries. Long Dory lengths were **5,486 / 6,266 / 7,046 / 7,828** including the final assistant EOS. Mock usage was 28,398 input and 312 output tokens. These are local estimates. Real ledger entries require returned usage. Code answers are checked against known exact witnesses without executing untrusted code. Only complete rounds survive. This deliberately narrow dataset tests formatting and training integration. It cannot demonstrate general reasoning or IFBench gains.

## sm_86 latency model

[CrystalSpec findings](dory2_e2e_crystalspec/FINDINGS.md) and the [wall analysis](SOP27_WHY_PEEL_DORY2_E2E_WALLS.md) supply the timings. M=1 takes 17.03 ms at k=4 and 7.91 ms at k=1. The measured fused end-to-end baseline was 56.57 tok/s. At L=3 serial self-spec costs 3×7.91 + 24.88 + 1.43 = 50.04 ms, breaking even at 2.93834 tokens against the kernel baseline. The long-chain zero-verifier asymptote is 17.03/7.91 = 2.15297×. A finite chain can earn a bonus, so that ratio alone is not a universal finite-L bound with verification artificially set to zero. The backbone's 89.9% M=1 squared-ReLU sparsity is not assumed for the new heads.

[Recompute the tables](dory2_stage1b_kit/preflight_math.py) with two FLOPs per MAC, 370,000,000 bytes/ms and signed g128 W8 with one FP16 scale per group. Count dense projections and attention dot products. Count cold weight reads and specified KV traffic. Exclude incidental activation traffic, normalization, softmax, scalar activations, argmax, launch and synchronization from those counts. The shared vocabulary projection has 402,653,184 coefficients, 408,944,640 B and 805,306,368 FLOPs per row. Its bandwidth-only time is 1.105256 ms. Projections below use the reported 1.105 ms singleton and 1.415 ms four-row times.

**EAGLE-1 candidate.** Concatenated normalized Coda and token vectors project 6144→1024. One single-head causal Q/K/V/O block, a 1024→2048→1024 squared-ReLU FFN and a 1024→3072 readout total 17,825,792 coefficients or 18,104,320 B. Start fresh per burst. At step j, read j−1 prior BF16 KV pairs and write one, retaining current self locally. Charge 840,957,952 + 4096j FLOPs, 427,048,960 + 4096j B and 1.105 + (18,104,320 + 4096j)/370,000,000 ms. Steps 1–5 cost 1.153942, 1.153953, 1.153964, 1.153975 and 1.153986 ms. A 5–6 ms budget is appropriate around five steps.

**Parallel MTP.** At t concatenate RMS-normalized post-`norm_f` h_O and e(x[t+1]). One stacked 6144→2048 projection produces four distinct 512-wide squared-ReLU paths. Four independent 512→3072 readouts feed RMS normalization and one frozen M=4 vocabulary call. The engine launches four small up-projections with no inter-token dependency. Head j=0..3 predicts x[t+2+j]. The down and up matrices total 18,874,368 coefficients, 19,169,280 B of W8 payload and **19,170,152 B (18.2821 MiB)** on disk. Including one vocabulary sweep costs 428,113,920 B and 3,258,974,208 linear FLOPs. The measured-head model gives 1.415 + 19,169,280/370,000,000 = **1.466809 ms**. Allow 1.60 ms for planning. Running the first three proposals keeps the four-row call. A standalone three-head variant uses 14,155,776 coefficients, 14,376,960 B plus the vocabulary and 2,444,230,656 linear FLOPs. Its three-row kernel time is unknown.

| Candidate | L | Total draft FLOPs | Modeled B | Draft ms | Cycle ms | E=3 | E=3.5 | E=4 | E=4.5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| EAGLE | 3 | 2,522,898,432 | 1,281,171,456 | 3.461858 | 29.771858 | 100.766 | 117.561 | 134.355 | impossible |
| MTP-4 | 3 | 3,258,974,208 | 428,113,920 | 1.466809 | 27.776809 | 108.004 | 126.004 | 144.005 | impossible |
| EAGLE | 4 | 3,363,872,768 | 1,708,236,800 | 4.615833 | 35.045833 | 85.602 | 99.869 | 114.136 | 128.403 |
| MTP-4 | 4 | 3,258,974,208 | 428,113,920 | 1.466809 | 31.896809 | 94.053 | 109.729 | 125.404 | 141.080 |
| EAGLE | 5 | 4,204,851,200 | 2,135,306,240 | 5.769819 | 36.199819 | 82.873 | 96.686 | 110.498 | 124.310 |

Throughput is 1000E/(draft + verifier + 1.43) tok/s. The L=3 verifier uses M=4 at 24.88 ms. L=4 and 5 use the approximate M=8 time of 29 ms as a proxy for unmeasured M=5 and 6. The 1.43 ms allowance is borrowed from the serial baseline. At 1.60 ms MTP planning cost the two cycles become 27.91 and 32.03 ms. Their rates are 107.488 / 125.403 / 143.318 / impossible and 93.662 / 109.273 / 124.883 / 140.493 tok/s. No new hardware timing was obtained.

E counts the correction or bonus plus consecutive accepted proposals. Ignoring EOS, E = 1 + Σⱼ Πᵢ₌₁ʲ pᵢ for conditional acceptance probabilities pᵢ. Parallel heads cannot see earlier proposed IDs. EAGLE can condition on them. With the modeled cycles, MTP wins if its E exceeds 93.30% of EAGLE's at L=3 or 91.01% at L=4. Neither ordering is guaranteed.

**Engine handoff.** Repack the tuned backbone into the existing mixed format before measuring. Use an empty `StaticDory2State` with per-loop k=4, prelude, snapshots and rollback_steps ≥ L. Construct `CrystalGreedy(CrystalDraft(engine, path), state, length=3)` before prefill. Take the first token from prefill logits. Unless finished, `start(first)` performs one singleton to populate normalized Coda scratch. Then call `cycle(remaining)` and stop on EOS. The wrapper retains the verified row, restores GDP/conv and positions on rejection, and replays low margins below 0.28. Recheck against the actual M=1 engine before making any losslessness claim. Batched rounding and the margin heuristic still require validation.

## Option B+ training and memory

[Worker](dory2_stage1b_kit/stage1b_train.py) uses 0.50 assistant CE + 0.175 KL(detached k4 ∥ k1) + 0.175 parallel CE + 0.15 KL(detached per ∥ last). Optional KD-off routes all 0.35 to MTP. Real EOS 11 is supervised. Step one detaches h_O, then the draft contributes 2.5% of its ordinary hidden gradient. This cannot guarantee retention. The teacher is the current model with stopped gradients. The frozen baseline is scored before updates.

Stage-1A exposes both cache policies. Automodel #5448 supplies the per-loop convention and vLLM #69214 supplies the overwrite semantics. A shared causal prefill is followed by a real singleton inside a 4K–8K retrieval answer. Only final-pass recurrent attention KV is retained in the last-loop branch. GDP and conv states stay per pass. Backpropagation stops at the long prefix. SFT carries full context with at most 127 differentiable input positions. The worker replaces the forward-only GDP dispatcher with grouped-key FLA on the 3T virtual stream. It requires Triton ≥3.7.1, fla-core ≥0.5.2, FLA_TILELANG=0 and expandable segments.

The exact 774-tensor base has 4,116,202,816 parameters. Native loop controls including gated rank-256 R/O adapters total 165,073,920. Repeated NoPE QKV only at physical 19, 26 and 33 add 47,185,920. This gives 405 backbone tensors plus five MTP matrices or **231,134,208 trainable scalars**. No separate LoRA copy. FP32 guard storage adds 8,832 B across 46 frozen tensors.

| Training storage | Bytes | GiB |
|---|---:|---:|
| BF16 base with FP32 exceptions | 8,232,414,464 | 7.66703343 |
| BF16 draft | 37,748,736 | 0.03515625 |
| BF16 gradients | 462,268,416 | 0.43052101 |
| FP32 masters | 924,536,832 | 0.86104202 |
| FP32 master gradients | 924,536,832 | 0.86104202 |
| Two FP32 Adam moments | 1,849,073,664 | 1.72208405 |
| **Total with both gradient sets** | **12,430,578,944** | **11.57687879** |

| Exact named allocation at stated capacity | Bytes | GiB |
|---|---:|---:|
| 8,192 × 3,072 BF16 hidden | 50,331,648 | 0.046875 |
| 8,192 × 11,264 BF16 GDP projection | 184,549,376 | 0.171875 |
| 3T virtual BF16 GDP output | 150,994,944 | 0.140625 |
| 3T × 96 FP32 decay | 9,437,184 | 0.00878906 |
| 8,192 × 12,288 BF16 MLP | 201,326,592 | 0.187500 |
| 15 per-loop KV slots at 8K, batch 1 | 503,316,480 | 0.468750 |
| 6 last-loop KV slots, batch 1 | 201,326,592 | 0.187500 |
| 56 GDP FP32 states and BF16 conv histories, batch 1 | 47,824,896 | 0.04454041 |
| Per-loop KV + GDP/conv at 8K, eval batch 2 | 1,102,282,752 | 1.02658081 |
| One BF16 residual per k4+k1 execution at 127 positions | 137,330,688 | 0.12789917 |
| One FP32 logits copy for 2×127 + 4×123 + 2 rows | 392,167,424 | 0.36523438 |

These allocations overlap, alias or occur at different times. Their sum would misstate peak memory. The advertised 141 GB corresponds to 131.3165 GiB if decimal. At 85% that leaves about 100.04 GiB beyond the listed training storage. The worker checks actual visible memory, aborts above 85% reserved and records saved tensor storage per update, peak allocated and reserved. The exact activation peak, allocator fragmentation, FLA workspaces and H200 runtime require a live measurement.

**Kill criteria.** WT2 and C4 each use 512 shifted positions with PPL ratio ≤1.01. Top-1 k1/k4 agreement must reach 93% across 1,024 positions. Three-proposal E must reach 3.3 on 32 greedy prefix trials using the W8-decoded head. The 8K diagnostic uses 256-token prefill chunks and 64 forced continuation logits on each stream. Flip rate must fall by ≥40% against the measured positive baseline and be ≤7.032% against the historical 11.72% reference. The worker uses BF16, so its baseline can differ from the laptop pack. Small panels are pilot screens. Every complete five-example round checkpoints replacement-by-name adapters, the exact draft and W8 sidecar. The Volume path is `/kg336b/checkpoint`. Only PASS writes `/kg336b/merged`. Inspect `/kg336b/STAGE1B_METRICS.json` for PASS, KILL or INCOMPLETE. Checkpoints contain weights and do not resume optimizer history.

## Admission and cost

[Local blueprint](DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md) inputs give $0.001386 + 4 × $0.0000131 + 64 × $0.00000222 = $0.00158048/s = $5.689728/h. The launcher requests one H200, CPU (4,4), memory (65536,65536) MiB, retries=0, max_containers=1 and min_containers=0.

| Modal allowance | Seconds | USD |
|---|---:|---:|
| Startup | 120 | 0.18965760 |
| Function including 45 s shutdown allowance | 840 | 1.32760320 |
| Extra billed lifetime allowance | 90 | 0.14224320 |
| **Maximum modeled compute** | **1,050** | **1.65950400** |
| Build, storage, transfer and all other charges | | 0.14000000 |
| **Modeled total** | | **1.79950400** |

The immutable local reservation, exclusive output directory, remote timeout and 960 s client wait with cancellation reduce duplicate work. A timeout cannot bound preemption, service-side restarts, image preparation or ongoing Volume charges. **Do not launch unless a separate enforceable limit covers all billed lifetimes, other charges and the full $1.80.** The environment value is an operator attestation, not a billing control. The 90 s allowance is a reserve. Sustained throughput and time to finish even one round remain open.

Nebius uses the blueprint's Qwen3-30B-A3B-Instruct-2507 estimate of $0.10/$0.30 per million input/output tokens. Each sequential request reserves $0.0034304 for up to 32,768 billed input and 512 billed output tokens including reasoning. The longer input envelope accommodates retrieval. UTF-8 bytes plus 512 are a local rejection screen. The SQLite ledger at `~/.kg336b-nebius.sqlite` locks before dispatch, debits in $0.0000001 units, reconciles returned prompt and completion counts, and blocks on ambiguous usage. No retries. The demonstrated four-round command requests 20 calls, at most **$0.068608** under that contract. Cumulative admission stops at $2.00. Require an independent $2 cap and confirm the endpoint, model identifier, pricing, output-use rights and billed limits before use. The $3.80 combined ceiling is conditional on those controls. No billing terms or account state were queried.

## Commands

### Reproduce the offline checks

Run from Bash with the existing cached snapshot and local Python environment. The sandbox can read the kit and supplies no GPU device or external network.

```bash
set -euo pipefail
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_kit
P="$HOME/.venvs/aletheia-gpu/bin/python"
export CUDA_VISIBLE_DEVICES="" HIP_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
sha256sum -c INPUTS.sha256
bwrap --ro-bind / / --dev /dev --tmpfs /tmp --unshare-net --setenv P "$P" -- bash -ec '
  "$P" -I -B preflight_math.py
  "$P" -I -B modal_dory2_stage1b.py
  "$P" -I -B nebius_dory2_traces.py --dry-run --rounds 4
  "$P" -I -B test_stage1b_dryrun.py >/tmp/normal
  "$P" -I -O -B test_stage1b_dryrun.py >/tmp/optimized
  "$P" -I -B -W error test_stage1b_dryrun.py >/tmp/warnings
  cmp /tmp/normal /tmp/optimized
  cmp /tmp/normal /tmp/warnings
  sha256sum /tmp/normal /tmp/optimized /tmp/warnings
  cat /tmp/normal
'
```

### Paid sequence after approval only · NOT EXECUTED

Hold until the controls above are verified. Use a clean shell with Modal authentication already configured, NEBIUS_API_KEY injected privately and KG336B_IMAGE set to the approved registry reference ending in @sha256 plus its digest. The image must already include compatible Python 3.12, CUDA-enabled Torch, Transformers, tokenizers, Jinja, safetensors, packaging, Triton ≥3.7.1 and fla-core ≥0.5.2. The pinned image reference and enforceable provider limits were unavailable for offline verification. The local command combines the existing Python 3.12 environment with the local Modal 1.7.0 tool installation. No key is placed on a command line.

```bash
set -euo pipefail
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_kit
sha256sum -c SHA256SUMS
sha256sum -c INPUTS.sha256
P="$HOME/.venvs/aletheia-gpu/bin/python"
SDK="$HOME/.local/share/uv/tools/modal/lib/python3.12/site-packages"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
test -n "${NEBIUS_API_KEY:-}"
test -n "${KG336B_IMAGE:-}"
test ! -e "$HOME/.kg336b-modal-reserved"
test ! -e "$HOME/kg336b-traces.jsonl"
export KG336B_MODAL='PI+external-cap-1.80+1050s+other-0.14'
export KG336B_NEBIUS='PI+hard-cap-2+rates-0.10-0.30+32768-512'
PYTHONPATH="$SDK" "$P" -B -c 'import modal, tokenizers, jinja2, modal_dory2_stage1b as m; m.admit()'
"$P" -I -B nebius_dory2_traces.py --live --rounds 4 --out "$HOME/kg336b-traces.jsonl"
unset NEBIUS_API_KEY
PYTHONPATH="$SDK" "$P" -B modal_dory2_stage1b.py --stage-base --live "$HOME/kg336b-traces.jsonl"
```

The last command stages the eight allowlisted snapshot assets and verified JSONL in a fresh `kg336b` Volume. Omit `--stage-base` only if the identical snapshot is already staged in `/base`. It submits through the SDK once. Never clear the reservation to retry automatically. A partial run, missing metrics or any failed gate holds release. The dry-run rows are tagged as fixtures and rejected by the live launcher.
