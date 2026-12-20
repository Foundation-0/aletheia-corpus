You are executing Strike W6-B (LPI-207 / LPI-209): Solving the Negative Attn-MLP Homeostasis Origin Mystery (Why Do Pretrained LLMs Show `cos(Δh_attn, Δh_mlp) = -0.15` While Synthetic Depth-2..12 Transformers Stay `+0.16..+0.24`?).

CRITICAL CONSTRAINTS:
- STRICTLY CPU-ONLY & OFFLINE (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Never touch GPU0.
- Wrap PyTorch runs in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (NO `--require-gpu-idle`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- ZERO bare `assert` statements in any Python code.
- Full 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical canonical JSON! Keep single script run <= 55s on CPU.

THE MYSTERY (`W6-A` JUST FALSIFIED DEPTH-ONLY!):
In `W6-A`, ALL `152/152` pooled layers across depth `L in {2, 4, 8, 12}` (both AdamW and Muon, including `1/sqrt(L)` residual scaling) had POSITIVE `cos(Δh_attn, Δh_mlp) in [+0.16, +0.24]` and POSITIVE radial cross `[+0.32, +0.46]`. Yet in real pretrained LLMs (`W3-A`/`W4-A`), trained models have STRONGLY NEGATIVE `cos(Δh_attn, Δh_mlp)`:
- `Qwen2.5-0.5B`: `-0.154` (fresh/permuted `~0.000`)
- `SmolLM2-360M`: `-0.128` (fresh/permuted `~0.000`)
- `Hone-Muon-125M`: `-0.065` (fresh/permuted `~0.000`)

TEST THREE SHARP MECHANISMS (`scripts/probe_w6b_negative_homeostasis_origin.py`):

PART A — LIVE ANATOMY OF NEGATIVE `cos(Δh_attn, Δh_mlp)` IN CACHED PRETRAINED LLMs (`Qwen2.5-0.5B`, `SmolLM2-360M`, `Hone-0-v2-600Cell-Muon-125M`):
Using the exact cached snapshots from `probe_w4a_homeostasis_nulls.py`, dissect WHAT is actually causing `cos(Δh_attn, Δh_mlp) < 0`:
1. **Common-Mode / Attention-Sink vs Token-Centered Split (`T2`):**
   Compute `cos(Δh_attn, Δh_mlp)` BOTH (i) raw, (ii) **batch/token-centered** (`Δh - mean(Δh)` across non-BOS tokens!), (iii) **BOS / position-0 ONLY vs non-BOS positions `t >= 1`**, and (iv) **top-1 principal direction removed**!
   *FALSIFIER:* If removing BOS or subtracting the shared common-mode vector flips `cos(Δh_attn, Δh_mlp)` from negative to near-zero/positive, then negative Attn-MLP opposition is a **common-mode / massive-activation / attention-sink homeostasis** circuit! If it STAYS strongly negative even after centering and excluding BOS, it is **true per-token erasure / dynamic residual subtraction**!
2. **Same-Layer vs Cross-Layer Cancellation (`T3`):**
   Compare `cos(Δh_attn^{(l)}, Δh_mlp^{(l)})` (same layer `l`) against `cos(Δh_attn^{(l)}, Δh_mlp^{(l-1)})` and `cos(Δh_attn^{(l)}, Δh_mlp^{(l+1)})` AND `cos(h_{l-1}, Δh_attn^{(l)})` vs `cos(h_{l-1}, Δh_mlp^{(l)})`! Does `MLP_l` specifically cancel **`Attn_l`'s fresh write**, OR does `MLP_l` cancel the **incoming residual stream `h_{l-1}`** (or vice versa)?
3. **Subspace Alignment (Which Dimensions Cancel?):**
   Project `Δh_attn` and `Δh_mlp` onto the top-`k` (`k=1, 4, 16`) vs tail singular directions of `h_l`. Is the negative inner product concentrated in the top-`k` outlier/massive-activation subspace or spread across the bulk?

PART B — FROM-SCRATCH CAUSAL REPRODUCTION (CAN WE MAKE A TINY TRANSFORMER FLIP `cos(Δh_attn, Δh_mlp) < 0`?!):
Using fast `L=4`, `d=32` Pre-RMSNorm Transformers (`2` seeds each, AdamW), test TWO clean drivers that were absent in `W5-A`/`W6-A`:
1. **Superposition / Vocabulary Bottleneck (`V / d` sweep):** Sweep `V in {16, 32, 128, 512}` (`V/d in {0.5, 1, 4, 16}`) on a Zipfian bigram + induction-copy language task (where `V=512 >> d=32` forces `16x` feature superposition!). Does `cos(Δh_attn, Δh_mlp)` shift downward or flip negative as `V/d` climbs from `0.5 -> 16`?!
2. **Weight Decay & Over-Training Pressure (`wd` sweep at `V=128`):** Sweep `wd in {0.0, 0.1, 0.5}` + long horizon (`2x` steps) to check whether weight decay / norm regularization triggers negative Attn-MLP cancellation!

PART C — MANDATORY `SOP-25 x SOP-27` RECURSIVE WHY-PEEL (`T1-T4`):
Certify the exact T4 bedrock (or tag explicit `FALSE_BEDROCK_SUSPECT` open boundary) for what ACTUALLY creates negative `cos(Δh_attn, Δh_mlp)` in real Transformers!

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `scripts/probe_w6b_negative_homeostasis_origin.py` (3x R4 verified, 0 bare asserts) + `w6b_results.json`
2. `REPORT_W6B_NEGATIVE_HOMEOSTASIS_ORIGIN.md`
3. `RECEIPT_W6B.md` (STRICTLY <= 25 lines: Part A live decomposition table [raw / non-BOS / centered / top-1-removed / same-vs-cross-layer / top-k subspace], Part B `V/d` & `wd` sweep table, T4 bedrock verdict, R4 PASS status, SHA-256 hashes).
