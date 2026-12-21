# W18-A3: COMPLETE Execution of `SiliQuant` Equal-Bit `Gate`-vs-`Value` (`E2`) & Full-Matrix `EΓ` Clipping (`E3`) Braid

**CRITICAL DIRECTIVE:** Do **NOT** stop at a feasibility probe or single-block sample! `W18-A2` already proved vectorized quantization takes `0.06s/tensor` and FP32 full-vocab Gram takes `4.2s/model`. Your sole mission is to implement and run the **COMPLETE `E2` + `E3` suite** on BOTH `Qwen2.5-1.5B` **Base (`B`)** and **Instruct (`I`)**, with real held-out KL-divergence, NLL/PPL, top-1 FP32 agreement, and exact 142-prompt clean arithmetic accuracy & margins, verified **`3× R4` byte-identical** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).

## Exact, Zero-Ambiguity Experiment Specification

### 1. Runtime & Determinism Setup
- Script path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a3_siliquant_e2_e3_full.py`
- Reuse pinned local HF snapshot paths & deterministic CPU settings (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, 6 intra-op threads, 1 inter-op thread, `torch.use_deterministic_algorithms(True)`) from `scripts/probe_w18a2_siliquant_e2_e3_braid.py`.
- Guard every Python run via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 360 -- ...` (NO `--require-gpu-idle`).
- Load **Base (`B`)** once $\to$ run all `E2` + `E3` conditions in-memory by mutating & restoring ONLY the modified MLP weight tensors $\to$ free `B`; then load **Instruct (`I`)** once and repeat.
- **Quantizer (Exact Bit & Metadata Parity):** Vectorized **asymmetric unsigned per-group RTN** (`group_size=128` along `in_features`, integer grid `0 .. 2^b - 1`, per-group `(scale, zero_point)` metadata identical across every `(b_gate, b_up)` pair with equal `b_gate + b_up` — `W_gate` and `W_up` both have shape `(8960, 1536)` = 12 groups/row!). For clipping $\alpha \in (0, 1]$ on group $g$ with min/max $(w_{\min}, w_{\max})$ and midpoint $m = \frac{1}{2}(w_{\min}+w_{\max})$, half-range $r = \frac{1}{2}(w_{\max}-w_{\min})$, clip to $[m - \alpha r, m + \alpha r]$ before quantizing to `0 .. 2^b - 1` (zero extra stored bits!).

### 2. Fixed, Deterministic Evaluation Panels (Zero Leakage!)
1. **Held-Out Multi-Domain Prose Test Split (`12` fixed passages, ~64–80 tokens each, strictly non-arithmetic: 3 systems/code, 3 mathematics exposition, 3 physics/biology, 3 history/economics):**
   - Run as **1 padded batch** (attention-masked, exact next-token positions excluded on pad tokens).
   - Compute FP32 reference log-probs ONCE per model (`P_FP32`, `NLL_FP32`, `PPL_FP32 = exp(NLL_FP32)`, `argmax_FP32`).
   - For EVERY quantized condition compute:
     * `test_nll`, `delta_nll` (`test_nll - nll_fp32`), `test_ppl`,
     * `test_kl_nats`: exact mean token-level $\mathrm{KL}(P_{\mathrm{FP32}} \,\|\, P_Q)$ in nats,
     * `test_top1_agree`: fraction of non-pad next-token positions matching FP32 argmax.
2. **Disjoint Calibration Split (`4` fixed prose passages, strictly disjoint from the 12 test passages!):**
   - Used ONLY in `E3`'s `ACT_EGAMMA_CAL` condition to capture `L27 down_proj` input activation RMS norms `x_rms[j]` (length `8960`).
3. **Exact 142-Prompt Clean Arithmetic Panel (`36` D-ADD, `35` D-SUB, `36` W-ADD, `35` W-SUB):**
   - Reuse the EXACT prompt generator from `scripts/probe_w17a_value27_brake_peel9.py` (`142` prompts total).
   - Compute overall clean accuracy (`correct / 142`), per-panel accuracy (`D_ADD`, `D_SUB`, `W_ADD`, `W_SUB`), mean correct-vs-best-rival logit margin, and mean absolute margin shift vs FP32!

### 3. Experiment `E2` — Equal-Bit-Budget Asymmetric `Gate` vs `Value` Quantization (`21` Conditions / Model)
Run ALL 21 conditions on BOTH `B` and `I`:
- `FP32` (unquantized baseline)
- **Late `L24–27` (6-bit pair = exact avg `3.0 bpw` on `Gate+Up`):**
  1. `L24_27_G3_V3` (`L24..27`: `G=3, V=3`)
  2. `L24_27_G4_V2` (`L24..27`: `G=4, V=2`)
  3. `L24_27_G2_V4` (`L24..27`: `G=2, V=4`)
  4. `L24_27_SURG_G4_24_26_V4_25_27` (`L24,26`: `G=4,V=2`; `L25,27`: `G=2,V=4` — exact avg 3.0 bpw!)
  5. `L24_27_INV_V4_24_26_G4_25_27` (`L24,26`: `G=2,V=4`; `L25,27`: `G=4,V=2` — exact avg 3.0 bpw!)
- **Late `L24–27` (8-bit pair = exact avg `4.0 bpw`):**
  6. `L24_27_G4_V4`
  7. `L24_27_G5_V3`
  8. `L24_27_G3_V5`
- **Mid-Layer 4-Layer Control (`L6, L11, L15, L19`, exact avg `3.0 bpw`):**
  9. `MID4_G3_V3`, 10. `MID4_G4_V2`, 11. `MID4_G2_V4`
- **Full 28-Layer `L0–27` (`W_down` FP32):**
  - 6-bit pair (`avg 3.0 bpw`): 12. `ALL_G3_V3`, 13. `ALL_G4_V2`, 14. `ALL_G2_V4`
  - 8-bit pair (`avg 4.0 bpw`): 15. `ALL_G4_V4`, 16. `ALL_G5_V3`, 17. `ALL_G3_V5`
- **Full 28-Layer `L0–27` with `W_down` also 4-bit (`exact avg 4.0 bpw` across all 3 MLP matrices):**
  - 18. `ALL_D4_G4_V4`, 19. `ALL_D4_G5_V3`, 20. `ALL_D4_G3_V5`

### 4. Experiment `E3` — Full-Matrix `L27 W_down` Clip Calibration (`70/70` Column Blocks, 3-Bit & 2-Bit!)
Compute exact full-vocabulary FP32 Grams ONCE per model (`~4.2s` each):
- $G_E = E^\top E \in \mathbb{R}^{1536\times 1536}$
- $G_{E\Gamma} = \Gamma E^\top E \Gamma \in \mathbb{R}^{1536\times 1536}$ where $\Gamma = \mathrm{diag}(\mathrm{model.norm.weight})$

For BOTH `bits = 3` and `bits = 2`, quantize **ALL 70 column blocks** (`70 × 128 = 8960`) of `L27 down_proj.weight` (`(1536, 8960)`), selecting one clip factor $\alpha_b \in \{0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00\}$ per 128-column block (zero extra stored bits!) under each of **5 objectives**:
1. `RTN_MAX`: $\alpha_b \equiv 1.0$
2. `FROB_MSE`: $\arg\min_\alpha \|\Delta W_b(\alpha)\|_F^2$
3. `RAW_E_GRAM`: $\arg\min_\alpha \mathrm{tr}(\Delta W_b(\alpha)^\top G_E \Delta W_b(\alpha))$
4. `GAIN_EGAMMA_GRAM`: $\arg\min_\alpha \mathrm{tr}(\Delta W_b(\alpha)^\top G_{E\Gamma} \Delta W_b(\alpha))$
5. `ACT_EGAMMA_CAL`: $\arg\min_\alpha \mathrm{tr}((\Delta W_b(\alpha) D_{x,b})^\top G_{E\Gamma} (\Delta W_b(\alpha) D_{x,b}))$ using `x_rms` from the 4 disjoint calibration passages!

Evaluate ALL `2 × 5 = 10` quantized `L27 W_down` matrices on the **disjoint 12-passage held-out prose test split** (`test_kl_nats`, `test_nll`, `test_ppl`, `test_top1_agree`) AND the **142-prompt clean arithmetic panel**! Record also the exact fraction of the 70 blocks where `GAIN_EGAMMA_GRAM` / `ACT_EGAMMA_CAL` chooses a different $\alpha_b$ from `FROB_MSE` and `RAW_E_GRAM`.

## Required Verification & Deliverables
1. Check `0` bare `assert`s in `probe_w18a3_siliquant_e2_e3_full.py` via `ast`.
2. Run **`3× R4` guarded parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) excluding wall-clock timings from the hashed JSON, verifying byte-identical SHA-256 across all 3 runs!
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a3_siliquant_e2_e3_full.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a3_results.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A3_SILIQUANT_E2_E3_FULL.md` (exact tables for ALL `E2` and `E3` conditions on both `B` and `I`, honest `Gate` vs `Value` quantization-sensitivity ratio, full `T1–T4` False-Bedrock Sieve Table — mark `FALSE_BEDROCK_SUSPECT` cleanly wherever an allocation fails to beat uniform!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A3_SILIQUANT_FULL.md` (**strictly `<=20` lines**, exact `3× R4` SHA-256, headline `E2` & `E3` KL/PPL/arithmetic numbers on `B` & `I`, and `T4` verdicts).
4. Ensure ZERO background Python processes remain alive on exit!
