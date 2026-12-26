# Strike ML-5 Brief ($0 CPU) — Data-Free Quartic-Cayley Bilateral Gauge at Full Transformer Layer Scale ($0 Runtime Cost)

**STRICT H4 / ZERO LOCAL GPU / ZERO CLOUD SPEND:** Zero Claude usage. Always run with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`. Do NOT touch local CUDA or `chabi/`. Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml5_full_layer_cayley/`.

## Motivation (SOP-22 Unlock + SOP-25 Steelman of ML-4A)
In Strike ML-4A, a single data-free Riemannian quartic Cayley step ($G = W^{\circ 3}$, $A = \operatorname{skew}(G^\top W)$, minimizing $\|Q_L W Q_R^\top\|_4^4$) cut W3/W4 MSE by **-31% to -53%** on 32-row slices of real non-power-of-two models (`Gemma-4-E2B` 1536/6144, `Dory2.0-4B` 3072, `Inkling-2-Mini` 2304), beating Block-64 FWHT on 4/4 models (`-22.6%` to `-52.9%`) and padded FWHT on 3/4 models.
**Crucial unanswered scientific question:** Was that win an artifact of 32-row crops (where left mixing acts on only 32 rows and right update has rank $\le 64$), OR does **data-free Quartic-Cayley rotation** beat real non-power-of-two QuaRot baselines (Kronecker-Hadamard $H_{2^k} \otimes O_3$ / $H_{2^k} \otimes O_9$ and Block-64 FWHT) on **FULL transformer layers** under **EXACT `$0`-runtime-cost algebraic absorption** (and verified under BF16 storage round-trip)?

## Exact Architectural Absorption Geometry (Zero Runtime FLOPs)
Inspect actual layer configs & weight shapes from local HF cache (`~/.cache/huggingface/hub/`) for:
1. **`Gemma-4-E2B-it`** Layer 0 full Attention + MLP (`hidden_size=1536` = $512 \times 3$, full `q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, plus `input_layernorm` / `post_attention_layernorm` weights folded into linear projections as in QuaRot!).
2. **`Dory2.0-4B` (Nemotron/Dory)** Layer 1 (and/or first full Attention + MLP layers — check actual layer types in `config.json`!) (`hidden_size=3072` = $1024 \times 3$, full projections + norms).
   - Note: If Dory Layer 1 is MLP-only (hybrid Mamba/Attention/MLP), pick BOTH a full MLP layer AND the first full Attention layer in Dory so both Attention (`Q/K/V/O`) and MLP (`up/down`) are tested on real full weights!

Under exact QuaRot-style offline gauge absorption (ZERO runtime rotation ops at inference!):
- **Residual-stream gauge $Q_R \in O(d_{\text{model}})$:** Absorbed offline into ALL incoming projections ($W_{\text{in}} \leftarrow W_{\text{in}} Q_R^\top$ after folding RMSNorm scales) and ALL outgoing residual projections ($W_{\text{out}} \leftarrow Q_R W_{\text{out}}$), canceling identically in the residual stream (provided `RMSNorm` is invariant to orthogonal $Q_R$: $\|Q_R x\|_2 = \|x\|_2$!).
- **Attention bilateral `$0`-cost gauges:**
  - **Per-head $Q_H \in O(d_{\text{head}})$** on `Q` and `K`: $(Q_H q)^\top (Q_H k) = q^\top k$ (note: verify whether RoPE is applied before or after — if RoPE acts on pairs `(2i, 2i+1)`, test BOTH (a) pre-RoPE-compatible **2D-block/commuting** or **post-RoPE** / **value-output** `$0`-cost gauge $Q_V \in O(d_{\text{head}})$ where `V` has NO RoPE so $W_O \leftarrow W_O (I \otimes Q_V^\top)$ and $W_V \leftarrow (I \otimes Q_V) W_V$ cancels **EXACTLY** regardless of RoPE!! Be 100% honest about RoPE commutation on `Q/K` — NEVER claim RoPE-incompatible `Q_H` is `$0`-cost!).
  - **Value-Output exact `$0`-cost bilateral gauge $Q_V$ (per-head $O(d_{\text{head}})$ or full $O(n_{\text{kv}} d_{\text{head}})$ compatible with GQA head tiling!):** Because RoPE does NOT act on `V`, any per-head orthogonal $Q_V \in O(d_{\text{head}})$ applied to `V` and inverted in `O` ($W_V^{(h)} \leftarrow Q_V W_V^{(h)}$, $W_O^{(h)} \leftarrow W_O^{(h)} Q_V^\top$, respecting GQA shared KV heads!) cancels **algebraically identically at `$0` runtime cost**!
  - **MLP residual + right-side gauge:** On `down_proj`, $Q_R$ acts on the **LEFT** (`Q_R W_down`, exact `$0`-cost!), while on `up_proj`/`gate_proj`, $Q_R$ acts on the **RIGHT** (`W_up Q_R^T`, exact `$0`-cost!). Check separately whether an online Block-64 Hadamard or Block-64 Cayley on the intermediate MLP dim helps `down_proj` (explicitly tagging any online op cost vs `$0`-cost offline-only!).

## Algorithms to Compare (Identical Per-Group-64 Symmetric RTN Bit Budget, W3 & W4, FP16 Scales)
1. **Identity RTN** (no rotation).
2. **Block-64 FWHT** (standard blockwise Hadamard, zero padding).
3. **QuaRot Native Kronecker-Hadamard ($H_{2^k} \otimes O_3$)** (exact native non-power-of-two QuaRot orthogonal transform: e.g. $H_{512} \otimes H_3^{\text{orth}}$ for `1536`, $H_{1024} \otimes H_3^{\text{orth}}$ for `3072`, with random sign flip `D` — 5 seeds `101..505`!).
4. **Data-Free Quartic-Cayley Gauge (`QC-1` and `QC-K`):**
   - Start from EITHER Identity OR Kronecker-Hadamard warm-start (`KH + QC` hybrid! Wait — test BOTH pure `QC` from Identity AND `KH + QC` warm-started!), and run $K \in \{1, 3, 5\}$ data-free Riemannian Cayley steps minimizing total layer fourth-moment potential $\Phi(Q_R, Q_V) = \sum_{\text{proj}} \| \tilde{W}_{\text{proj}} \|_4^4$ (with exact Cayley map $Q \leftarrow Q (I - \alpha A)(I + \alpha A)^{-1}$ or exact `scipy.linalg.expm` / Cayley solve — track exact CPU wall time so it's practical!).
   - **Ablation (`SOP-25` mandatory):** Explicitly ablate (i) Right-only `Q_R`, (ii) Value-Output bilateral `(Q_R, Q_V)`, (iii) Pure `QC` vs `KH + QC` hybrid, AND (iv) **BF16 storage round-trip** (`float32/64 -> BF16 -> quantize`) to verify zero post-store degradation!

## Preregistered Kill Gates (Locked Before Coding — 5 Seeds `101..505`, Held-Out Gaussian & Heavy-Tailed $t_4$ Activations + Column-Scrambled Null)
- **Gate KG-ML5A (`$0`-Runtime Full-Layer Residual Gauge):** On FULL real layers of BOTH `Gemma-4-E2B` (`1536`) and `Dory2.0-4B` (`3072`), under exact `$0`-runtime offline absorption and BF16 round-trip:
  - Must achieve `<= 1e-12` FP64 orthogonality defect (`<= 1e-3` BF16 exact round-trip algebraic invariance on unquantized forward pass!).
  - Must beat **Identity RTN** by `>= 25%` mean weight MSE reduction AND `>= 15%` full-block forward-pass L2 error reduction on BOTH Gaussian and $t_4$ activations at W3 and W4.
  - **Decisive SOTA Gate:** Must beat **BOTH** Block-64 FWHT **AND** QuaRot Native Kronecker-Hadamard ($H_{2^k} \otimes O_3$) by **`>= 5%` relative reduction** in full-block quantized forward-pass L2 error (or weight MSE) at BOTH W3 and W4 on **both models** in `>= 4/5` seeds!
- **Gate KG-ML5B (`$0`-Runtime Attention `V -> O` Bilateral Gauge):** On FULL real Attention blocks of BOTH `Gemma-4-E2B` and `Dory2.0-4B` (strictly respecting GQA shared KV heads and NEVER violating RoPE on `Q/K`!), adding per-head bilateral `Q_V` (`V -> O`) must further reduce quantized attention-output L2 error beyond `Q_R`-only AND beyond Kronecker-Hadamard (`Q_R` + head Hadamard `H_d`) by `>= 3%` in `>= 4/5` seeds at W3 and W4, with exact algebraic invariance verified on unquantized attention output!
- **Verdict discipline (Law 4):** Report `PASS`, `PARTIAL` (e.g. if `KH + QC` beats pure `KH` cleanly on one model/bit-width or by `<5%`), or `FALSIFIED` strictly against locked numbers. Measure exact offline CPU compute time per layer so we know whether full-model conversion takes seconds or minutes!

## Deliverables & R4 Verification
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml5_full_layer_cayley/run_strike_ml5.py` (zero bare `assert`s, deterministic seeds, CPU-only, RSS `< 6 GiB`, wall time `< 240 s` per mode — keep optimization vectorized and clean!).
2. Execute full R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) producing byte-identical `results_ml5.json` and stdout, zero stderr/warnings, saving `r4.json`.
3. Write concise `FINDINGS.md` (`<= 30L`) with exact tables, CPU conversion runtime, BF16 round-trip check, SHA-256 hashes, `SOP-25` diagnosis, and recommendation for `Moissanite-Labs/quant` / Stage-2 GPU full-model PPL test.
