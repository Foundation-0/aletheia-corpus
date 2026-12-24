# Task W16-A (Peel 8): Causal Autopsy of the `0 + 0 -> 30/48` Superadditive `||W_U x perp_W_U` Synergy at `h23 -> L24..27`

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`; put all working files in `scratch/lpi206_ml_campaign/w16a_work/`.
All local PyTorch runs MUST run CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in `scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 420 -- ...` (do NOT pass `--require-gpu-idle` because GPU0 is in `GPU_NEEDS_RESET`).

## Scientific Question (Direct Recursive Peel of `W14-A` Surprise!)
In `W14-A` (`scratch/lpi206_ml_campaign/scripts/probe_w14a_unembed_scalpel_and_q_inversion.py` & `SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md`), we proved a striking superadditive nonlinearity on `Qwen2.5-0.5B` Base (`B`) and Instruct (`I`) at `h23` (the compositional-birth MLP layer):
- Decomposing the `ADD -> WORD_SUB` steering vector `delta_h23` into its component in the 20-token answer unembedding span (`||U`, 26.00%/25.67% energy) and its orthogonal complement (`perp_U`, 74.00%/74.33% energy):
  - `Full = ||U + perp_U` flips **`30/150` (`B`)** and **`48/150` (`I`)** with zero digit hijacks.
  - **`||U` alone flips `0/150` (`B`) and `0/150` (`I`)**!
  - **`perp_U` alone flips `0/150` (`B`) and `0/150` (`I`)**!
  - Continuous logit-margin interaction is **`+2.818` nats (`B`)** and **`+3.988` nats (`I`)**!

**WHY does `0 + 0` jump to `30/48`?** This is a classic `SOP-25 x SOP-27` mystery. Inspect `probe_w14a_unembed_scalpel_and_q_inversion.py` first so you reuse the EXACT same local model paths, prompt set (`150` `ADD -> WORD_SUB` prompts), token IDs, and `||U` / `perp_U` basis cleanly (`0` drift!).

## Four Discriminating Causal Experiments (Test ALL 4 Competing Mechanisms!)
Write a single clean, zero-bare-assert (`if not ...: raise RuntimeError(...)`) script:
`scratch/lpi206_ml_campaign/scripts/probe_w16a_superadditive_synergy_peel8.py`
outputting `scratch/lpi206_ml_campaign/w16a_results.json`.

### E1: Norm / Threshold Control (`alpha`-Scaling Sweep — Kill or Confirm Simple Norm Threshold!)
- Test `alpha * ||U` alone AND `alpha * perp_U` alone across `alpha in {0.5, 1.0, 1.5, 2.0, 3.0}` (plus energy-matched `||delta|| / || ||U ||` = `~1.96x` for `||U` and `~1.16x` for `perp_U`), and compare against `Full = 1.0 * ||U + 1.0 * perp_U`, `||U + random_perp` (energy-matched random orthogonal vector!), and `random_par + perp_U` (energy-matched random in-span vector!).
- **Discriminating test:**
  - If energy-matched `~1.96 * ||U` or `~1.16 * perp_U` reproduces `30/48`, then the `0 + 0 -> 30/48` jump was a **threshold/norm mirage (`FALSE_BEDROCK_SUSPECT`)**!
  - If even `2x`–`3x` `||U` alone AND `2x`–`3x` `perp_U` alone STILL fail (or flip far less / hijack digits!), then true **2-channel directional synergy** is confirmed!

### E2: Layer-by-Layer Logit-Lens & Off-Diagonal Jacobian Transport (`L24, L25, L26, L27`)
- Track the exact trajectory of the delta activation `(h_l(Full) - h_l(clean))`, `(h_l(||U) - h_l(clean))`, `(h_l(perp_U) - h_l(clean))`, and the **nonlinear interaction residual** `I_l = h_l(Full) - h_l(||U) - h_l(perp_U) + h_l(clean)` across every sublayer (`attn_24, mlp_24, attn_25, mlp_25, attn_26, mlp_26, attn_27, mlp_27, final_ln`) projected onto the target word-vs-digit readout direction `w_readout`!
- Measure:
  1. **Which exact sublayer(s) (`attn_l` vs `mlp_l` for `l=24..27`) create the `+2.82 / +3.99` nats nonlinear interaction `I_l`?**
  2. **Off-diagonal `perp_U -> ||U` rotation (`J_{par, perp}`):** How much of `perp_U`'s linear downstream output lands inside `||U` (specifically along the target word-sub logit direction), and does it add constructively or cancel with `||U`'s own propagated output?

### E3: Component Causal Knockout in Layers 24–27 (Attention vs MLP Gate vs MLP Value!)
- Under `Full = ||U + perp_U` injection at `h23`, selectively freeze (patch back to clean!) in layers `24..27`:
  1. Freeze ONLY `Attn 24..27` outputs (keep `MLP 24..27` live),
  2. Freeze ONLY `MLP 24..27` outputs (keep `Attn 24..27` live),
  3. Inside `MLP 24..27`: freeze ONLY **SwiGLU Gate (`SiLU(W_gate x)`)** to clean (keep `Value = W_up x` live!),
  4. Inside `MLP 24..27`: freeze ONLY **SwiGLU Value (`W_up x`)** to clean (keep `Gate` live!),
  5. **Cross-Channel SwiGLU Split (The Killer Bilinear Test!):** Feed `perp_U`-induced trajectory ONLY into `Gate` (or `Attn`) and `||U`-induced trajectory ONLY into `Value` (or residual skip), AND test the **swapped** split (`||U -> Gate`, `perp_U -> Value`)!
- Record exact flip counts (`word_sub`, `digit_hijack`, `orig_add`), mean logit margins, and exact interaction nats for BOTH `B` and `I`!

### E4: Exact Rank / Low-Dimensional Subspace of the Synergy (`SVD` of `I_l` and Layer-24..27 Gate-Value Product)
- Measure the effective rank and top-1/top-3 singular value energy share of the interaction residual `I_l` at the dominant birth sublayer found in `E2/E3`, and check whether freezing ONLY the single dominant layer (`l*`) kills the majority of the `+2.82 / +3.99` nats interaction!

## Rigor & Verification
- Enforce **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) via `host_resource_guard.py --exec --min-mem-gib 12` — confirm byte-identical `w16a_results.json` SHA-256 across all 3 modes (remember: `torch.use_deterministic_algorithms(True)`, fixed seeds, `0` bare `assert`s verified by `ast.parse`!).
- Apply full **SOP-25 x SOP-27 T1-T4 false-bedrock sieve** to every mechanism (`H1` norm/threshold, `H2` bilinear Gate x Value / Attn x MLP cross-routing, `H3` off-diagonal `perp -> par` transport, `H4` `B` vs `I` invariance).

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w16a_superadditive_synergy_peel8.py`
2. `scratch/lpi206_ml_campaign/w16a_results.json`
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md` (complete technical analysis + T1-T4 certificate ledger)
4. `scratch/lpi206_ml_campaign/RECEIPT_W16A_PEEL8.md` (strictly `<=20` lines, exact flip counts, interaction nats, dominant layer/component, SHA-256 across 3 R4 runs, and T4 verdicts).
