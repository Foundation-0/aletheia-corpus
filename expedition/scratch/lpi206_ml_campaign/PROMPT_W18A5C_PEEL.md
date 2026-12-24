# W18-A5C-PEEL — Full `B + I` `3× R4` Analysis, Unconstrained `0.35–1.00` 2-Bit Audit & `T1–T4` False-Bedrock Peel

## Objective
`w18a5c_results_complete.json` just completed with **verified `3× R4` byte-identical SHA-256 parity on BOTH Base (`B`) AND Instruct (`I`)**!

Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5c_results_complete.json` (and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18a5c_fast_cached.py` for exact definitions) and produce:

1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5C_COMPLETE.md`:
   - Exact `3× R4` parity receipts (`script_sha256`, `B` SHA-256, `I` SHA-256, merged JSON SHA-256).
   - **Complete side-by-side Base (`B`) vs Instruct (`I`) tables** for ALL conditions:
     - `FP32` baseline (prose KL, NLL, PPL, logit norm `||z||_2`, mean entropy `H(p)`, mean `max p`; arithmetic `142`-prompt total & sub-bucket breakdown + mean margin).
     - Isolated `L24–27` (`ISO_L24_27_G3_VFP32`, `GFP32_V3`, `G2_VFP32`, `GFP32_V2`).
     - Equal-bit `E2` `L24–27` (`3.0 bpw`: `G3_V3`, `G4_V2`, `G2_V4`, `SURG_G4_24_26_V4_25_27`, `INV_V4_24_26_G4_25_27`; `4.0 bpw`: `G4_V4`, `G5_V3`, `G3_V5`).
     - `E3` (`L27 W_down`, `70/70` blocks) — **3-bit** (`0.65..1.00`), **2-bit Legacy (`0.65..1.00`)**, AND **2-bit Extended (`0.35..1.00`)** across `RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, `ACT_EGAMMA_CAL` (including mean `α`, boundary-pin counts, KL, NLL, PPL, `||z||_2`, `H(p)`, `max p`, arithmetic score, and margin!).
   - **5 Core Scientific Answers (strictly verified from the JSON — ZERO speculation or rounding errors!):**
     1. Does Instruct (`I`) replicate Base (`B`) on the double dissociation (`ISO_G2` vs `ISO_V2`), equal-bit `E2` (`G4_V2` vs `G3_V3` vs `G2_V4`, `INV` vs `SURG`), and `E3` (`L27 W_down` clipping)? Report every agreement AND every divergence honestly!
     2. **Unconstrained `0.35–1.00` 2-bit `L27 W_down` breakthrough:** Once freed from the `0.65` grid floor, what is the true optimal mean `α`, how many blocks still pin at `0.35`, how much further do KL/PPL/arithmetic improve over `RTN_MAX` AND over the `0.65` wall, and do `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, and `ACT_EGAMMA_CAL` finally separate?!
     3. **`2^{-2b}` bit-convexity barrier check:** Quantify prose KL vs arithmetic sensitivity ratio on BOTH `B` and `I` against the theoretical `>4:1` threshold (`(1/4+4)/2 = 2.125×`).
     4. **`ACT_EGAMMA_CAL` NLL-vs-KL paradox verdict:** Using the exact measured `||z||_2`, `H(p)`, `max p`, NLL, PPL, and KL across `B` and `I`, diagnose whether below-FP32 PPL is logit-norm / temperature damping (`||z||_2` shrinkage raising entropy/smoothing tail NLL while shifting distribution away from FP32!).
     5. **Mandatory `SOP-27` `T1–T4` False-Bedrock Sieve** (T1 prototype/grid-wall bug split, T2 basis/metric swap across `Frob / E-Gram / EΓ-Gram / Act-EΓ`, T3 dual/inversion flip `INV` vs `SURG` & Base vs Instruct, T4 explicit certified bedrock vs open boundary!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5C_COMPLETE.md` — strictly **`<= 18 lines`** with `B` & `I` `3× R4` SHAs, key `B` & `I` numbers across Isolated / E2 / E3 3b & 2b (`0.65` vs `0.35..1.00` extended!), `ACT_EGAMMA_CAL` norm/entropy verdict, and `T4` summary!
