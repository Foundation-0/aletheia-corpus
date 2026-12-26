# Brief: SOP-25 x SOP-27 Why-Peel + Exact 3-Term Cross-Term Test on `SiliQuant E1` Kill (`LPI-345` / `LPI-347`)

CPU-only. ZERO GPU usage. ZERO Claude (H4 strictly enforced). Scratch-only (zero edits to `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`).

## Target
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/{verify_e1_ridge.py,STAGE1_VERDICT.json,E1_RIDGE_RECEIPT.md}` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/SOP27_WHY_PEEL_PAST_VALUE_CLOSURE.md`.

## Core Expectation Mismatch (SOP-25)
In Stage-1 `verify_e1_ridge.py`:
- Exact-$\mathbb{Q}$ verified `3,201/3,201` checks for the 2-term transported-covariance ridge law $R(a) = (Aa^2 + B)/(1+a)^2$, $a_* = B/A$ (`5/7` vs `5/3`).
- Yet on real pinned SiliQuant H64 + native E8 PC-WSC quantization fixtures, BOTH scalar and spectral `B/A` **lost 12/12 times** to the best sign-blind magnitude-only proxy in anti-aligned and mixed regimes (and `Scrambled B/A` beat `B/A` on anti-aligned!), while tying magnitude-only to 9 decimal places on aligned!
- Key clue in `E1_RIDGE_RECEIPT.md`: **`Held-out signal/error correlations across anti/mixed range from -0.13432 to -0.07492.`**

## Mandatory 4-Test False-Bedrock Sieve (SOP-25 x SOP-27)
1. **T1 (Prototype / Sign / Cross-Term / Bug Split):**
   - Inspect `verify_e1_ridge.py` line-by-line to decompose the EXACT held-out MSE as a function of $a$ into its exact quadratic numerator $A a^2 + 2 C a + B$ over $(1+a)^2$ (or exact spectral sum over modes $k$).
   - Verify whether (a) the 2-term formula omitted the nonzero signal-quantizer-error cross-term $2Ca$ induced by E8 PC-WSC rounding/clipping ($\rho \in [-0.134, -0.075]$), (b) there was a sign inversion in how $A$ and $B$ were estimated on anti-aligned poles, or (c) both!
2. **T2 (Basis / Formula Swap — Exact 3-Term Cross-Term Ridge Law):**
   - Derive the exact 3-term rational law for $R(a) = \frac{A a^2 + 2 C a + B}{(1+a)^2}$:
     - Exact derivative $\frac{dR}{da} = \frac{2[(A - C)a - (B - C)]}{(1+a)^3}$, stationary point $a_*^{\text{cross}} = \frac{B - C}{A - C}$ (plus boundary check at $a \ge 0$), and exact excess-risk identity $R(a) - R(a_*^{\text{cross}})$.
   - Verify the exact-$\mathbb{Q}$ algebraic identity (`fractions.Fraction`) AND test calibration-estimated $a_*^{\text{cross}}$ (strictly from calibration set, ZERO peeking at held-out!) on the EXACT SAME 3-seed × 3-pole SiliQuant H64 + E8 PC-WSC fixture + matched scrambled-sign null controls!
3. **T3 (Dual / Quotient / Inversion Flip):**
   - Check whether the calibration-estimated 3-term cross-term ridge $a_*^{\text{cross}}$ (scalar & spectral) now STRICTLY BEATS ALL fixed-damping, magnitude-only proxy, 2-term `B/A`, and scrambled-sign null arms across anti-aligned and mixed regimes — OR if calibration-vs-heldout estimation noise on $C$ creates an exact finite-sample variance threshold!
4. **T4 (True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`):**
   - Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/verify_e1_peel_q.py` and verify byte-identical stdout across `3x -I -B`, `-I -O -B`, and `-I -B -W error`.
   - Give an honest Law-4 verdict: did the 3-term quantizer-cross-term law (`(B-C)/(A-C)`) unlock a real `PROMOTE_TO_STAGE2` win for `Moissanite-Labs/quant`, or certify the exact obstruction?

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/verify_e1_peel_q.py` (3-mode verified).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/SOP27_WHY_PEEL_SILIQUANT_E1.md`.
3. Mark the cluster peeled:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled sprint_dec24_siliquant_e1_ridge_probe__surprise`
4. Concise receipt (`<=25 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/PEEL_E1_RECEIPT.md`.
