# Assignment: Mixed-Precision MoE Router-Pinning Leverage Bound & Discontinuous Top-k Swap-Cliff Theorem
Working repo: `/tmp/work_lpi58_4_weft` (`Moissanite-Labs/weft`).
Create branch `feat/moe-router-pinning-leverage-bound` off `HEAD` and place all new files cleanly inside `studies/moe-router-pinning-leverage-bound/` (do NOT modify root files or existing workflows).
Work efficiently (keep Lean file crisp <= 350 lines, 1 clean lemma per theorem, build & test cleanly within budget).

## Scientific Core (Exact MoE Mixed-Precision Sensitivity & Swap-Cliff Separation)
Sparse Mixture-of-Experts (MoE) models concentrate >99% of weights in expert FFNs while routing flows through a tiny `mlp.gate` router (<0.5% of weights). Quantizing the router uniformly alongside experts triggers discontinuous top-k expert swap cliffs (`O(1)` output jumps), whereas pinning the router at high precision (`BF16`/`Q8_0`) adds negligible amortized bit overhead (`< 0.01 bpw`) while confining error to continuous linear expert quantization noise.
Build and independently verify three exact rational/integer modules:
1. **Amortized Bit-Budget Overhead Law (Universal Cleared-Denominator Rational Bound):**
   - Given router parameter count `P_r > 0`, expert count `P_e > 0`, router bitwidth `b_r >= b_e > 0`, effective bitwidth is `b_eff = (P_r * b_r + P_e * b_e) / (P_r + P_e)` and overhead is `Delta_b = (b_r - b_e) * P_r / (P_r + P_e)`.
   - Prove universally over `Int`/`Nat` that `Delta_b * (P_r + P_e) = (b_r - b_e) * P_r`, `b_e <= b_eff <= b_r`, and whenever `P_e >= K * P_r`, `Delta_b * (K + 1) <= (b_r - b_e)`.
   - Instantiate on realistic `E = 256` sparse MoE ratios (`P_r = 256 * 2048 = 524,288`, `P_e = 256 * 3 * 2048 * 768 = 1,207,959,552`, ratio `1 : 2304`): pinning `b_r = 16` (`BF16`) with `b_e = 3` adds exact amortized overhead `13 / 2305 ≈ 0.00564 bpw < 0.01 bpw`!
2. **Top-k Margin Non-Swap Theorem vs Discontinuous Swap-Cliff Witness:**
   - Prove universally over exact integer scores: if `s_in - s_out >= gap` (`gap > 0`) and quantized scores satisfy `|q_in - s_in| <= eps` and `|q_out - s_out| <= eps` with `2 * eps < gap`, then `q_in > q_out` STRICTLY (`0` routing flips across ALL top-k pairs!).
   - Prove universally that when the top-k active set is unchanged (`0` flips), output error is strictly bounded linearly by weighted expert error `|y_q - y| <= sum_i w_i * eps_e`.
   - Construct exact **Uniform vs Router-Pinned Separation Benchmark (`64` synthetic top-8/256 MoE tasks, exact `Fraction`/`int`):**
     - Uniform coarse quantization (`eps_r >= gap / 2`) causes `>= 256/512` expert swaps and a `>= 50x` worst-case output error cliff (`O(1)` orthogonal expert substitution!).
     - Router-pinned mixed precision (`b_r = 16, b_e = 3`, overhead `13/2305 bpw`) causes **`0/512` expert swaps** with bounded continuous output error!
3. **Volatile Floating-Point Near-Tie Cliff Negative Control:**
   - Include a volatile `binary64` negative control at `2^{54}` scaling showing a near-tie score flip (`winner_exact = 1` vs `winner_f64 = 0`) while exact integer margin checks preserve the winner.

## Mandatory 4-Language Independent Verification (ZERO Vacuity!)
1. **Pure-`Init` Lean 4.36.0 (`studies/moe-router-pinning-leverage-bound/lean/MoeRouterPinningCert.lean`, crisp <= 350 lines!):**
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`, ZERO literal `9=9` tautologies!).
   - Prove `>= 28` genuinely universally quantified theorems over `Int`/`Nat`: amortized bitwidth convexity `b_e * (P_r+P_e) <= P_r*b_r + P_e*b_e <= b_r * (P_r+P_e)`, overhead decay `P_e >= K*P_r -> (b_r-b_e)*P_r * (K+1) <= (b_r-b_e)*(P_r+P_e)`, strict margin preservation `s_in - s_out >= gap -> |q_in-s_in| <= eps -> |q_out-s_out| <= eps -> 2*eps < gap -> q_in > q_out`, swap-cliff separation inequality, and exact `13/2305 < 1/100` bound!
   - Include `#print axioms <thm>` for EVERY theorem — every single one must report `[]`.
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh MoeRouterPinningCert` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`python/verify_moe_pinning.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 64` forged certificates across `>= 6` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent Strict C11 Verifier (`src/moe_pinning_cert.c`):**
   - Independently recomputes ALL 64 top-8/256 MoE tasks, bit-budget fractions, swap counts, error cliffs, and `>= 64` mutant rejections from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark checks/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & Ship PR:**
   - Include `check.sh`, `.gitignore` (ignoring `.lake/`), and concise technical `STUDY.md` (ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, compiled binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/moe-router-pinning-leverage-bound --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/moe-router-pinning-leverage-bound`, push to `origin` (`Moissanite-Labs/weft`), open PR via `gh pr create`, and check `gh pr checks`.
   - Write a compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_QWEN_LPI58_4_WEFT_MOE_PINNING_DEC13.md` and remove `/tmp/work_lpi58_4_weft` after verified push.
