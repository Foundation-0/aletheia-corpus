# Frontier Strike 2A: Pure Lean 4 Proof of the LOP3-Parity-Thermometer Theorem
ALETHEIA-SCOPE: pure-lean

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2a_lop3_lean`.
This is 100% pure mathematics and formal verification in Lean 4 (Boolean algebra, Walsh-Hadamard transforms over Z/Q, symmetric/alternating group parity, Hamming covering codes, affine completions).

## Context (Read First!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/SUMMARY_WAVE1B.md` (Headline 1 & `000115` section) and inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/verify_lop3_and_splice_math.py` for the exact verified mathematical definitions.
Also inspect the current `Foundation-0/ramanujan` repo structure (and PR `#7` branch `feat/reversible-circuit-alternating-parity-wall`) in read-only mode so our new Lean 4 formalization integrates cleanly as a follow-up PR (`feat/lop3-parity-thermometer-lean`)!

## Exact Mathematical Theorems to Formally Prove in Lean 4 (ZERO Mathlib if feasible, or clean minimal core; 0 `sorry`, 0 `native_decide`, std-3 axioms ONLY, `leanchecker --fresh RC=0`!)
Wrap every `lake build` and `leanchecker` invocation in `flock /tmp/aletheia_lean_build.lock`!

1. **Theorem 1 — Exact Cubic-Weight-Sign Identity (`lop3_cubic_iff_odd_weight_iff_odd_lift`):**
   For every 3-variable Boolean truth table $f: \text{Fin } 8 \to \text{Bool}$ (representing $f: \mathbb{F}_2^3 \to \mathbb{F}_2$):
   - Its algebraic normal form (ANF) degree-3 coefficient $c_{111}(f) \in \mathbb{F}_2$ equals its Hamming weight mod 2 (`popcount(f) % 2`),
   - Which equals the parity/sign bit of its 4-wire controlled XOR-lift permutation $\pi_f \in S_{16}$ given by $(x, y) \mapsto (x, y \oplus f(x))$!
   - **Corollary 1a (Exact 128/128 Split):** Exactly 128 of the 256 truth tables have $c_{111}(f) = 1$ (odd lift $\notin A_{16}$), and 128 have $c_{111}(f) = 0$ (even lift $\in A_{16}$).
   - **Corollary 1b (Spectator Cancellation):** For any $n \ge 4$, lifting ANY permutation on 3 wires by acting as identity on $\ge 1$ spectator wire duplicates every transposition an even number of times, producing an EVEN permutation in $A_{2^n}$ (formally sealing the alternating-group parity wall!).
   - **Corollary 1c (4-Wire Odd Witness):** Give an explicit 2-gate + 1-temp-wire / 4-wire odd permutation swapping words `14 <-> 15` (`sign = -1`).

2. **Theorem 2 — Complete Walsh-Hadamard `WHT_3` Census & Tight Affine Covering Radius 2 (`affine_covering_radius_two_tight`):**
   - Formalize the exact integer Walsh-Hadamard transform $W_f(u) = \sum_{x \in \mathbb{F}_2^3} (-1)^{f(x) \oplus \langle u, x \rangle} \in \mathbb{Z}$ and Parseval's identity $\sum_{u \in \mathbb{F}_2^3} W_f(u)^2 = 64$ for all 256 tables $f$.
   - Prove the exact ANF degree census `(0, 1, 2, 3) = (2, 14, 112, 128)` and balanced count `70`.
   - Prove **Tight Covering Radius 2**: every one of the 256 truth tables lies within Hamming distance $\le 2$ of at least one of the 16 affine 3-input functions, AND there exists an explicit truth table (witness!) at Hamming distance $\ge 2$ from ALL 16 affine functions (so covering radius is EXACTLY 2!).

3. **Theorem 3 — Thermometer-Chain Unique Affine Completion (`thermometer_unique_affine_completion`):**
   - Let $T = \{000, 001, 011, 111\} \subset \mathbb{F}_2^3$ be the 4 legal codewords of a 3-threshold ordered thermometer chain (4 out of 8 states).
   - Prove that for EVERY partial Boolean function $g: T \to \mathbb{F}_2$ (all 16 possible threshold outputs on the chain), there exists a **UNIQUE** affine function $a(x) = c_0 \oplus c_1 x_1 \oplus c_2 x_2 \oplus c_3 x_3$ on $\mathbb{F}_2^3$ restricting to $g$ on $T$!
   - **Structural Consequence:** Any single-channel thermometer encoding lives entirely inside the 16-element degree-$\le 1$ affine subspace (even lift $\in A_{16}$), proving mathematically WHY cross-channel interaction is strictly necessary to reach degree-2/3 nonlinearities (and why cubic odd-parity gates appear ONLY once channels mix)!

4. **Bonus (if clean & fast): Clebsch $\mathbb{F}_2^4$ Induced-Matching Cut Spectrum (`1/32` best vs `3/64` pooled)** — prove the exact `5^1, 1^10, (-3)^5` adjacency spectrum on $\text{Cay}(\mathbb{F}_2^4, \{1,2,4,8,15\})$!

## Ship Directly to `Foundation-0/ramanujan`!
1. Build and verify in an isolated `/tmp/wt_ramanujan_lop3_lean` worktree (off `origin/main` so it merges cleanly without conflicting with PR `#7`!).
2. Verify `lake build` + `leanchecker --fresh` (under `flock /tmp/aletheia_lean_build.lock`) + zero `sorry` + zero `native_decide` + `#print axioms` showing ONLY `propext, Classical.choice, Quot.sound` (or even zero axioms if constructive!).
3. Include a crisp Dual-Layer (`LPI-306`: plain-English first-principles overview + exact mathematical/Lean receipts) `README.md` + SOP-27 Why-Peel, strictly obeying `apros` (zero internal IDs `LPI-*`/`SOP-*`/`EXP-Q*`/`KG-*`/`Track S*`, zero `/home/<user>` paths, zero secrets, zero em dashes `—`).
4. Push branch `feat/lop3-parity-thermometer-lean` and open a clean PR on `Foundation-0/ramanujan`! Remove `/tmp/wt_ramanujan_lop3_lean` cleanly after pushing.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2a_lop3_lean/SUMMARY_STRIKE2A.md` (`<=20L`) with exact PR URL, theorem list, axiom receipt, `leanchecker --fresh RC=0`, and file SHA-256s!
