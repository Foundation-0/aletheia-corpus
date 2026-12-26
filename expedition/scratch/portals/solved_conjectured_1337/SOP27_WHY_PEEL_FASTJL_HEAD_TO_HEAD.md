# SOP-27 Why-Peel: Fast JL Head-to-Head (`LPI-199`, Ours `5b4563d3` vs `1337isnot1337` PR `#2580`)

## Surprise (`SOP-25`)
`1337isnot1337/solved-conjectures` PR `#2580`'s written proof uses 9 amplification layers (`3/2` factor), yet its Lean 4 formalization (`Powers.next` / `lift_profile`) **independently** collapsed to **6 layers** (`8→15→29→57→113→225→449` on grid `1/1024`, giving `449/1024 ≈ 0.4385 > 1/4`), matching our own independent `9 → 6` collapse (`993/4096 → 1985/4096`, `δ = 1/4096`).

## Four-Test False-Bedrock Sieve (`T1–T4`)
- **T1 (Prototype/capacity split):** Not an artifact of grid resolution (`1/1024` vs `1/4096`). Both grids clear `1/4` at step 6 and fail at step 5.
- **T2 (Basis/representation swap):** Writing `a_{n+1} = 2 a_n - δ` with initial base `a_0 = 1/128 = 2^{-7}`, closed form is `a_k = 2^k a_0 - (2^k - 1) δ = 2^{k-7} - (2^k - 1) δ`.
- **T3 (Dual/inversion flip):**
  - At `k = 5`: `a_5 = 1/4 - 31 δ < 1/4` for **every** `δ > 0` (universal impossibility wall `five_step_rat_wall`, already Lean-proved in `5b4563d3` for any rational sequence with `a_0 ≤ 1/128` and `a_{n+1} < 2 a_n`).
  - At `k = 6`: `a_6 = 1/2 - 63 δ > 1/4 ⟺ 63 δ < 1/4 ⟺ δ < 1/252`.
- **T4 (True-bedrock certificate):** Exact rational threshold **`δ < 1/252`** certifies why *every* sub-doubling scheme with `a_0 = 1/128` and linear loss `0 < δ < 1/252` (including both `#2580`'s `δ = 1/1024` and our `δ = 1/4096`) hits the exact same unique optimal depth **`k* = 6`**. To reach `k = 5`, an amplification operator would have to break the squaring bound `q ↦ 2q²` (i.e., exceed factor `2` per layer or start above `1/128`).

## Actionable Outcome
Verdict `COMPLEMENTARY_BOTH`:
1. `#2580` owns the full end-to-end Mathlib embedding/RIP theorem chain (67 modules, MIT).
2. Our `5b4563d3` owns the 4.57s Pure-`Init` 5-step impossibility wall (`five_step_rat_wall`, `five_step_grid_le_993`) and sharper `δ = 1/4096` amplification, proving `k* = 6` is exact rather than accidental.
3. Next: wait for `#2580` CI (`prebuild-2/3` + final axiom replay) & conflict resolution; then open an `LPI-196` Claim Issue + non-colliding companion PR on `solved-conjectures` AND integrate `#2580`'s MIT end-to-end architecture reference/upgrade into `Foundation-0/math0#290` with full attribution.
