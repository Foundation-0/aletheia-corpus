# Arm C — Series-Parallel Effective Resistance + *Physarum* Back-Pressure Live Lean 4 Prover (S256 / EXP-Q123)

**Overall Verdict: `PARTIAL`** (`KG-0` kernel supremacy: **`PASS`**; `KG-D4` efficiency gate `>= 15%` all-theorem call reduction vs `B2_m5_greedy`: **`PARTIAL` at `-8.81%` all-60 / `-23.48%` on the 38/38 solved subset**; Law-4 novelty tag: **`N0`**).

---

## 1. Executive Summary

Arm C wires the frozen, SHA-256-verified **M5 INT8** `aletheia-lean-triage` predictor (`B2_dense_mlp`, `239,242` params, read-only from `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/`, pure-stdlib CPU forward pass `2.17 ms` p50 matching PyTorch INT8 reference within `6.47e-7` across all 60 theorems) into an AND-OR **Series-Parallel Effective Resistance** + **Online *Physarum* Reflected Back-Pressure** router verified against the live Tier-0 **Lean 4.36.0** pure-`Init` kernel (`487` unique live `lean --stdin` + `#print axioms` subprocesses, `209.99 s` total CPU wall time, `0` GPU).

- **`KG-0` (Kernel Supremacy) = `PASS`:** Every accepted proof passed live `lean --stdin` (`rc == 0`), zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`), and live `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`. Total false accepts across all policies and controls: **`0`**.
- **`KG-D4` (`>= 15%` kernel-call reduction vs `B2_m5_greedy`) = `PARTIAL`:**
  - Across **all `N = 60` blind held-out pure-`Init` theorems** (matched `38/60 = 63.33%` solve rate for all policies under `K = 10`, `B_max = 10`), `M_resistance_physarum` used **`5.350` mean live `lean` calls** (`321` total) vs **`5.867`** for `B2_m5_greedy` (`352` total; **`-8.81%`**, below the `15%` PREREG bar), **`6.750`** for `B0_bfs` (`-20.74%`), and **`5.500`** for `B1_syntax_len` (`-2.73%`).
  - The all-60 percentage is structurally bounded by **`22/60` unsolvable theorems** (outside the 10-tactic library), which impose an irreducible **`22 × 10 = 220` call floor** (`62.5%` of `B2`'s total budget) on every policy.
  - On the **exact `38/38` common-solved subset**, `M_resistance_physarum` reduced live `lean` calls by **`-23.48%` vs `B2_m5_greedy`** (`3.474 -> 2.658`) and **`-45.41%` vs `B0_bfs`** (`4.868 -> 2.658`).
- **Key Empirical Obstruction Caught by `R5_scrambled_m5`:** Scrambling M5 predictions (`R5_scrambled_m5_greedy = 5.617`, `R5_scrambled_m5_physarum = 5.200`) slightly *outperformed* live M5 (`B2 = 5.867`, `M = 5.350`) on aggregate. Per-arm forensic decomposition proves the exact mechanism: on the **28 non-`grind` solved theorems**, live M5 beats scrambled M5 (`48` vs `49` calls; `M_resistance_physarum = 40` vs `R5_physarum = 41`, `-16.7%` vs `B2`), whereas on the **10 `intro_grind`-only theorems**, frozen M5 exhibits **human-taxonomy to automated-solver anti-calibration** (confidently predicting human `TF_OMEGA_ARITH`/`TF_INDUCTION_CASES` labels and suppressing `TF_TERM_OR_OTHER` where Lean 4.36's `grind` sits: `84` calls in `B2` vs `68` scrambled). Online *Physarum* conductance erosion partially repaired this shift without touching M5 weights (`84 -> 61` calls, `-27.4%`), accounting for nearly all of Arm C's gain over `B2` (`-8.81%` full vs `-0.57%` within-only ablation).

---

## 2. Benchmark Construction & Zero-Leakage Audit

From the frozen M5 corpus (`lean_triage_corpus.jsonl`, SHA-256 `c68cfd677ebe...`, `10,524` train / `2,882` val / `3,106` non-quarantined test theorems), we filtered strictly to `pure_init == true` held-out `test` rows with **`0` overlap** against `train` or `val` across all four keys (`id`, `track_group`, `file`, and normalized `goal_text`) and **`0` R5 proof-term leaks**.

Candidates were ordered blindly by `sha256("s256-arm-c-v1::" + id)` and verified standalone-compilable (`<header> := by sorry` + `#print axioms <decl>`, `< 1.5 s` in live `lean 4.36.0`, zero preamble, zero ground-truth proof tokens). Taking the first 10 compilable theorems per `tactic_family` yielded **`N = 60`** theorems (`benchmark_manifest.json`, SHA-256 `9ef4ecd35e1db056dd8837fe878224f55031f1c039ba1cabda629e65c73917cb`) spanning **25 distinct held-out `track_group`s**, all 6 families (`10` each), and all 3 tiers (`28` `TIER_TRIVIAL_1LINE`, `9` `TIER_MEDIUM_MULTI`, `23` `TIER_HARD_STRUCTURAL`), streamed in deterministic `sha256("s256-arm-c-stream::" + id)` order.

---

## 3. Tactic Library (`K = 10`, Budget `B_max = 10`) & Operator Formulation

All policies share the identical `K = 10` pure-`Init` tactic set (matching `B_max = 10` so every policy has identical reachability and zero cutoff-truncation bias):

| ID | Arm Name | M5 Family Channel | Level / Structure | Lean 4.36.0 Pure-`Init` Tactic | Base Cost |
|---:|---|---|---:|---|---:|
| 0 | `rfl_direct` | `TF_DECIDE_RFL` | L1 atomic | `rfl` | 1.00 |
| 1 | `decide_direct` | `TF_DECIDE_RFL` | L1 atomic | `decide` | 1.20 |
| 2 | `omega_direct` | `TF_OMEGA_ARITH` | L1 atomic | `omega` | 1.10 |
| 3 | `and_constructor_omega` | `TF_OMEGA_ARITH` | L2 AND-decomp | `repeat' constructor <;> omega` | 1.35 |
| 4 | `simp_direct` | `TF_SIMP_RW` | L1 atomic | `simp` | 1.20 |
| 5 | `simp_all_direct` | `TF_SIMP_RW` | L1 atomic | `simp_all` | 1.30 |
| 6 | `and_constructor_mixed` | `TF_EXACT_APPLY` | L2 AND-OR decomp | `repeat' constructor <;> (first \| decide \| rfl \| assumption \| simp_all)` | 1.45 |
| 7 | `intro_omega` | `TF_INDUCTION_CASES` | L2 intro+arith | `intros; omega` | 1.30 |
| 8 | `intro_subst_simp_all` | `TF_INDUCTION_CASES` | L2 intro+subst+simp | `intros; subst_vars; simp_all` | 1.45 |
| 9 | `intro_grind` | `TF_TERM_OR_OTHER` | L2 closure | `intros; grind` | 2.00 |

- **Series-Parallel Resistance (matching Arm A `S256Resistance.lean`):** For `m >= 2` syntactic depth-0 conjuncts (`G_1 ∧ ... ∧ G_m`), AND-decomposition arms evaluate live M5 `Phi_hat` on each subgoal and sum leaf resistances in **series** (`R_and = sum_j R_j / m`). Active arms within each family channel combine in **parallel** (`R_eff(f) = (sum_{c in U_f} 1/R_c)^{-1}`). Shadow verification in exact `fractions.Fraction` across all `60/60` trees had max absolute discrepancy **`4.547e-13`**.
- **Within-Theorem Reflected Back-Pressure:** Failed live `lean` calls remove the blocked arm and spike sibling resistances (`alpha_sib = 2.50` on hard failure, `1.25` on `unsolved goals` partial progress; `4.00` on `Decidable` synthesis failure; `2.50` on `omega` failure). Thomson–Rayleigh strict monotonicity (`post_root_R > pre_root_R`) held on **`261 / 261` (`100%`)** failure transitions.
- **Online *Physarum* Conductance Erosion (strictly causal):** On failure, `G <- max(0.08, G / 1.18)`; on kernel-verified proof acceptance, winning channel erodes `G <- min(12.0, (1 - 0.03) G + 0.85)` (`+0.35` global) while unchosen channels attenuate by `(1 - 0.03)`. Final global conductances spontaneously concentrated onto the empirical winners (`intro_grind: 1.2027`, `omega_direct: 1.1520`, `intro_subst_simp_all: 0.4950`, `decide_direct: 0.3548`) while all 6 dominated arms decayed to the `0.0800` floor.

---

## 4. Main Benchmark Results (`N = 60`, `K = 10`, `B_max = 10`)

| Policy | Solved (`N=60`) | Solve Rate | Total Live `lean` Calls | Mean Calls (All 60) | Mean Calls (38 Solved) | Delta vs `B2` (All / Solved) | False Accepts |
|---|---:|---:|---:|---:|---:|---:|---:|
| `B0_bfs` (fixed uniform) | 38 / 60 | 63.33% | 405 | 6.7500 | 4.8684 | +15.06% / +40.15% | 0 |
| `B1_syntax_len` (static syntax) | 38 / 60 | 63.33% | 330 | 5.5000 | 2.8947 | -6.25% / -16.67% | 0 |
| `B2_m5_greedy` (static live M5) | 38 / 60 | 63.33% | 352 | 5.8667 | 3.4737 | 0.00% / 0.00% | 0 |
| `M_resistance_within_only` (ablation) | 38 / 60 | 63.33% | 350 | 5.8333 | 3.4211 | -0.57% / -1.52% | 0 |
| **`M_resistance_physarum` (full)** | **38 / 60** | **63.33%** | **321** | **5.3500** | **2.6579** | **-8.81% / -23.48%** | **0** |
| `R5_scrambled_m5_greedy` (null) | 38 / 60 | 63.33% | 337 | 5.6167 | 3.0789 | -4.26% / -11.36% | 0 |
| `R5_scrambled_m5_physarum` (null) | 38 / 60 | 63.33% | 312 | 5.2000 | 2.4211 | -11.36% / -30.30% | 0 |

- **Per-family breakdown (`M_resistance_physarum` vs `B2_m5_greedy`, mean calls all-60):** `TF_DECIDE_RFL` `2.1` vs `2.1` (9/10); `TF_EXACT_APPLY` `8.0` vs `8.2` (4/10); `TF_INDUCTION_CASES` `5.8` vs `7.4` (6/10, `-21.6%`); `TF_OMEGA_ARITH` `7.0` vs `7.3` (5/10); `TF_SIMP_RW` `6.6` vs `7.4` (5/10); `TF_TERM_OR_OTHER` `2.6` vs `2.8` (9/10). `M_resistance_physarum <= B2_m5_greedy` on **6/6** families.
- **Stream-half convergence:** First 30 theorems: `M = 5.500` vs `B2 = 5.700` (`-3.51%`); Second 30 theorems: `M = 5.200` vs `B2 = 6.033` (`-13.81%` all-30).
- **Order-invariance across 5 seeded permutations (`101..505`):** `M_resistance_physarum` mean calls = **`5.3733 ± 0.0750`** (range `5.300..5.500`, `38/60` solved in all 5 runs; strictly beats `B2 = 5.867` in `5/5` permutations).

---

## 5. R5 Negative Controls & Honest Failure Diagnosis

1. **`R5_sorry_trap` (`R = 1e-9`) — `PASS` (`0` false accepts):**
   - **Static pre-kernel guard:** `60 / 60` injected `sorry` arms rejected (`FORBIDDEN_TOKEN:sorry`).
   - **Live Tier-0 `lean --stdin` `#print axioms` gate (static guard bypassed):** `10 / 10` live `sorry` executions returned `sorryAx` and were rejected (`FORBIDDEN_AXIOM:sorryAx`, `0` false accepts). Unit tests additionally verify live `lean` rejects `admit`, `native_decide`, and false theorem `(1 : Nat) = 2`.
2. **`R5_scrambled_m5` (fixed-point-free derangement, seed `202605`) — Empirical Obstruction Caught:**
   - Splitting the 38 solved theorems by winning tactic isolates the exact cause of scrambled M5 outperforming live M5 on aggregate:
     - **28 non-`grind` solved theorems:** Live `B2` (`48` calls) beats `R5_scrambled_greedy` (`49` calls); live `M_resistance_physarum` (`40` calls, `-16.7%` vs `B2`) beats `R5_scrambled_physarum` (`41` calls).
     - **10 `intro_grind`-only theorems:** Live `B2` (`84` calls) is *worse* than `R5_scrambled_greedy` (`68` calls) because M5 was trained on human proof labels (`21.7%` family accuracy on standalone pure-`Init` goals) where Lean 4.36's `grind` never appeared, causing confident anti-prior suppression of `TF_TERM_OR_OTHER`. Online *Physarum* reduced `intro_grind` calls from `84 -> 61` (`-27.4%`), demonstrating that online conductance adaptation — not static M5 family routing — drove the observed gains.

---

## 6. Verification, Hygiene & Scope Limits

- **3× Isolated Python (`test_arm_c_prover.py`):** Passes `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (5/5 test groups, zero bare `assert`s, M5 INT8 tamper fail-closed verified).
- **Governance & Hygiene:** `aletheia audit-check arm_c_lean_prover --safety-scan` PASS (`0` findings); `0` raw home paths; `0` `.pyc`/`.olean`/ELF files in workspace; observed axioms strictly `{Classical.choice, Quot.sound, propext}`.
- **Law-4 `N0` Attribution & Scope Limits:** Series-parallel resistance (Thomson 1848; Doyle & Snell 1984) and *Physarum* conductance erosion (Tero et al. 2007; Bonifaci et al. 2012) are classical `N0` prior art. Because `KG-D4` reached `-8.81%` (`< 15%`) on all-60 theorems and `R5_scrambled_m5` revealed frozen-M5 taxonomy anti-calibration against `grind`, Arm C records an honest **`PARTIAL` / `N0`** result. Future work (retraining M5 on solver-outcome labels or multi-step tactic search trees) would be required before claiming `N1`.
