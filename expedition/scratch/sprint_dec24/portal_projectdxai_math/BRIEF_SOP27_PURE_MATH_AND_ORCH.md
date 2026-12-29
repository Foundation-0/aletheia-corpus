# SOP-25 x SOP-27 Pure-Math & Verification-Orchestration Why-Peel: `ProjectDXAI/math` (`LPI-419`)

STRICT SCOPE (H4): Pure mathematics (combinatorics, quotient matroids, Lean 4 formal verification) and deterministic verification/context-orchestration systems ONLY. Do NOT touch ML, RL, quantization, inference, or neural network papers.

Primary source files (already cloned locally):
- Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/PROJECTDXAI_MATH_REPORT.md`
- Local repo clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math/`
  - Paper XXV & Paper XL (`papers/25_*`, `papers/40_offdiagonal_quotient_matroid_filtrations_and_shell_refutations/`)
  - Paper XL Lean bundle (`lean_bundle/offdiagonal_quotient_matroid_filtrations/`)
  - Paper V (`papers/05_*`, `Amnesic Orchestration` / `4-kernel` planted-fault Lean audit)

## Mandatory Protocol (SOP-25 Expectation-Mismatch Inversion + SOP-27 Recursive Why-Peel + T1-T4 Sieve)

Apply layer-by-layer Why-Peeling and the four-test False-Bedrock Sieve (**T1** prototype/bug vs structure, **T2** basis/metric/representation swap, **T3** dual/quotient/inversion flip, **T4** explicit true-bedrock certificate — or tag `FALSE_BEDROCK_SUSPECT`) to TWO frontier questions:

### Track 1: Quotient-Matroid Filtration Closure & Paper XXV Open Problem 6.4(1)
1. Read Paper XL's exact main theorems (`max(d_U+d_V, d_V+Phi^env_U, d_U+Phi^env_V) + r s_E + 2 r^2 >= r(2u_0+2v_0-e)`, Mode-0 `gamma <= 5 X_Z` closure + `gamma = 6 X_Z` sharpness, cubic-56 law `56 B^3 <= 9 h_Z (B + W_diff)^2`, and the 3 exact shell refutations) AND Paper XXV's Open Problem 6.4(1) vs 6.4(2).
2. Peel via T1-T4:
   - WHY did quotient-matroid filtrations (`K^m / W_{<=k}(S)`) close Open Problem 6.4(2) for ALL `r >= 1` while Open Problem 6.4(1) (derivation from representable matroids / exact representability bridge) remained open?
   - Isolate in ONE exact equation the missing structural hypothesis or obstruction separating Paper XL's abstract filtration axioms from representable matroids (Open Problem 6.4(1)).
   - Test with a small exact pure-Python (`int`/`Fraction`, `CUDA_VISIBLE_DEVICES=""`) probe whether Open Problem 6.4(1) admits a small counterexample, an exact sharpening, OR a clean proof strategy in `Init`-only Lean 4.37.1!
   - Also check whether Paper XL's `d_cl <= d_zfb <= d_cl + 1` or `cubic-56` law has any genuine non-trivial bridge to our `Foundation-0/math0` formalization portfolio (`QldpcHook`, `KrawtchoukZero`, `EIM-1`, `FMM` — strict Law 5: state `NONE` if no typed functor exists!).

### Track 2: Paper V (`Amnesic Orchestration`) & 4-Kernel Planted-Fault Lean Audit vs Aletheia
1. Read Paper V (`papers/05_*`) and `verifiers/verify_offdiagonal_matroid_4kernel.py` directly from `repo_math/`.
2. Peel via T1-T4:
   - Strip vocabulary (Stage A -> B): what is the EXACT mathematical/algorithmic mechanism behind `Amnesic Orchestration`'s `98.11%` edit recall `>500k` tokens and `54.8k -> 1.8k` Carry shedding, vs Aletheia's 5-slot Mind Crystals (`coordinator_crystal.md`) + `post_compaction_reanchor.py`?
   - What is the EXACT mechanism of their `4-kernel` planted-fault Lean audit (e.g., testing 5/5 planted faults — sorry injection, axiom injection, vacuity/false-statement, etc.) vs Aletheia's `leanchecker --fresh` + `audit-check`?
   - Identify **1 to 3 concrete, falsifiable, non-bloated engineering invariants** we can actually adopt into Aletheia (`aletheia-s168-velocity-engine`), each with a crisp kill gate!

## Deliverable
Write a crisp, dense SOP-27 certificate (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/SOP27_WHY_PEEL_PROJECTDXAI_MATH_PURE.md`
including:
- Layer-by-layer Why-Peel ladder for Track 1 & Track 2
- Explicit `T1 / T2 / T3 / T4` verdict table (every bedrock certified or tagged `FALSE_BEDROCK_SUSPECT`)
- Exact assessment of Paper XXV Open Problem 6.4(1): is it attackable for a genuine `Foundation-0/math0` breakthrough (`N1`/`N2`), or blocked by a provable obstruction?
- Concrete kill-gated upgrade spec for Aletheia's crystal/4-kernel audit pipeline.
