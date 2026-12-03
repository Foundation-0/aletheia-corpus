# Brief: exp-p393-p395-cgls-grind (`EXP-P393-P395-CGLS-GRIND-EXACT` — Lean 4.36.0 `grind` Pure-`Init` Axiom Tomography + Exact-$\mathbb{Q}$ CGLS Monotonicity & Co-Timed Thermal Cancellation)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Context & Strict Licensing
Read `$HOME/Projects/expedition/scratch/PORTAL_393_395_REPORT.md` (`<=120L` slices via `rg -n`). Strictly respect `license:null` quarantine on `P395`'s 33 un-licensed repos; derive ALL Lean 4.36.0 files and exact-$\mathbb{Q}$ verifiers 100% clean-room from first principles.

## Scientific Convergence & Falsifiable Hypotheses (`studies/p393_p395_cgls_grind/`)
Bridging **`P393` (Sakana AutoDiscoLS: Co-Timed Anchor, TAU Ladder, L3 CGLS)** ⊗ **`P398` (Radical AI `1.6x` thermal spread)** ⊗ **`P395` (`lluiseriksson` Lean 4.36.0 `grind`/`Int.decLe`/`decide`)** ⊗ **`wc-spec` Round 05** ⊗ **`wc-opti` Benchmark Rigor**:

1. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked before scripts):**
   - **Part A — Live Lean 4.36.0 `grind` vs `omega` vs `decide` vs `Int.decLe` Pure-`Init` Axiom Tomography (`wc-spec` Round 05 Direct De-Risking!):**
     - **Falsifiable Question:** `wc-spec` requires STRICT Pure-`Init` Lean 4.36.0 proofs (`0` Mathlib, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`). Does Lean 4.36.0's built-in `grind` tactic stay choice-free on decidable `Nat`/`Int`/`QRat`/algebraic/inductive goals, OR does `grind` silently inject `Classical.choice` / `propext` / `Quot.sound` (causing silent rejections if used in `wc-spec` Round 05)?!
     - Construct a clean-room **`30`-theorem Pure-`Init` Lean 4.36.0 diagnostic suite** spanning `T1` (`Nat`/`Int` linear), `T2` (`QRat` field/order, `Nat`/`Int` quadratics, `Div`/`Mod`, inequalities, induction, finite sums), `T3` (Riccati/algebraic/orthogonal identities), and `T4` (structures/propositions).
     - Test EVERY theorem across **4 solver strategies** (`omega`, `decide`, `grind`, and explicit constructive/ring/calc proofs), inspect exact `#print axioms` + `leanchecker` output for each strategy, and produce an exact, deterministic **Lean 4.36.0 Tactic × Axiom Compatibility Matrix** (proving exact safe vs unsafe boundaries for `wc-spec` Round 05 teacher generation & RL prompt templates!).
     - Ensure the final `Spec.lean` + `VerifyAxioms.lean` builds cleanly with `lake build` + `leanchecker RC=0` and **0 `Classical.choice` / `Lean.ofReduceBool` / `Lean.trustCompiler`** (keeping any `grind`-leaks in a dedicated quarantined/negative-control `.lean` test harness invoked by `verify_p393_p395.py` so the main verified `Spec.lean` is 100% Pure-`Init` axiom-clean!).
   - **Part B — Exact-$\mathbb{Q}$ & Pure-`Init` Lean 4.36.0 CGLS Residual Monotonicity & Co-Timed Paired-Anchor Drift Cancellation (`P393` ⊗ `P398` ⊗ `wc-opti`):**
     - Prove in Pure-`Init` Lean 4.36.0 (`0` Mathlib, `0` choice/sorry):
       1. **Exact 1-Step CGLS Optimal-Step Energy Decrease:** For any rational/integer residual vector `r` and nonzero search image `q = A p` (`||q||^2 > 0`), cleared-denominator proof that the exact line-search step `alpha = <r, q> / ||q||^2` strictly satisfies `||r - alpha q||^2 * ||q||^2 = ||r||^2 * ||q||^2 - <r, q>^2 <= ||r||^2 * ||q||^2`, with strict decrease iff `<r, q> != 0` and exact optimality `||r - alpha q||^2 <= ||r - t q||^2` for ALL `t`!
       2. **Exact Co-Timed Paired-Anchor Thermal Drift Cancellation (`P393` ⊗ `P398`):** Prove algebraically that under multiplicative thermal/clock scaling `s_k > 0` (`t_A(k) = s_k * T_A`, `t_B(k) = s_k * T_B`, modeling `P398`'s `1.6x` GPU thermal spread!), the co-timed ratio `t_A(k) / t_B(k) = T_A / T_B` is **exact-invariant** (`0` drift!), and under additive linear drift `d_k = d_0 + m*k`, the ABBA palindromic paired difference `(A_1 - B_1) + (A_4 - B_4) - ...` (connecting `P393` co-timed anchor + `P396` ABBA `f_clk`!) annihilates BOTH constant offset `d_0` AND linear slope `m` identically (`= 0`)!
     - Verify numerically via exact `fractions.Fraction` + deterministic synthetic `1.6x` thermal-drift benchmark (comparing naive sequential A-then-B vs interleaved ABAB vs palindromic ABBA co-timing + R5 negative controls where true speedup is `1.0x` vs `1.25x`!).

## Rigor & Verification Gates
- Directory: `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/` (`lakefile.toml` with `0` packages, `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_p393_p395.py`, `test_p393_p395.py`, `results.json`, `REPORT.md`).
- Live Lean 4.36.0 `lake build` + `leanchecker RC=0`, `#print axioms` strictly `Init.*` on `Spec.lean`.
- `3x -I -B` bit-identical (`single-thread BLAS`, RSS/wall to `stderr`, `r4=1/1`, `0` bare `assert`s, strict JSON `type(x) is int`, `>=15` R5 controls), `aletheia mutate` `100%` kill rate on `verify_p393_p395.py`, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --prereg-check --lean-audit` (`0` findings).
- Write receipt `$HOME/Projects/expedition/scratch/P393_P395_CGLS_GRIND_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, Lean thm count, `grind` axiom tomography verdict, CGLS/ABBA verdicts, `mutate` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
