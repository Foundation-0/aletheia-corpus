# Brief: exp-p400-beckmann-bbp (`EXP-P400-BECKMANN-BBP-EXACT` — Discrete Beckmann-Hodge-Farkas Duality + Exact BBP Spectral Overfitting Gate in Pure-`Init` Lean 4.36.0 & Exact-$\mathbb{Q}$)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Context & Strict Licensing
Read `$HOME/Projects/expedition/scratch/PORTAL_399_401_REPORT.md` (`<=120L` slices via `rg -n`). Note `FlorentinCDX/Beckmann-Transport-Models` & `FlorentinCDX/rmt-early-stopping` are MIT (while `BTM-website` + 18 other repos are `license:null` QUARANTINE — zero reuse from quarantined repos!). Derive ALL Lean theorems and exact-$\mathbb{Q}$ verifiers 100% clean-room from first principles.

## Scientific Convergence & Falsifiable Hypotheses (`studies/p400_beckmann_bbp_exact/`)
Bridging **`P399–P401`** (`Beckmann Transport Models`: `div(nu b) = mu0 - mu1`, `b · grad T = 0`, `b · grad tau = -1`, `Eq. 15` $W_1$/Farkas; sibling `rmt-early-stopping` BBP phase transition `2604.18450`) ⊗ **`quotient-lp-bounds`** ⊗ **`transverse-interp`** (`curl = 0` / spectral gauge) ⊗ **`wc-spec`** (fixing R03's `149`-step SFT overfitting via principled spectral early stopping!):

1. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked before scripts):**
   - **Part A — Exact Discrete Beckmann–Kantorovich–Hodge–Farkas Duality (Pure-`Init` Lean 4.36.0 + Exact `fractions.Fraction`):**
     - Formalize finite directed graph incidence operator `B` (discrete divergence `div f` & discrete gradient `grad phi = B^T phi`), discrete Beckmann flux equation `div f = mu0 - mu1`, and `1`-Lipschitz potential `|phi_u - phi_v| <= 1` in **Pure-`Init` Lean 4.36.0** (`0` Mathlib, `0` sorry/admit/axiom, `#print axioms` strictly `Init.*`, `leanchecker RC=0`).
     - Prove universal exact theorems (over arbitrary finite edge/vertex lists or arbitrary `n` via `Int`/`Rat` without finite-instance-only hacks!):
       1. **Exact Conservation Obstruction (`div` Kernel):** `sum_v (div f)_v = 0` identically for ALL edge flows `f`, so `sum_v mu0_v != sum_v mu1_v` proves impossibility of ANY Beckmann transport solution!
       2. **Exact Discrete Hodge Orthogonality (`grad ⊥ ker(div)`):** For ANY cycle `c` with `div c = 0` and ANY potential `phi`, `<grad phi, c> = 0` identically — the exact discrete counterpart of `P400` curl-free potential vs divergence-free circulation (`transverse-interp` bridge!).
       3. **Exact Weak Duality & Complementary-Slackness Tightness (Discrete `Eq. 15` / `b · grad tau = -1`):** For any feasible Beckmann flow `div f = mu0 - mu1` and any `1`-Lipschitz potential `|phi_u - phi_v| <= 1`, prove `sum_e |f_e| >= sum_v phi_v (mu0_v - mu1_v)`, with **exact equality if and only if** every active edge saturates `phi_u - phi_v = sign(f_e)` (exact discrete `b · grad tau = -1` saturation!).
       4. **Exact Primal-Dual Transport Instances:** Verify exact rational strong duality (`primal L1 Beckmann cost == dual Kantorovich potential value`) on nontrivial multi-cycle graphs (path, cycle, grid, bridge graph) + verify exact cycle-subtraction improvement when a flow has nonzero curl!
   - **Part B — Exact-$\mathbb{Q}$ BBP Phase-Transition Algebra & Spectral Early-Stopping Gate `G10_BBP` (Lean 4.36.0 + Synthetic LoRA Overfitting Benchmark):**
     - Prove exact cleared-denominator polynomial theorems in Pure-`Init` Lean 4.36.0 for the Baik–Ben Arous–Péché (BBP) phase transition (`gamma > 0`, `theta > 0`):
       1. **Supercritical Separation Identity:** `(1 + theta)(theta + gamma) - theta * (1 + s)^2` (with `s^2 = gamma`, `s > 0`) factors identically as **`(theta - s)^2 * ...` → strictly `> 0` iff `theta != s`**, and monotonic spike emergence strictly for `theta > s` (`lambda_out(theta) - lambda_+(gamma) = (theta - s)^2 * (1 + s/theta)` in cleared exact form!).
       2. **Subcritical Sticking & Overlap Positivity:** Exact cleared rational proof of BBP eigenvector overlap `1 - gamma / theta^2 > 0 <=> theta^2 > gamma` and exact monotonic sensitivity `d(lambda_out)/d(theta) > 0` for `theta > sqrt(gamma)`.
     - Build a deterministic exact-$\mathbb{Q}$ / fixed-seed **LoRA Weight-Delta Spectral Early-Stopping Benchmark** (modeling `wc-spec` R03's `149`-step overfitting: low-rank true task signal + isotropic/heavy-tailed memorization noise growing with step `t`) comparing:
       - Training loss (which monotonically drops into overfitting — fails!),
       - **BBP Supercritical Signal-Fraction / Bulk-Edge Ratio (`G10_BBP`)** (detects exact crossover where new gradient steps stop growing supercritical spikes above the MP bulk edge `lambda_+` and only inflate bulk noise!),
       - **Matched Nulls & R5 Negative Controls:** pure MP Gaussian noise (`0` false triggers), shuffled-spectrum control, and rank-0 memorization-only regime!
     - Export clean, zero-dependency `bbp_early_stop.py` module ready for `wc-spec` Round 05 telemetry (`G10_BBP`)!

## Rigor & Verification Gates
- Directory: `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` (`lakefile.toml` with `0` packages, `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_p400.py`, `bbp_early_stop.py`, `test_p400.py`, `results.json`, `REPORT.md`).
- Live Lean 4.36.0 `lake build` + `leanchecker` `RC=0`, `#print axioms` strictly `Init.*` (`0` choice/sorry/ofReduceBool/trustCompiler).
- `3x -I -B` bit-identical (`single-thread BLAS`, RSS/wall to `stderr`, `r4=1/1`, `0` bare `assert`s, strict JSON `type(x) is int`, `>=15` R5 controls), `aletheia mutate` `100%` kill rate on `verify_p400.py`, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact" --safety-scan --prereg-check --lean-audit` (`0` findings).
- Write receipt `$HOME/Projects/expedition/scratch/P400_BECKMANN_BBP_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, Lean thm count, Part A/B verdicts, `mutate` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
