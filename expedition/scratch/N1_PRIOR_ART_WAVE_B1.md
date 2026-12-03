# Wave B1 Full-Text Mechanism-First Prior-Art & Law-4 `N0 -> N1` Promotion Receipt (`ContinuumCore`)

- **Author Role:** `@g0-wave-b1-shipper` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, 0 GPU/weights)
- **Timestamp (UTC):** `2026-12-02T16:24:00Z`
- **Authorization:** Wave B1 promotion of `ContinuumCore` (`444` live-audited pure-`Init` Lean `4.36.0` declarations; R2 independent blinded audit `PASS`, `0 P0 | 0 P1 | 2 P2` cosmetic naming nits resolved cleanly in public staging copy only, `0` edits to sealed `.lean` anchors).
- **Governance Standard:** Law 4 (Honest Novelty & Mechanism-First Prior Art) and Law 5 (Anti-Smuggling / Exact Scope Boundaries) per `Foundation-0/aletheia/spec/LAWS_AND_GATES.md`. Evaluated strictly at **`N1`** (*concrete local advance, self-contained constructive pure-`Init` formalization, exact convergence moduli, and paired zero-shared-code exact-$\mathbb{Q}$ oracle + mutation-hardened gate*) with **zero `N2` claims** and explicit credit to classical and 2020–2026 prior art.

---

## Executive Summary (`444` Pure-`Init` Lean `4.36.0` Declarations)

| Module | Live Audited Decls | Axiom Profile Observed | Role & Scope |
|---|---:|---|---|
| `core/ContinuumCore/RatQ.lean` | **213** | `[]`, `[propext]`, `[Quot.sound]`, `[propext, Quot.sound]` | Constructive ordered field `RatQ`, `Bool`-lifted decidable equality/order, `ceilNat`, Bishop squeeze, Bernoulli inequality |
| `core/ContinuumCore/ConstructiveReal.lean` | **122** | `[]`, `[propext]`, `[propext, Quot.sound]` | `RatInterval` arithmetic, modulated Bishop `RegReal`/`CReal`, Machin $\pi$ interval tower (`223/71 < lo, hi < 22/7` + 5-digit bracket), Steklov defect-ratio sandwich, Bruhat–Tits Schur recurrence modulus & pinch divergence |
| `core/ContinuumCore/SinEnclosure.lean` | **18** | `[propext, Quot.sound]` | Constructive Maclaurin sine (`sinTerm`, `sinPartial`, `sinReg`), `sinPartial_bracket`, `sinPartial_sq_sandwich_hyps`, `steklovCouplingAt_mem`, and `steklov_coupling_converges_constructive` |
| `core/ContinuumCore/ContinuumBridge.lean` | **91** | `[]`, `[propext]`, `[propext, Quot.sound]` | Unified `ContinuumTower` & non-vacuous `RegimeCertificate`, `AxiomTier`/`ImportGraph` two-tier firewall formal model, $N=10$/$V_{120}$ irrationality obstructions, $D_4$ 4-design isotropy, Plücker SOS / Krein boost, and all-$k$ Markov lumpability induction |
| **Total (`ContinuumCore`)** | **444** | `40 []`, `18 [propext]`, `1 [Quot.sound]`, `385 [propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`) | **Verdict: `N1` PASS** (`ground0` lifts `2,610 -> 3,054` pure-`Init` Lean `4.36.0` declarations) |

---

## 1. Credited Prior Art (`N0` Baseline — Full-Text & Live Literature Audit Verified)

### 1.1 Classical Mathematical Literature
- **Constructive Reals & Interval Arithmetic:** R. E. Moore (1966), *Interval Analysis* (exact rational/interval arithmetic enclosures); E. Bishop (1967), *Foundations of Constructive Analysis* (regular Cauchy sequences with explicit convergence moduli and epsilon-squeeze); Jacob Bernoulli (1689) Bernoulli inequality.
- **Trigonometric Series, $\pi$-Brackets & Steklov Asymptotics:** Madhava of Sangamagrama (14th–15th c.), J. Gregory (1671), G. W. Leibniz (1674) alternating arctangent and sine Maclaurin expansions; J. Machin (1706) identity $\pi/4 = 4\arctan(1/5) - \arctan(1/239)$; Archimedes (*Measurement of a Circle*, $223/71 < \pi < 22/7$); Euler–Steklov discrete-to-continuum asymptotic $\frac{2}{N^2 \sin^2(\pi d/N)} \to \frac{2}{\pi^2 d^2}$.
- **Non-Archimedean Trees, Algebraic Obstructions, QGT/Krein & Markov Lumpability:** J.-P. Serre (1980), *Trees* and S. S. Gubser et al. (2017) Bruhat–Tits tree effective-resistance / Schur geometric recurrences; classical infinite-descent proofs of irrationality of $\phi$ and $\sqrt{5}$; J. G. Kemeny & J. L. Snell (1976), *Finite Markov Chains* (strong lumpability partition condition $U V P V = P V$); J. P. Provost & G. Vallee (1980) Quantum Geometric Tensor and Lagrange–Plücker sum-of-squares identity; J. H. Conway & N. J. A. Sloane (1999) $D_4$ root-system 4-design isotropy; Krein indefinite-metric Lorentz boost invariance.

### 1.2 Proof-Assistant Ecosystem (2020–2026 Live Search Verified)
- **Coq / Rocq:** `CoRN` (Coq Repository at Nijmegen, Bishop-style constructive real algebra and analysis); `CoqInterval` and `Flocq` (Melquiond et al., verified floating-point and interval enclosures for transcendental functions).
- **Lean 4 / Mathlib Ecosystem:**
  - `Mathlib` `Real` / `CauSeq`: constructs $\mathbb{R}$ and $\pi$ classically via `Classical.choice` (`Real.pi` defined via unique choice as twice the root of $\cos x = 0$ on $[1,2]$) atop the full Mathlib dependency graph.
  - `LeanCert` (`alerad/leancert`, 2024–2026): certified numerics, Taylor models, and interval-arithmetic tactic (`leancert`) targeting Mathlib's classical `Real`.
  - `ComputableReal` (`Timeroot/ComputableReal`, 2024–2026): computable lower/upper rational Cauchy sequence framework (`ComputableℝSeq`) evaluating real inequalities via `native_decide` and Mathlib integration.
  - `FloatLib` / `Flean`: verified multi-precision floating-point rounding models inside Lean 4.
  - **Bruhat–Tits / Markov / Steklov Status in Lean 4, Isabelle/HOL & Coq:** Lean 4 has a Mathlib-based formalization of the Bruhat–Tits tree of $\mathrm{GL}_2(K)$ and harmonic cochains, and Mathlib includes discrete-time Markov chain / Ionescu–Tulcea measure foundations; however, no dedicated library in Mathlib, Isabelle AFP, or Coq MathComp formalizes Kemeny–Snell strong Markov lumpability, constructive Steklov–Riesz coupling convergence with explicit computable moduli, or Bruhat–Tits rational resistance-recurrence limits and critical pinch divergence.
- **Sibling `Foundation-0/continuum` Packages (Deduplication Check):** `schur-steklov-galois` (230 decls), `kahler-schur-ptkrein` (266 decls), `pi-packing-covering-dichotomy` (203 decls), `wall-breaker-adelic` (228 decls), and `trig-creal` (702 decls). Mechanically verified that `ContinuumCore` (`444` declarations under `ContinuumCore.*`, `Apache-2.0`, standalone `packages: []`) is an independent foundational architecture rather than a copy of `TrigCReal` (`MIT`): while both define pure-`Init` `RatQ` and Bishop `CReal` carriers with standard algebraic lemma names (170 short lemma names in common such as `add_comm`/`abs_nonneg`), `ContinuumCore` diverges structurally in `RatInterval` 4-corner interval arithmetic, the Machin $\pi$ interval tower (`piMachinTower`), constructive Maclaurin sine coupling enclosure (`SinEnclosure`), explicit Steklov & Bruhat–Tits convergence moduli, `ContinuumTower` / `RegimeCertificate` non-vacuity, `AxiomTier`/`ImportGraph` two-tier firewall modeling, and all-$k$ Kemeny–Snell Markov lumpability induction. Zero double-counting occurs.

---

## 2. Concrete `N1` Advance & Honest Scope Boundary

### What Is New at `N1`
1. **Zero-Dependency Pure-`Init` Constructive Core (`444` Decls, `packages: []`, `0` `Classical.choice`, `0` `native_decide`):** Unlike `Mathlib`, `LeanCert`, and `ComputableReal`, `ContinuumCore` compiles 100% offline in Lean `4.36.0` pure `Init` with zero external Lake dependencies, zero `Classical.choice`, zero `native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`), and exact 1-for-1 `#print axioms` verification (`444 / 444` declarations audited; `40` axiom-free, `18` `[propext]`, `1` `[Quot.sound]`, `385` `[propext, Quot.sound]`).
2. **Constructive Sine Enclosure & Explicit Steklov–Riesz Convergence Modulus (`SinEnclosure.lean` + `ConstructiveReal.lean`):** Formalizes Maclaurin sine (`sinTerm`, `sinPartial`, Bishop-regular `sinReg`), proves the alternating enclosure `sinPartial_bracket`, discharges all sandwich hypotheses (`sinPartial_sq_sandwich_hyps`), proves `steklovCouplingAt_mem` for every $p \in \mathrm{piMachinTower}.\mathrm{iv}\, k$, and proves `steklov_coupling_converges_constructive` with the explicit computable modulus `steklovModulus d eps = max (4 * d) (ceilNat (4 / eps) + 1)`.
3. **Constructive Bruhat–Tits Schur Recurrence & Unified Projective Tower (`ConstructiveReal.lean` + `ContinuumBridge.lean`):** Proves `schurRes_cleared_closed_form`, subcritical convergence with explicit Bernoulli modulus `bruhatModulus`, and critical/supercritical unboundedness (`bruhat_tits_critical_diverges`); unifies 7 observer categories and 4 limit regimes under `ContinuumTower` with machine-checked `RegimeCertificate` witnesses (`all_categories_and_regimes_inhabited`, `steklovRieszTower_distinct_trajectories`), multi-step induction for 2-block Markov lumpability (`two_block_markov_lumpability_exact`), exact algebraic obstructions ($x^2-x-1 \neq 0$, $4x^2-2x-1 \neq 0$), $D_4$ fourth-moment isotropy, 2D Plücker SOS, Krein boost invariance, and a formal `AxiomTier`/`ImportGraph` two-tier firewall model.
4. **Zero-Shared-Code Exact-$\mathbb{Q}$ Oracle & Mutation-Hardened Trust Gate:** Ships a paired `Fraction`/`int`-only Python verification suite (`continuum_core_gate.py`, `verify_continuum_core.py`, `test_continuum_core_gate.py`) achieving `3x -I` byte-identical parity, `14 / 14` deep domain-valid negative controls, mechanical import-graph parity against the Lean firewall model, isolated temporary-directory Lean `4.36.0` verification, and `176 / 176` (`100.0%`, `0` survivors) uncapped mutation-kill coverage on the gate module.

### Honest Scope Boundaries (Law 5 — Anti-Smuggling)
- **Machin $\pi$ vs. Classical `Real.pi`:** Inside `core/`, `"pi"` denotes the constructive Machin rational interval tower (`piMachinTower` / `piCReal`); equivalence with Mathlib's classical `Real.pi` and `Real.sin` is classical prior art explicitly deferred to the isolated specification-only companion `analytic-bridge/` (`SPEC_ONLY_PENDING_PINNED_MATHLIB_BUILD`, zero `.lean` files claiming live Mathlib compilation).
- **Schur Recurrence vs. Physical Network Correspondence:** `schurRes` formalizes the exact rational Schur recurrence $R_L(p,\rho)$; physical electrical-network / $p$-adic AdS/CFT interpretations are credited external prior art.
- **Firewall Formal Model vs. Mechanical Enforcement:** `ImportGraph` inside `ContinuumBridge.lean` is a formal model of the one-way import policy; actual source-file `import` lines and `"packages": []` enforcement are checked externally by `continuum_core_gate.py`.
- **No `N2` Claim:** Every mathematical ingredient (Machin formula, Bishop reals, Moore intervals, Steklov asymptotic, Kemeny–Snell lumpability, Bruhat–Tits Schur recurrence, Plücker SOS) is established classical prior art; novelty is strictly **`N1`** (self-contained pure-`Init` constructive formalization, explicit computable convergence moduli, unified non-vacuous tower architecture, and mutation-hardened dual-tier verification).

---

## 3. Conclusion & Promotion Sign-Off

`ContinuumCore` (`444` pure-`Init` Lean `4.36.0` declarations, `Apache-2.0`) satisfies Law 4 (`N1`) and Law 5 (honest scope boundaries, zero inflated `N2` claims, explicit credit to classical and 2020–2026 prior art, zero double-counting). Cleared for `SOP-14` promotion to `Foundation-0/continuum` (`packages/continuum-core/`) and `Foundation-0/ground0` registration (`continuum-core-constructive-limits`, topic `02-continuum-foundations-and-constructive-limits`, lifting `ground0` from `2,610 -> 3,054` pure-`Init` Lean `4.36.0` declarations).
