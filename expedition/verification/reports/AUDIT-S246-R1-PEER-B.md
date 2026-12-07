All 13 files read in full. Compiling the audit report.

# Round-1 Blinded Audit Report — STRIKE-3 Bundle

## VERDICT: **CONDITIONAL_PASS**

## SEVERITY_COUNTS: Critical: 0 | High: 0 | Medium: 2 | Low: 1

---

## Criterion 1 — Lean 4.36.0 Constructive Integrity & Non-Vacuity: PASS

- `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []` (zero Mathlib, zero external deps). All imports are `Strike3.*` only.
- Full-text scan of all 8 Lean files: **no** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `import Mathlib`. Only `Quot.sound`/`Quot.lift`/`Quot.ind`/`propext` used (RatQ.lean:297-330 quotient construction), consistent with the permitted axiom profile.
- `VerifyAxioms.lean` contains exactly 241 `#print axioms` lines: RatQ 126 + BruhatTitsRG 23 + TaylorJets 24 + WaterWaveJets 29 + BernsteinBregman 36 + NonVacuity 3 = 241, matching `STRIKE3_RECEIPT.md`'s "241 / 241" claim. I cross-checked each module file: every public `theorem` in all six modules appears exactly once in the audit list; unprinted public items are only `instance`s (Decidable/ring instances), which `#print axioms` does not target.
- Signature inspection for vacuity/weakening: all headline theorems carry real guards — `star_schur_elim_exact` (hw, hg > 0), `jmul_jinv` (a 0 ≠ 0), `bruhat_tits_monopole_continuum_dichotomy` (hp, hrho), `dispersion_hessian_signature` (0 < ‖xi‖²), `bregman_F4_cone_global_bernstein_pos` (0 < u, 0 ≤ v ≤ u), `bregman_F4_width_one_eighth_patch_cert` (explicit patch bounds). No `False → P`, no unused-argument tautologies found. `lem_hw_quadratic_resonance_counterexample` is a genuine refutation (∀ r3 with r3² > 1, constant 1 fails), not a vacuous statement.

## Criterion 2 — Mathematical Exactness of Claims: PASS

- **Part A:** `schurRes_eq_geomSum`/`semigroup`/`cleared_closed_form` proved by induction over the RatQ sumNat; subcritical bound/gap/Cauchy and critical-exact (`R_L(p,p) = L`) / supercritical divergence (`R_L ≥ L`) all carry correct ρ<p vs ρ≥p hypotheses; `monopoleEnergy_depth_sandwich` is a genuine two-sided Kirchhoff sandwich; `monopoleEnergy_root_exact` matches the claimed Φ = 4(p−1)/(p·R_L); dichotomy theorem states both branches constructively.
- **Part B:** all-order jet ring laws + `jmul_jinv` ((a·a⁻¹)_k = δ_{k,0}) with uniqueness; Leibniz/power rules; Craig–Sulem `G_0 = d, G_k = 0`; E1–E6 all present with honest algebraic (not PDE well-posedness) scope — the receipt's "Strict Scope Boundary" is accurate.
- **Part C:** Bernstein partition-of-unity/positivity (1D, 2D, m-variate tensor) constructive via `minNatSeq` (no Classical.choice); Bregman 3-point identity; F₄ Bernstein coefficients `[8,16,24,30,24]` with `coneQ4BernCoeffs_ge_8`; lower bound `2/5 (u−2v)²u⁴`; exterior sign reversal; e-flat F₃ zero-defect; width-1/8 patch; Dikin `[1/2, 5/6, 11/6]` envelope. All match the receipt.
- **NonVacuity:** concrete witnesses (R₃(2,3/2)=37/16, Φ=32/37, jet inverse coefficients, Hessian −625/1250, ±514/5) plus three formal refutations — all non-vacuous.

## Criterion 3 — Python Verifier Rigor: PASS

- Exact arithmetic throughout: only `Fraction`/`int` (`math.factorial`/`math.comb` return `int`); zero float literals; zero bare `assert`s (all checks via fail-closed `check_cond` raising `VerificationError`, which survives `python -O`).
- All 9 R5 controls are domain-valid inputs hitting real verifiers (critical pinch, naive-formula mismatch vs literal twisted Laplacian, resonance counterexample, singular jet, broken dispersion, e-flat defect, exterior sign, indefinite Bernstein patch) — none are synthetic early rejections.
- 16 literal twisted Laplacians = 6 (p,n,ρ) configs × depth counts (2+3+4+2+3+2); 49-coeff degree-(6,6) conversion with `min = 3036929493/2097152` pinned; `verify_lean_hygiene` bans the required tokens (assembled via concatenation, tamper-evident), rejects CRLF/`/home/` paths, and the live gate enforces the axiom regex plus `>= 200` audited lines (241 expected). `--skip-live-lean` exists but defaults to live mode.

## Criterion 4 — Prior-Art & Public Hygiene: CONDITIONAL (findings below)

### Findings

1. **[Medium] `STRIKE3_RECEIPT.md:3`, `verify_strike3.py:16`, `Strike3/WaterWaveJets.lean:2`** — Citation `arXiv:2611.36584v1` (Ifrim–Pineau–Tataru) is a November-2026 arXiv identifier; plausibility/fabrication risk for a "prior art" citation. All other cited authors (Gubser et al., Kozyrev, Bendikov et al., Zakharov, Craig–Sulem, Bernstein, Sendov, Amari–Nagaoka, Nesterov–Nemirovski) are real and correctly scoped as N0 mathematical context.
2. **[Medium] Repo root** — No `LICENSE`, `ATTRIBUTION.md`, or SPDX headers anywhere in the bundle (the receipt's own 13-file manifest confirms none exists).
3. **[Low] `STRIKE3_RECEIPT.md:3`** — Internal tracking ID `track-s246-bruhat-tits-kjet-bregman` embedded in a public-facing document.

No raw `[REDACTED_SECRET:unix_home_path]` or `$HOME` paths found in any file.

---

**Note:** live `lake build` / `lake env lean VerifyAxioms.lean` execution was not possible in this audit environment (shell denied per task constraints); the static consistency of the 241-theorem audit list, toolchain pin, and empty manifest was verified by full file reads instead.

## PROMOTE_TO_F0_AND_UPSTREAM: **NO**

(Promotion blocked pending: resolution of the arXiv:2611.36584v1 citation, addition of LICENSE/ATTRIBUTION, and removal of the internal track ID from the receipt. Core Lean/Python verification content itself passes cleanly.)
