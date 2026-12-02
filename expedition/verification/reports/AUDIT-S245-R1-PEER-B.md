Reading API keys from the system keyring (set them as environment variables to skip this)
Settings for model 'zai-glm-5-3-flash-vibe-free' are ignored: no such model is available.
All files read. Static audit complete — no files modified. Here is the report.

---

# Adversarial Audit Report — `s245_audit` (Kähler–Schur / CholeskyDD / PTKrein bundle)

**Method:** blinded static audit via parallel `read_file` only; all 7 `.lean` files, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify_strike2.py`, `STRIKE2_RECEIPT.md` read in full. No build or interpreter was executed (read-only mandate); verdicts are static-inspection based.

## VERDICT: **CONDITIONAL_PASS**

## SEVERITY_COUNTS: Critical **0** · High **0** · Medium **1** · Low **1**

---

## Criterion 1 — Lean 4.36.0 Constructive Integrity & Non-Vacuity: PASS

- **Forbidden tokens:** zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implementeded_by`/`implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool` across all 7 `.lean` files. `decide` is used only in `KahlerSchur.lean:769` (`al_biruni_octahedron_chern_one`), `SingularAssociator.lean` (witness conjuncts) and `CholeskyDD.lean:776,787` (non-vacuity witnesses) — kernel-checked `Decidable` reduction, not a forbidden axiom.
- **Dependencies:** `lake-manifest.json` has `"packages": []`; `lakefile.toml` declares no `require`; all imports are internal (`KahlerSchurPTKrein.*`). Pure `Init`, toolchain pinned `leanprover/lean4:v4.36.0`.
- **Axiom coverage:** `VerifyAxioms.lean` contains exactly **46** `#print axioms` lines, matching the receipt's "46/46" claim, and every theorem named in `STRIKE2_RECEIPT.md` §2 appears: 6 (GaussInt) + 11 (KahlerSchur) + 8 (SingularAssociator) + 9 (CholeskyDD) + 12 (PTKrein).
- **Vacuity scan:** all major signatures carry real hypotheses — `kahler_uncertainty_2x2_psd` requires `IsHermPSD G`; `herm_schur_psd_iff` requires `0 < d`, `IsHermPSD G.D`, both two-sided inverse laws; `cholesky_dd_psd_sound` requires `0 < D_scale` plus the checker `= true`; `herm_cholesky_dd_psd_sound` requires `0 < d`, `D k ≥ 0`, L1-DD; `ptkrein_schur_functor_preserves_intertwining` requires `d ≠ 0` and both inverse laws; `ep2_jordan_obstruction_2d` requires `v ≠ 0`. No `False → P`, no degenerate hypotheses found.

## Criterion 2 — Mathematical Exactness: PASS

- Lagrange SOS (`kahler_schur_lagrange_sos_universal`, KahlerSchur.lean) uses the **un-conjugated** Plücker minors `w_μ,p·w_ν,q − w_μ,q·w_ν,p`, exactly as the receipt's corrected identity; saturation iff (`kahler_saturation_iff_plucker_zero`) follows via sum-of-nonnegatives = 0. Identity is algebraically consistent (‖u‖²‖v‖² − |⟨u,v⟩|² = Σ|Plücker|²).
- Cleared Schur congruence `d²Q_G = d·Q_{S_d} + Q_D(dy + D_adj B*x)` with two-sided `D·D_adj = d·I` hypotheses; PSD iff and dark-mode split `dA = S_d + L_dark` with `L_dark ⪰ 0` all carry correct sign/invertibility guards.
- Banachiewicz–Schur defect identity and closed-form associator are stated over abstract `StarCommRing F` for all `(nA,nC,nD)` with reflexivity + range-inclusion hypotheses; `DarkCrossZero ⇒ associator = 0` proved. The 4×4 witness concludes `assoc 0 1 = ⟨0,-1⟩`, hence `berryOmega assoc 0 1 = -2` and `metricRe assoc = 0` — matching Δg = 0, ΔΩ₀₁ = −2.
- `CholeskyDD`/`HermCholeskyDD` soundness theorems are universal in `n, r` with `d > 0`, `D_k ≥ 0`, and DD/L1-DD guards; computable checkers embed the `0 < scale` sign guard. No dimension caps.
- PTKrein: conservation, eigen-pairing, real-distinct orthogonality, broken-PT null-norm, all-`n` EP2 null-norm, 2×2 EP2 cross-pairing ≠ 0 (with the honest scope note), Gate-5 Schur functor for all `(m,k)`, and the 2×2 phase diagram (unbroken PD / broken indefinite / EP2 dark mode `v=(i,1)`) all present with non-vacuous hypotheses.

## Criterion 3 — Python Verifier Rigor: PASS

- Exact arithmetic via `fractions.Fraction` only (`QI` class); `float`/`complex`/`sqrt` absent from math paths (`time.perf_counter` used solely for the timing kill-gate, not for any verified value).
- Zero bare `assert`s; all checks go through `require()` raising `VerificationError` (fail-closed under `-O`). No tautological `require(True)`-style checks found.
- All 6 R5 controls (`verify_strike2.py`, §6) are domain-valid perturbations fed to the real checkers (`check_cholesky_dd_int`, `check_herm_cholesky_dd_zi`, `check_dark_cross_zero`, `check_pt_unbroken_posdef`, `check_kahler_2x2_uncertainty`), each wrapped in `require(not ...)`.

## Criterion 4 — Law-4 Prior-Art & Public Hygiene: **CONDITIONAL**

- N0/N1/N2 tagging in `STRIKE2_RECEIPT.md` §3 is honest and names Tian (2004–2010), Anderson–Trapp (1975), Mostafazadeh, Provost–Vallee etc.
- No raw home paths or tracking IDs in any `.lean` file, manifest, or the Python verifier.

---

## Findings

1. **[Medium] Raw unix home path + internal tracking ID in the public receipt.**
   `STRIKE2_RECEIPT.md:1` — title embeds internal tracking ID `` `track-s245-kahler-schur-ptkrein` ``; `STRIKE2_RECEIPT.md:107` — §5 header embeds raw path `` `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/` ``. Criterion 4 requires zero raw home paths / tracking IDs in the bundle; the verifier's `/home/` needle scan covers only `.lean` files, so this slipped through. Fix: scrub both from the receipt.
2. **[Low] Deliberation-style leftover comments in shipped verifier.**
   `verify_strike2.py:565` (`# Wait: compute exact congruence explicitly:`) and `verify_strike2.py:573` (`# Let's check V_k^* eta_k V_k directly (wait: ...)`) — cosmetic; no rigor impact.

---

## PROMOTE_TO_F0_AND_UPSTREAM: **NO** (blocked solely by Finding 1 — scrub the tracking ID and `$HOME/...` path from `STRIKE2_RECEIPT.md`, then re-audit; all constructive, mathematical, and verifier criteria pass cleanly)
