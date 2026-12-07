# Round-1 Blinded Audit Report — STRIKE-4 Bundle

**Scope:** 12 files read in full (toolchain, lake config, 6 Lean sources, Python verifier, receipt). No files modified; no shell executed; single agent.

## VERDICT: **CONDITIONAL_PASS**

## SEVERITY_COUNTS (C/H/M/L): **0 / 1 / 1 / 2**

---

## Findings

1. **[High] Claimed axiom profile (`[propext, Quot.sound]` only, "0 `Classical.choice`") is inconsistent with in-code use of classical tactics.**
   Exported theorems whose proofs use `by_cases` — which in Lean 4 core elaborates through `Classical.em` and therefore pulls `Classical.choice` into `#print axioms` — include:
   - `Strike4/RatQ.lean:419` (`inv_congr`), `:589` (`div_nonneg`), `:838` and `:863` (`sumFin_ite_eq`/`sumFin_perm`)
   - `Strike4/RatQ.lean:141` (`le_total`, via `Int.le_total`) and `:520` (`sq_nonneg`, via `rcases Int.le_total`)
   - `Strike4/StrassenSpectrum.lean:305` (`strassen_catalyst_comparison_sound`), `:363`, `:367` (`asymptotic_amortization_sound`)
   - `Strike4/Chi2DPIPolymatroid.lean:272` (`chi2_row_contraction`)
   - `Strike4/ThreeRegimeChannels.lean:108,144,525,545`, `Strike4/RatBetTreeDSI.lean:117,138,145`
   
   All textual mentions of `Classical.choice`/`sorry` are docstring claims only (verified: `RatQ.lean:3`, `StrassenSpectrum.lean:12,233`, `Chi2DPIPolymatroid.lean:11`, `ThreeRegimeChannels.lean:13`, `RatBetTreeDSI.lean:11`, `VerifyAxioms.lean:3-4`) — there is no explicit `axiom`, `sorry`, `native_decide`, `unsafe`, `extern`, `implemented_by`, or Mathlib import anywhere in code, and `lake-manifest.json` has `"packages": []`. However, the receipt (`STRIKE4_RECEIPT.md:10-11`) asserts a live `lake env lean VerifyAxioms.lean` run with **0** `Classical.choice`, which standard Lean 4.36.0 semantics should contradict for the `by_cases`-dependent theorems above. I could not re-execute Lean in this sandbox (shell prohibited), so the receipt's live-axiom claim is **not independently reproducible here** and must be re-run before promotion.

2. **[Medium] Missing licensing.** No `LICENSE`, `ATTRIBUTION.md`, or SPDX identifiers in any of the 12 files. Prior art is cited inline in module headers and the receipt's Law-4 table, but there is no standalone license/attribution artifact.

3. **[Low] Internal tracking IDs present.** `STRIKE4_RECEIPT.md:3` contains `track-s247-strassen-spectrum-dsi-bath`; module headers contain `LOCK-C13` (`StrassenSpectrum.lean:4,195`), `LOCK-C15` (`Chi2DPIPolymatroid.lean:3,470`), `LOCK-C1 / SLOT-C9` (`RatBetTreeDSI.lean:4`). No raw `[REDACTED_SECRET:unix_home_path]` or `$HOME` paths exist in any file content (the verifier uses `Path(__file__).resolve().parent`, `verify_strike4.py:982`).

4. **[Low] Verifier tamper-resistance notes.** `verify_strike4.py` is strong where it matters: exact `Fraction`/`int` only, zero bare `assert`s (all checks via `require()`/`VerificationError`), `type(x) is not int` rejects `bool`/`float` (`require_exact_int`, lines 38-42; `require_fraction`, 45-49), NaN/Inf are unrepresentable as `Fraction`. All **9/9 R5 must-fail controls** are domain-valid perturbations that pass a genuine witness pre-check and then hit the real semantic error codes (e.g., R5-2 hits the `a'+w ≤ q·(c·Y)` check at line 113, not an early range rejection; R5-4/R5-5 verify actual χ² inflation before expecting rejection; R5-8 verifies `hitProb = 2/20 > 1/20`). The Lean live check is regex-strict and set-equality-checked against statically parsed theorem names (lines 1033-1056), but: (a) `--static-only` can skip it, and (b) the SHA-256 manifest in `STRIKE4_RECEIPT.md` is static text not re-verified by the script.

## Criteria assessed clean

- **C1 (integrity):** No `sorry`/`axiom`/`native_decide`/`unsafe`/`extern`/Mathlib in code; toolchain pinned `leanprover/lean4:v4.36.0`; `VerifyAxioms.lean` contains exactly **188** `#print axioms` entries = 108 (RatQ) + 25 (Strassen) + 22 (Chi2) + 21 (Channels) + 12 (DSI), matching the receipt and dynamically cross-checked by the Python set-equality test. No vacuous signatures found: positivity guards present (`hc_pos`, `hq : IsPosVec q`, `hKq`, `hγ0 : 0 < γ`, `hT : 0 < T`, `lam ∈ [0,1]`/`s ≥ -1` in `eStepFactor_nonneg`), zero-mass rows handled in `chi2_row_contraction`, the `a' + w` bound is a genuine hypothesis in `strassen_catalyst_comparison_sound`, and the `T = 20` witness is tight (`hitProb = 1/20 ≤ 1/20`).
- **C2 (mathematical exactness):** Strassen 7-product identity, `(1-γ)²` contraction, χ²-DPI with exact drop identity, polymatroid fibring identity/drop with `I_h = 1` ℚ⁴ witness (independently RREF-cross-checked on all 64 subsets), 3-regime separation, Ville bound, and period-{2,3,4,6} Chebyshev/Hankel claims all have correct, non-degenerate statements.
- **C4 (prior art):** N0 citations (Strassen 1969/1988, Zuiddam, Fujishige, GGMT, Riedel–Zurek, HKH, Ville, Ramdas et al., Chebyshev/Prony-Hankel) are scoped honestly with explicit N1/N0 boundaries and no N2 overclaim.

## PROMOTE_TO_F0_AND_UPSTREAM: **NO**

Blocked on Finding 1: re-run `lake env lean VerifyAxioms.lean` on a real Lean 4.36.0 toolchain to confirm whether the 188 theorems truly print only `[propext, Quot.sound]` despite the `by_cases`/`Int.le_total` usage, and add a LICENSE/ATTRIBUTION file before any promotion.
