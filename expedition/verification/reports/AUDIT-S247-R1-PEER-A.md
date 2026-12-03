# Round-1 blinded audit: STRIKE-4 bundle (Lean 4.36.0 + exact-Q Python verifier)

**Scope and limits.** I read all 12 files in full and changed nothing. Under your constraints I did not run `lake`, `lean`, `python3` or `sha256sum`. That means four claims in the receipt are **unverified by me**: the build exit code (`RC=0`), the axiom histogram (21/47/1/119), the `PASS` result in three Python modes, and the SHA-256 manifest. Everything below comes from reading the source and checking the maths by hand.

## VERDICT: `CONDITIONAL_PASS`

I found no mathematical error and no unsound Lean construct. Every major statement I checked by hand is correct and is not vacuous. The verdict is conditional because of two blockers for public release (licensing and internal IDs), several naming and scope overclaims, and three R5 controls that only trip a precondition check.

## SEVERITY_COUNTS (C/H/M/L): **0 / 2 / 7 / 9**

---

## What checked out

- **No forbidden constructs.** Searching all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical`, `ofReduceBool`, `trustCompiler`, `Mathlib`, `opaque`, `partial`, `macro`, `elab`, `set_option` and `@[` finds no use in code. The only matches are in comments, docstrings and `#print axioms` lines. The manifest lists `"packages": []`.
- **`#print axioms` coverage is complete.** `VerifyAxioms.lean` names 108 + 25 + 22 + 21 + 12 = 188 theorems, which matches every non-private `theorem` in the five modules.
- **Part A.**
  - `catalytic_obstruction_sound` and `additive_multiplicative_catalyst_sound` both require `φ(c) > 0`.
  - `strassen_catalyst_comparison_sound` actually uses the `a' + w ≤ q·(c·Y)` bound (`StrassenSpectrum.lean:238`, used at `:275`). It derives the stronger `(b+1)φX ≤ bφY`.
  - The Z2 witness at `:574-578` is a correct certificate: both sides equal (3,3), `(1,1) ≤ (2,2)`, and X ≰ Y.
  - The Bernoulli/Archimedean step in `asymptotic_amortization_sound` is constructive (it splits cases on decidable `RatQ.le`).
- **Part B.**
  - The weighted Cauchy–Schwarz sum-of-squares identity is general in `n`.
  - `chi2_row_contraction` handles zero-mass output rows with `by_cases` (`Chi2DPIPolymatroid.lean:272-337`).
  - `chi2_dpi_exact_drop` correctly requires `IsPosVec (Kq)`.
  - I re-derived the fibring identity by hand; it telescopes to `hS − ½hX − ½hY`.
  - The Q⁴ rank formula (`:790-796`) matches the stated subspaces, and `I_h = 2 + 2 − 2 − 1 = 1`.
- **Part C.**
  - The depolarizing channel is general in `n`, with the `(1−γ)²` contraction and a unique fixed point when γ > 0.
  - The permutation isometry rests on a real bijection (`sumFin_perm`).
  - The three-way separation invariants really do separate the three channels pairwise.
- **Part D.**
  - The optional-stopping and threshold-Markov steps prove `hitProb ≤ z/T` for `T > 0`.
  - The T = 20 witness is tight.
  - Vanishing of `hankel3Det` follows from c = −(a+b).
- **Python arithmetic.** I saw no floats and no bare `assert`. `require()` rejects non-`bool` conditions, and `require_exact_int` rejects `bool`. The positive-check count is 54, matching the receipt.

---

## Findings

### High

**H1 — No licence or attribution material.** The bundle has no `LICENSE`, no `ATTRIBUTION.md`, and no SPDX header in any `.lean` or `.py` file. A search for `SPDX|License|LICENSE` finds nothing. This blocks any public or upstream release.

**H2 — Internal tracking IDs in public artifacts.**
- `STRIKE4_RECEIPT.md:3` contains `track-s247-strassen-spectrum-dsi-bath`.
- `LOCK-C13`, `LOCK-C15`, `LOCK-C1` and `SLOT-C9` appear at `STRIKE4_RECEIPT.md:20,30,42`, `StrassenSpectrum.lean:4,195`, `Chi2DPIPolymatroid.lean:3,470` and `RatBetTreeDSI.lean:4`.
- `STRIKE-4` appears at `verify_strike4.py:4` and `STRIKE4_RECEIPT.md:1`, and the module name itself is `Strike4`.

There are no `[REDACTED_SECRET:unix_home_path]`, `$HOME` or `~/` paths.

### Medium

**M1 — "Positivstellensatz" overclaims what is proved.** `StrassenSpectrum.lean:226` calls the theorem a "Constructive Finite-Catalyst Strassen Comparison Positivstellensatz". It proves only the easy soundness direction: a certificate implies spectral domination. Strassen's Positivstellensatz is the converse, that spectral domination implies the asymptotic or catalytic preorder. In addition:
- `PreorderedCommSemiring` (`:20-38`) omits Strassen's ℕ-order-embedding axiom.
- `RatSpectralPoint` is valued in ℚ only.

So "for EVERY spectral point" means every *rational* point, not the real asymptotic spectrum.

**M2 — The ⟨2,2,2⟩ spectral bound is not connected to Strassen's identity.** `strassen_mm222_spectral_bound` (`:447-450`) takes `mm222 ≤ 7·1` as a hypothesis about an arbitrary element. In substance it is just monotonicity. `strassen_mm222_exact_identity` (`:425`) is a separate statement over ℤ that no theorem links to the semiring. The docstring phrase "certified by Strassen's 7-product decomposition" is only prose. Likewise `mm222_profile_sandwich` (`:668-677`) is `decide` on a tuple chosen by hand, (4,4,4,7).

**M3 — The period-2 "Chebyshev" claim is misrepresented.** `RatBetTreeDSI.lean:460-461` says all four periods with 2cos(2π/p) ∈ {−2,−1,0,1} are covered. For p = 2 the Chebyshev recurrence would be x_{k+2} + 2x_{k+1} + x_k = 0. Its characteristic root −1 is repeated, so solutions (a + bk)(−1)^k are not periodic. The theorem substitutes the first-order recurrence x_{k+1} + x_k = 0 (`:463`) instead. Only p ∈ {3, 4, 6} are honest instances.

**M4 — Three of the nine R5 controls only trip a precondition check.**
- **R5-1** (`verify_strike4.py:812-816`) feeds `phi_c = 0` directly into the `phi_c > 0` check. No semiring object is involved.
- **R5-7** (`:902-907`) is rejected by the range check `0 < gamma <= 1` (`:539`) before any channel is built.
- **R5-2** (`:835-843`) raises at the `a' + w` domination check (`:133-137`). It never reaches the certificate equality or the power-lift check. The receipt says the control is "failing `C*X <= C*Y`" (`STRIKE4_RECEIPT.md:64`), but that is never executed. By hand the counterexample does hold (both sides are 100, and 20 ≰ 2), so the claim is true, just not exercised.

R5-3, 4, 5, 6, 8 and 9 do hit the real validators and come with setup checks showing a genuine violation.

**M5 — The Lean checks in the Python verifier are not tamper-resistant.**
- The static banned-token list (`:982-988`) omits `axiom`, `admit`, `unsafe`, `implemented_by`, `extern`, `opaque`, `ofReduceBool` and `trustCompiler`.
- `--static-only` (`:1061`) still prints `"status": "PASS"`, so a custom `axiom` would pass unnoticed in that mode.
- The live mode (`:1022-1031`) runs `lake env lean VerifyAxioms.lean` without running `lake build` first. It can therefore check stale `.olean` files.
- Nothing ties the checked sources to the receipt's SHA-256 manifest.
- The theorem-name regex (`:1008`) misses `private`, `protected` and attributed theorems.

**M6 — One citation cannot be checked.** `STRIKE4_RECEIPT.md:54` cites a "2026 preprint *Euclidean geometry in the asymptotic spectrum of tensors*" with no authors and no arXiv or DOI. It needs a full reference or should be removed.

**M7 — Physics names overclaim what the channels are.** "Spectrum Broadcast Structure", "Quantum Darwinism" and "catalytic" (`ThreeRegimeChannels.lean:1-11, 303-309, 591-606`) are attached to classical 4×4 stochastic matrices. These have no quantum state, no environment fragments and no catalyst returned. `catalytic_block_swap_invariance` amounts to the marginal invariance of a permutation. The receipt's N0 table does name the prior art, but the theorem names and docstrings should be scoped down.

### Low

- **L1 — `chi2_div` can silently drop terms.** It skips every `q_j == 0` term even when `p_j ≠ 0` (`verify_strike4.py:305-307`), where the true value is +∞. The current inputs never trigger this because `check_chi2_dpi_oracle` requires `q > 0`. Lean uses the same zero-division convention (`inv 0 = 0`, `RatQ.lean:46-52`); this is harmless under `IsPosVec` but should be disclosed.
- **L2 — Incomplete input validation in Python.** `p`, `q`, `gamma` and `n` are not type-checked (`:337-338`, `:538`). A `float` or NaN in `p` would pass without complaint. Only channel entries and tree wealths/weights go through `require_fraction`.
- **L3 — Some positive checks are tautological.**
  - `:236` checks 2ⁿ ≤ 2ⁿ·2.
  - `:263-265` checks bounds on hard-coded constants.
  - `:597` re-checks chi² after `B·pa == pa` was already established.
  - `:737` has a redundant `hp20 <= 1/20` conjunct.
- **L4 — Witness docstring claims more than the statement.** `concrete_fibring_strict_drop_witness` (`Chi2DPIPolymatroid.lean:885-887`) says the polymatroid "satisfies all 4 fibring determinacy conditions", but the statement does not include them. They are true, which I checked by hand and the Python checks at `:475-478`.
- **L5 — "Strictly 3-periodic" is wrong.** At `RatBetTreeDSI.lean:257` the zero sequence and constants also satisfy the hypothesis; the period divides 3. "Sabra/LPPL" framing is decorative.
- **L6 — Ambiguous receipt sentence.** `STRIKE4_RECEIPT.md:32`: "including zero-mass output rows" applies to `chi2_dpi` only. The exact-drop identity needs `Kq > 0`.
- **L7 — Some proofs are covered only indirectly.** Instances and definitions that carry proofs (`Z2Semiring` and `TensorProfile` instances, `augSpectralPoint`, `concreteFibringPolymatroid`), `private` lemmas, and `where`-auxiliary lemmas are not `#print`ed themselves. They are covered only through the witnesses that use them.
- **L8 — Missing Lean witness and unused hypotheses.**
  - `asymptotic_amortization_sound` has no concrete Lean instance using it; only the Python oracle exercises it.
  - The `p_i ≥ 0` and `s ≥ −1` conditions in the `eprocess_step_expect_le` docstring are not hypotheses. The theorem is stronger without them, which is fine, but the docstring is misleading.
- **L9 — Unexecuted claims.** As noted under scope, the compile status, axiom histogram, Python `PASS` and SHA-256 hashes were not checked by me. The receipt's figures should be treated as unconfirmed until rerun.

---

## Required before promotion

1. Add a `LICENSE`, `ATTRIBUTION.md` and SPDX headers to every source file (H1).
2. Remove all `track-s*`, `STRIKE*`, `LOCK-C*` and `SLOT-C*` identifiers (H2).
3. Rename or rescope the "Positivstellensatz", period-2, ⟨2,2,2⟩ and SBS/catalytic claims (M1–M3, M7). Complete or drop the 2026 citation (M6).
4. Rewrite R5-1, R5-2 and R5-7 so each control builds a real object and reaches the soundness check itself, not a precondition (M4).
5. Harden the Lean checks in the Python verifier: full banned-token list, `lake build` before the live check, source hash binding, and no `PASS` in `--static-only` mode (M5).
6. Rerun the build, `VerifyAxioms.lean`, all three Python modes and the hashes, and record the results (L9).

## PROMOTE_TO_F0_AND_UPSTREAM: **NO**
