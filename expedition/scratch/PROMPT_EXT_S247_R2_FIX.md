Task: Close ALL audit findings in `$HOME/Projects/expedition/verification/reports/AUDIT-S247-R1-PEER-A.md` (0C/2H/7M/9L) and `AUDIT-S247-R1-PEER-B.md` (0C/1H/1M/2L) in `$HOME/Projects/expedition/track-s247-strassen-spectrum-dsi-bath/`, and achieve 100% `aletheia mutate --max-mutants 0` + 0 `audit-check` findings + 3x `-I` + `lake build` 0-warn + 100% `VerifyAxioms.lean` <= `[propext, Quot.sound]`.

Read BOTH audit reports in full before editing:
- `$HOME/Projects/expedition/verification/reports/AUDIT-S247-R1-PEER-A.md`
- `$HOME/Projects/expedition/verification/reports/AUDIT-S247-R1-PEER-B.md`
Also inspect `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/test_strike2_r5.py` (or `test_kahler_schur_ptkrein_r5.py`) if helpful as a reference pattern for 100% `aletheia mutate` gate-injection + direct guard tests (write 100% clean-room tests for this bundle).

Required Closures (pure math / formal verification ONLY; ZERO model/vendor names, ZERO raw home paths, ZERO internal tracking IDs anywhere in public files):
1. **Close H1 + Peer B M2 (Licensing & Attribution):**
   - Add standard 21-line MIT `LICENSE` and clean `ATTRIBUTION.md` (citing Strassen 1969/1988, Zuiddam 2018, Fujishige 2005, Gowers-Green-Manners-Tao, Riedel-Zurek 2011, Horodecki-Korbicz-Horodecki 2015, Ville 1939, Ramdas-Grunwald-Vovk-Shafer, Chebyshev, Prony/Hankel — NO uncited 2026 preprint!).
   - Add `SPDX-License-Identifier: MIT` headers to ALL `.lean`, `.py`, `.toml`, and `.md` files (note accurately in `ATTRIBUTION.md` that `lean-toolchain` and `lake-manifest.json` are covered by `LICENSE`).

2. **Close H2 + Peer B L3 (Remove ALL internal tracking IDs from filenames and contents):**
   - Rename module/directory `Strike4.lean` & `Strike4/` -> `StrassenSpectrumDSI.lean` & `StrassenSpectrumDSI/` (update namespace `Strike4` -> `StrassenSpectrumDSI`, `lakefile.toml`, `VerifyAxioms.lean`, imports; remove old `Strike4.lean`, `Strike4/`, and stale `.lake/` before rebuilding!).
   - Rename `verify_strike4.py` -> `verify_strassen_spectrum_dsi.py`, `STRIKE4_RECEIPT.md` -> `VERIFICATION_RECEIPT.md`, and name the new R5 test suite `test_strassen_spectrum_dsi_r5.py` (delete old `verify_strike4.py` and `STRIKE4_RECEIPT.md`).
   - Scrub ALL occurrences of `track-s247*`, `STRIKE-4`, `STRIKE4`, `Strike4`, `LOCK-C13`, `LOCK-C15`, `LOCK-C1`, `SLOT-C9`, `aletheia`, `/home/`, `$HOME`, and any model/vendor names from ALL files!

3. **Close Peer B H1 (Eliminate any `Classical.choice` ambiguity statically AND live):**
   - In Lean 4.36.0, `by_cases` uses `Decidable` when available (`0` `Classical.choice` live), yet a static-only auditor flagged `by_cases` / `Int.le_total`. Replace `by_cases` in `StrassenSpectrumDSI/` with explicit constructive `if h : ... then ... else ...` (using `Decidable`) and replace any `Int.le_total` calls if possible with constructive `if h : a ≤ b then ... else ...` (`Int.decLe`) so even static inspection sees purely constructive branching! Verify live `VerifyAxioms.lean` still has `0 Classical.choice`, strictly <= `[propext, Quot.sound]`.

4. **Close Peer A M1, M2, M3, M6, M7 & L4, L5, L6, L7, L8 (Scope & Mathematical Honesty):**
   - **M1:** Rename/reword "Positivstellensatz" everywhere in `StrassenSpectrum.lean` and `VERIFICATION_RECEIPT.md` to "Finite-Catalyst Comparison Soundness" (explicitly stating only soundness `certificate => spectral domination` is proved, NOT the converse Strassen Positivstellensatz, and `RatSpectralPoint` quantifies over `ℚ≥0`-valued spectral points; explicitly note `PreorderedCommSemiring` omits Strassen's ℕ-embedding axiom).
   - **M2:** Connect `strassen_mm222_exact_identity` directly to the spectral/rank bound in Lean! For example, define a clean constructive bilinear-map / 7-term decomposition structure for 2×2 matrix multiplication showing that the 7 Strassen products sum identically to the 4 matrix-product entries AND lift any monotone semiring homomorphism respecting bilinear decomposition rank (`eval (mm222) ≤ 7`) to `φ(mm222) ≤ 7`, replacing prose-only claims in `strassen_mm222_spectral_bound` and `mm222_profile_sandwich` with clear, non-overclaimed statements and witnesses.
   - **M3:** Fix `RatBetTreeDSI.lean:460-463` and `VERIFICATION_RECEIPT.md`: state honestly that `period2_chebyshev_periodic` proves the first-order alternating recurrence `x_{k+1} + x_k = 0` (`λ = -1`), NOT the repeated-root second-order Chebyshev recurrence `x_{k+2} + 2 x_{k+1} + x_k = 0` (whose secular solutions `(a + bk)(-1)^k` are non-periodic), while `p ∈ {3, 4, 6}` are genuine second-order Chebyshev recurrences!
   - **M6:** Remove the uncitable `"2026 preprint Euclidean geometry in the asymptotic spectrum of tensors"` everywhere.
   - **M7:** Rescope `ThreeRegimeChannels.lean` and `VERIFICATION_RECEIPT.md` honestly: label them **classical finite-state doubly-stochastic Markov channels** (analogous in algebraic structure to decoherence, block-broadcast idempotence, and permutation mixing) — NOT quantum states, Quantum Darwinism, or quantum Spectrum Broadcast Structure, and describe `catalytic_block_swap_invariance` accurately as marginal invariance under a block-swapping permutation.
   - **L4:** Include the 4 fibring determinacy equalities explicitly inside `concrete_fibring_strict_drop_witness` (proven by `decide`) so statement matches docstring!
   - **L5:** Fix `"Strictly 3-periodic"` -> `"Period dividing 3"` and remove decorative `"Sabra/LPPL"` framing.
   - **L6:** Clarify that zero-mass output rows apply to `chi2_dpi` only; `chi2_dpi_exact_drop` requires `Kq > 0`.
   - **L7 & L8:** Add a concrete Lean witness exercising `asymptotic_amortization_sound` in `StrassenSpectrum.lean`, fix the misleading `p_i ≥ 0`, `s ≥ -1` docstring on `eprocess_step_expect_le`, and ensure `VerifyAxioms.lean` prints EVERY non-private `theorem` (including the new Strassen linkage & amortization witness theorems) and document `def`/instance coverage clearly.

5. **Close Peer A M4, M5 & L1, L2, L3 (R5 controls, Python validation, & tamper-resistant Lean checks):**
   - **M4:** Rewrite **R5-1**, **R5-2**, and **R5-7** so each builds a genuine domain object and triggers the real semantic soundness check rather than an early precondition:
     - **R5-1:** Construct a genuine preordered semiring witness (e.g. `Prod` / `(2,0), (1,0), (0,1)` or `Z2` where `X * C <= Y * C` holds, `phi(X) > phi(Y)` holds, and `phi(C) = 0`), verify the setup preconditions (`X*C <= Y*C` and `phi(X) > phi(Y)`), and hit the catalytic soundness validator!
     - **R5-2:** On the truncated `N_{<=100}` witness, explicitly verify `C*X <= C*Y` fails (`20 > 2`), `w <= q*(c*Y)` holds, and `lhs == rhs` holds before hitting the `a' + w <= q*(c*Y)` semantic gate!
     - **R5-7:** Construct `depolChannel(4, Fraction(0))`, verify it is doubly stochastic and `u` is a fixed point, then test the actual `chi2` contraction / fixed-point uniqueness check (showing `D_chi2(K_0 p || u) == D_chi2(p || u)` and non-unique fixed point `p != u`!) so it hits the semantic decoherence check rather than only an early `0 < gamma` range check!
   - **M5 & Peer B L4:** Harden `verify_lean_project` in `verify_strassen_spectrum_dsi.py`:
     - Use a nested character-by-character comment & string stripper (`strip_lean_comments_and_strings`).
     - Expand banned tokens to word-boundary regexes covering `sorry`, `admit`, `axiom` (in `VerifyAxioms.lean` `#print axioms` uses plural `axioms`), `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `import Mathlib`, `import Lean`.
     - Match `private`/`protected`/`@[...]` theorem declarations cleanly too (and require `VerifyAxioms.lean` set equality against all non-private theorems).
     - Run `lake build` before `lake env lean VerifyAxioms.lean` in live mode; in `--static-only` mode output `"status": "STATIC_ONLY_UNVERIFIED"` (never `"PASS"`!) unless full live Lean verification succeeds!
     - Compute and verify dynamic SHA-256 manifest hashes (or self-check bundle file hashes against `VERIFICATION_RECEIPT.md` / manifest JSON? Wait: don't create circular self-hash traps — e.g. compute and report live SHA-256 digests of all source `.lean`/`.toml`/`.json`/`LICENSE`/`ATTRIBUTION.md` files and verify expected pinned digests if desired, or verify all source files are regular UTF-8 CRLF-free and report their SHA-256 digests!).
   - **L1 & L2 & L3:** Enforce `require_fraction` / `require_exact_int` on `p`, `q`, `gamma`, `n`, and make `chi2_div` fail closed if `q_j <= 0` (explicit error instead of silently dropping terms); replace the 4 tautological positive checks (`:236`, `:263-265`, `:597`, `:737`) with non-trivial checks!

6. **100% Mutation Kill Rate (`aletheia mutate --max-mutants 0`) & All Gates:**
   - Refactor `verify_strassen_spectrum_dsi.py` with clean `ok_*` predicates called inside `require(...)` and write `test_strassen_spectrum_dsi_r5.py` (direct guard & tight-boundary tests + gate-injection across every suite pinned in `GATE_MANIFEST` + hygiene/axiom-parser fixture tests, ZERO bare asserts, ZERO floats).
   - Run `lake build` -> 0 errors, 0 warnings.
   - Run `lake env lean VerifyAxioms.lean` -> RC=0, all theorems strictly `<= [propext, Quot.sound]`.
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_strassen_spectrum_dsi.py` (full live mode!) and `test_strassen_spectrum_dsi_r5.py` (0 `__pycache__` left behind!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strassen_spectrum_dsi.py --test-cmd "python3 -I -B test_strassen_spectrum_dsi_r5.py" --max-mutants 0 --workers 4` -> **100% kill rate (0 survivors)**!
   - Copy bundle (excluding `.lake/` and `__pycache__`) to `/tmp/check_s247_clean` and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check /tmp/check_s247_clean --safety-scan --include-host-hygiene --lean-audit --allow-project-import StrassenSpectrumDSI` -> **PASS (0 findings)**, then delete `/tmp/check_s247_clean`.
   - Update `VERIFICATION_RECEIPT.md` with accurate metrics, scope, and exact SHA-256 manifest of all shipped files (excluding `VERIFICATION_RECEIPT.md`).
   - Write a <=15-line receipt to `$HOME/Projects/expedition/scratch/EXT_S247_R2_RECEIPT.md`.
