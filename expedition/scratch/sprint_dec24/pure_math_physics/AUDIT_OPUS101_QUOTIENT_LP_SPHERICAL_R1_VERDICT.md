VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:8

The proofs hold up under hand re-derivation, and I found no unsound step. The verdict is conditional: this session had only file read and search tools, so I executed nothing.

## Method and execution limits

**Read in full:** `MANUSCRIPT.md`, `README.md`, `verify_spherical_tightenings.py`, `independent_oracle.py`, `mutate_spherical_tightenings.py`, `verify_bundle.py`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

**Not read in full:** `CERTIFICATES.json` (9,665 lines) is too large to print here.
- I read lines 1–110, every `atoms` list, every `B` block, all row headers and margins, and the `cap` object.
- I pattern-scanned the rest. It has no floats, exponents, non-ASCII bytes or carriage returns, and no negative `a_j`.

**Not done, because nothing could be run:**
- I did not recompute any SHA-256 hash.
- I did not check the positive-semidefinite (PSD) blocks or the pair and triangle polynomial identities on the certificate data.
- I did not replay any mutant, crash control or the read-only replay.
- Mutant outcomes below are source traces, and `BUNDLE_RECEIPT.json` is not independent evidence.
- Citations were not checked against the papers, since you limited me to the snapshot.

**Re-derived by hand:**
- **LP setup:** the Gegenbauer recurrence, ODE and normalization, weak duality, and the dilation step.
- **Tail:** the energy contraction for all k ≥ 64.
- **Three-point dual:** the repeated-pair and diagonal decomposition, and the patch and Chebyshev square identities.
- **Cap:** the whole dimension-5 argument.
- **Numerics:** the row checks listed under Confirmed strengths.

## Findings

### P0
None.

### P1

**P1-1. A symlinked parent path component is not rejected at any entrypoint.**
- **Where:** `verify_spherical_tightenings.py:58`, `independent_oracle.py:33`, `mutate_spherical_tightenings.py:33`, `verify_bundle.py:32`.
- **Problem:** each calls `os.lstat(path)` once, before `.resolve()`. `lstat` declines to follow only the final component. With `/link -> /real`, `--root /link/bundle` passes and is then silently resolved.
- **What works:** a symlink as the final component is correctly rejected.
- **Impact:** the required control is missing, but the theorems are unaffected because contents are still hashed and verified.
- **Fix:** `lstat` every component of the absolute, unresolved path, and add a control for this case.

### P2

**P2-1. The AST scanner has bypasses, and its dynamic-eval rules are never tested.**
- **Where:** `mutate_spherical_tightenings.py:44-88`.
- **Aliased math:** the math rule (line 64) matches only the literal name `math`. `import math as m; m.tan(1)` and `m.hypot(3, 4)` are therefore accepted, and both return floats.
- **Other routes:** `x.__truediv__(y)`, `json.loads("0.5")` and `vars(__builtins__)["eval"]` are also accepted.
- **Missing controls:** none of the 18 controls covers `eval`, `exec`, `compile`, `__import__`, `getattr`, `pow` or `assert`.
- **Impact:** I saw none of these constructs in the four shipped scripts.

**P2-2. `crash_as_kill` is a constant, not a measurement.**
- **Where:** `mutate_spherical_tightenings.py:299` hard-codes `crash_as_kill=0`. `verify_bundle.py:95` then requires it to be 0, which is tautological.
- **Related:** the clause at line 203 compares against `REJECT algebra <ExceptionName>`, a string the engines would not print even if they swallowed the crash.
- **What works:** the remaining conditions at lines 204–205 (empty stdout, guarded function in the traceback, exact last line) do real work.
- **Fix:** count the misclassified crashes.

**P2-3. Three of the 13 mutant pairs do not test a mathematical obligation.** This overstates line 108 of the harness and `MANUSCRIPT.md:291`.
- **"Tail starts early"** (harness lines 124–126): starting at 63 is still mathematically valid. It dies only on the hard-coded counts 64 (`verify_spherical_tightenings.py:464`) and 66 (`independent_oracle.py:526`).
- **"Missing LP row"** (lines 142–145): this is a set-coverage check.
- **"Off-diagonal mass"** (lines 160–163): it edits the guard itself, so valid data fails a wrong predicate.
- No kill uses a stored digest.

**P2-4. The "contact" style is unexercised.**
- All 11 certificates have `"style": "bv"`, and none has a `[0,0,0]` patch entry.
- **Dead branches:** `verify_spherical_tightenings.py:288-289, 342-345, 360, 390-391` and `independent_oracle.py:317-325, 480-482, 487-488`.
- **Asymmetry:** only the primary verifier checks contact equality.
- `MANUSCRIPT.md:188` and `:201` describe the style without saying no row uses it. Remove it or disclose that.

**P2-5. Internal document references remain in public source.** `independent_oracle.py:254` says "from REPORT text" and `:268` says "REPORT 'precise basis rules'". No such file is in the bundle.

**P2-6. There is no Python-version or POSIX check, and no stated requirement.**
- `zip(..., strict=True)` needs Python 3.10 or later (`independent_oracle.py:625`, `mutate_spherical_tightenings.py:182`). Older versions fail with an uncontrolled `TypeError`.
- The 0444/0555 checks at `verify_bundle.py:68-73` assume POSIX modes.
- `MANUSCRIPT.md:289-298` and `README.md` mention neither.

**P2-7. The "previous cutoff" of 23/50 has no source.** `MANUSCRIPT.md:253-257` presents 3/16 as an improvement on it without saying where 23/50 comes from. Section 5 disclaims priority only for the eleven rows, not for the cap.

**P2-8. One citation title appears truncated.** `MANUSCRIPT.md:277` gives "Universal bounds for spherical codes". From memory, the title of arXiv:1906.03062 continues ": the Levenshtein framework lifted". Please check it, along with the end page 1360.

## Confirmed strengths

### LP separation
- **Setup:** the recurrence, the ODE coefficient rule and `P_k(1) = 1` are correct. Weak duality holds over ℝ, not just ℚ.
- **Uniform tail:** with r = P_{k−1} − xP_k and h = 1 − x², I get E_{k+1} = P_k² + ρ²r²/h ≤ E_k. This covers every k ≥ 64, including the overlap at 64. The x = −1 atom in row b72 is handled by parity, and the integer rounding is genuinely outward.
- **Dilation:** 1 + (1+m)(v−1) ≥ m² > 0 is correct.
- **All 11 rows:** the atom weights sum to M − 1 and every atom is at most s.
- **Margins:** I reproduced the stated margin numerically at the listed degree for ten rows. For s16 (listed degree 7) I checked only degree 1, which gives nearly the same value.
- **Dimension 4 tail:** I derived √E₆₄ ≤ (1+|P₆₃|)/(65 sin θ) independently. The summed tail is below 0.45 in all five rows, so there is ample room.
- **Row s13:** I checked every degree by hand, to about five digits. Degrees 1–12 were computed directly and k ≥ 13 follows from an analytic bound. The minimum is about 0.02477.
- **Remaining rows:** for the other ten, strict positivity at intermediate degrees rests on the programs. For d ≥ 5 my tail check was only an asymptotic estimate.

### Three-point bound
- The three repeated-pair placements sum to T_iT_j + T_i + T_j for k = 0, and to (1−x²)^k T_iT_j for k > 0. All-equal triples contribute only through F₀.
- The coefficients 3H, 2b₁₂ + b₂₂ and (n−1)² balance exactly. Both programs implement this correctly by different routes.
- I reproduced the s13 objective numerically: U ≈ 12.9434 = 64717/5000.

### Dimension-5 cap
- The derivative numerator is su − v, and su ≤ s² < √3/4 ≤ v, so J decreases in both variables. The maximum is at the corner, where J = 9/25 exactly.
- The oracle's alternative factorization is correct, and R(1+R)² ≈ 0.2644 exceeds 4s⁴ ≈ 0.2123.
- Equality at the cutoff, distinctness of the projected points and the sharpness witnesses all check out.
- The count of 15 depends on the s16 certificate, whose PSD blocks and identities I could not recompute.

### Verification code
- **Independence:** the two engines share no code. One uses a Chebyshev basis with fraction-free elimination, the other monomials with rational Schur complements. I found no floats in either.
- **Mutants:** by source trace, all 26 should die with their stated messages, subject to P2-3.
- **Tamper cases:** the 12 separate cleanly into 9 algebra and 3 input rejections.
- **Crash controls:** all 12 inject into functions that are actually called, and neither engine's handlers would catch them.
- **Bundle hygiene:** the carriage-return, final-newline, inventory, `TMPDIR`-inside-root and read-only-mode logic is sound. I found no host paths. The scope wording in Section 5 is otherwise measured.
