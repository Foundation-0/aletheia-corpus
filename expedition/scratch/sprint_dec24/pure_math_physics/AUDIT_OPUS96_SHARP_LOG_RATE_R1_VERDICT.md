VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:6

## Method and execution limits

**Files read in full (all 9):** `MANUSCRIPT.md`, `README.md`, `verify_sharp_log_rate.py`, `independent_oracle.py`, `mutate_sharp_log_rate.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`. The directory listing showed no hidden or unlisted entries.

**Not executed.** I had no shell. I did not run any script, recompute any SHA-256 (manifest or stdout digests), test mode parity, or time anything. The sampled rate and weighted brackets are therefore not numerically reproduced. I checked only that the algorithms producing them are sound.

**Re-derived by hand; all correct:**
- **Telescoping system.**
  - Scaling by 3^n gives Δ³g = B(n)g_{n+1} + (27Q−1)g_n, and V_{n+1}−V_n = −a_n g_n.
  - The forward system, its converse, and backward extension using Q(n)≠0 all hold.
- **Matrices.** DM = cI row by row with c = 1−a−b = 27Q(n). A left inverse of a square matrix is two-sided.
- **Exclusion of negative V.**
  - The kernel (n−1−k)[b_k − (n−2−k)a_k/2] is right, and so is the polynomial p(n).
  - The choice d = ⌈2/K⌉+2 makes the kernel nonpositive for k ≤ n−d−1. The window bound and the induction then close.
  - The argument does not use the sign of Q, so using it to exclude Q<0 is not circular.
- **Tail bounds.**
  - 0<z<y<x follows, then G=0 with weights k−n+1 and C(k−n+2,2).
  - 27Q(n)x_n ≥ 3a_{n+1}x_{n+1} also follows.
- **Existence.**
  - The sets C_T are nonempty, compact and nested.
  - Every later state stays in the octant, and x_n>0 is strict because a+b>0 and the states are nonzero.
- **Rate.**
  - The identity L̃_{n+1} = (1−h)L_n − (b/h)x_n is exact, and b/h ≤ h²/K.
  - The multipliers 1, r, r² are right, with r = 1+O(1/n) and 1/n = o(h_n) because j/3 ≤ 2/3.
  - Summing gives the leading term of log L_n.
  - The passage to log x_n is valid: 0 ≤ log L_n − log x_n = O(log n) = o(n^{1−j/3}).
- **Examples.**
  - K=1/9 works for both families.
  - The unshifted increment is −1/3+32/40−1/24 = 17/40, with g_4 = 100.5 > 0.
  - The negative-Q example is right. Both logarithm remainder bounds are right.

The manuscript does not claim that B(n−1) is logically necessary. It shows only that monotonicity fails without the shift, which is accurate.

**Checked statically in the code:**
- **Independence.**
  - The oracle imports nothing from the primary. It obtains the cone matrix by conjugating the companion matrix.
  - It uses Newton rather than bisection for cube roots, and −log(1−u) rather than artanh for logarithms.
- **Exactness.** I found no float path, true division, or negative exponent.
- **Check counts.** Counting checks by hand gives 8521 (primary) and 9583 (oracle), both matching the receipt.
- **Mutation anchors.** All 35 source anchors occur exactly once.
- **Crash controls.** They are injected inside the active `try` scope, and all six exception types should classify as crashes.
- **Guards.**
  - The manifest is compared as raw bytes, so CRLF is rejected.
  - `verify_bundle.py` checks for symlinked root components before resolving.
  - It also refuses `TMPDIR` inside the root, and unlisted entries, directories and dangling symlinks.
- **Tracking strings.** I found none in the code or prose.

## P0

None.

## P1

**P1-1. The semantic mutation suite never shows that the mathematical checks kill anything.**

*Primary.* `certificate()` calls `check_observations` first (`verify_sharp_log_rate.py:385-386`), which compares results with a table of typed expected values (lines 261-277). Every semantic mutant is required to change the probe output, so all 35 should stop there with a `probe …` refusal. `algebra`, `finite_sums`, `family` and `boundaries` are never reached.

*Oracle.* Semantic mutants are sent only through `--probe-file` (`mutate_sharp_log_rate.py:158`), which runs `check_probe` alone. `companion_symbolics`, `finite_sums`, `check_boundary` and `summarize` are never exercised by them.

*Consequence.* Deleting `algebra()` and `finite_sums()` from the primary would leave the count at 35/35. The refusal label is discarded (`outcome`, line 98), so the receipt cannot reveal this. These are known-answer refusals, not stored-digest mismatches, and most oracle probe values are genuinely recomputed. Even so, `semantic_mutants=35` is not evidence that the identity layer works.

*What the later layers would do.* I traced each mutant by hand with the probe table ignored. I expect 33 of 35 to be refused mathematically. The other two are:
- **`update lower extremum` is a weak mutant.** Both families have r_n>1, so `min(1, lo, lo**2)` and `min(1, lo)` both equal 1 at every sample. Only the literal `16/25` kills it in the primary. The oracle's expected value is also a typed square (`independent_oracle.py:237`), not a derived extremum. The `comparison` probe (line 238) is typed in the same way.
- **`log range exponent`** still gives a valid but looser bracket. Only the probe width test catches it, short of the certificate comparison. That is an appropriate kill, but it should be labelled as a precision mutant.

*Fix:*
1. Add a primary mode that skips the probe table and the certificate byte comparison, and require refusal there.
2. Record and assert the refusal label for each mutant.
3. Test the update bounds directly on synthetic states with r<1 and r>1, including a state supported only on Z.
4. Add some source mutants of the oracle's own identity and interval code.

## P2

1. **`mutate_sharp_log_rate.py:202` resolves `--root` without a symlink check.** `verify_bundle.py` checks first, so the bundled path is safe. Running the mutation script directly accepts a symlinked root.

2. **There is no runtime version or platform guard.** `README.md:7` requires Python 3.10+, but nothing checks `sys.version_info`. The platform assumptions are also undocumented: a `/tmp` default, GNU `sha256sum`, and refusal of any root beneath a symlinked system directory.

3. **The mutation timeout may be tight.** `execute` allows 60 s for the whole mutation component (`verify_bundle.py:123`). That component starts about 148 subprocesses, including 28 on altered certificates, and each of those may itself take 30 s. A slow machine could report `REFUSED bundle` for a sound bundle. Use a larger or per-component limit.

4. **`crash_as_kill` cannot be nonzero in a printed report.** Any status other than `crash` raises `RuntimeError` first (`mutate_sharp_log_rate.py:185-190`). This fails closed, but the counter and the `== 0` test in `verify_bundle.py:154` carry no information. Either collect all outcomes before failing, or describe the value as an invariant.

5. **One step in the finite-certificate argument is unstated.** `MANUSCRIPT.md:178` refers to an undefined "surviving trajectory", while `README.md:16` claims bounds for every infinite positive tail. The claim is true, but a solution may become positive only after index 520. Add that its state is eventually in the octant and that the inverse maps, valid for all n≥1 in these families, pull it back to every earlier index. Also state N≥1 explicitly at line 117.

6. **Notation and dead code.**
   - `M` is both the forward matrix and a maximum (lines 58 and 83).
   - `D` is both a matrix and Δg_n.
   - `p(n)` sits beside `P(n)`.
   - `N` has several roles.
   - The `from math import isqrt` exemption in `verify_bundle.py:99-100` is unused and contradicts the import allowlist, so remove it.
