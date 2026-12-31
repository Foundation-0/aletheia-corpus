VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:14

**How this was checked.** I had no shell, so nothing was executed. I read all 27 files in full and checked the algorithms and proofs by hand. I did not recompute SHA-256 values or stdout digests. The receipt and the manifest do agree on every source digest. I also could not open the cited Lazić–Oguiso–Peternell Proposition 2.2(ii), so Theorem V2.1 is audited conditional on it.

## P0
None. I found no false theorem, wrong certificate value or fabricated check.

## P1

**P1-1. The manuscript claims a verification that does not exist.** `MANUSCRIPT.md:41`
- **Claim:** "All inertias, compatibility, and the alternating property were re-derived independently over `Q(i)`."
- **What the code does:** the only `Q(i)` code is `rank_qi` and `hodge_numbers_qi` (`vector1_positivity.py:240-277`). It computes only `h^{1,0}`, `h^{0,1}` and opposedness. Every inertia, compatibility and alternation check is over `Q` (`vector1_positivity.py:189-220`, `independent_checks.py:906-927`).
- **Weak companion test:** `vector1_positivity.py:198` tests only `S(u,u)=0` on basis vectors. The symmetric form `[[0,1],[1,0]]` passes that test and is not alternating.
- **Repair:** write "Hodge numbers and opposedness are computed over `Q(i)`; inertias, compatibility and alternation are re-derived over `Q`." Change line 198 to test `S^T = -S`. Then update the section digest and reseal.

**P1-2. The unit-corner evidence is overstated.** `MANUSCRIPT.md:89-93,234`; `vector1_unitcorner.py:125,57,244-262`
- **Inflated count:** by my count of the source, the "457/457 checks" break down as follows. This contradicts Part 7, which says guards count for nothing.

| Kind of check | Count |
|---|---|
| "q-integral entry" guards | 324 |
| Matrix-invertibility guards | 32 |
| Algebraic identities true by construction (`zeta = z/(ab)` compared with itself, diagonal rescaling) | 84 |
| Substantive checks | 17 |

- **Unverified scope:** the text says the representations "share the closed image group `H`". The code checks only equality mod 25.
- **Mislabelled number:** the "126 classes" are exponent triples in the box `[-3,3]^3`. They are not homothety classes, and a larger box changes the count.
- **Repair:** report the 17 substantive checks and say "126 diagonal exponent triples in `[-3,3]^3`". Add the missing proof line: for any 5-adic unit `u`, the closure of `<I+uE13>` is `I+Z_5 E13`, so the closed images agree and therefore so does `Fix(H)`.

**P1-3. `--check` can pass while running unsealed code.** `run_r4.py:293-309,474-481`; `test_poly_pure_upgrade.py:7-8`; `compute_3a.py:13-14`
- **Failure mode:** the runner hashes only a fixed list of names and never rejects extra files. These companions run `sys.path.insert(0, '.')` before `from fractions import ...`, which undoes the `-I` isolation.
- **Concrete case:** put an unlisted `fractions.py` in the bundle directory. Both scripts import it instead of the standard library. If it preserves stdout, `--check` and `sha256sum -c` both pass.
- **Repair:** make `preflight` and `gate` fail unless the directory listing equals `DELIVERABLES + (SUMS,)`. Import all standard-library modules before changing `sys.path`, and append the script's own directory instead of prepending `'.'`.

## P2

1. **`STUDY_REPORT.md:11`:** the unescaped pipes in `` `|G_8|^2=72` `` split the table row, so standard GitHub rendering drops the value 72. Write `\|G_8\|^2=72` or `T(G_8,G_8)=72`.
2. **`MANUSCRIPT.md:91/93` and `198/200`:** paragraph breaks fall mid-sentence. In line 198 the symbol `t` ("common residue `3t mod 8`", "`t = 327`") is never defined and clashes with `t_i`. Rejoin the sentences and define `t`.
3. **`MANUSCRIPT.md:222` vs `:229`:** wall 2 is "1a plus clause-3 jointly" in the text but "1a (+1b data jointly)" in the table. Pick one.
4. **Internal process language in a "clean public edition":**
   - `MANUSCRIPT.md:1,246,252,264` has "Round 3", "Round-1 claim", "original brief" and an undefined "Result 4(c)".
   - `vector1_positivity.py:4` has "the positivity theorist".
   - `vector1_unitcorner.py:3` has "verification demand item 5".
   - `stab_reverify.py:96,295,768,920` has "peer" and "CONES doc".
   - The hygiene scan catches none of these. Remove them.
5. **`MANUSCRIPT.md:49,79`:** the headings say "(machine-verified)", but the general theorems are proved in prose or cited. The code checks witnesses and the free-ring identity. Say "witnesses machine-verified".
6. **`verify_hg_frontier.py:1225-1234`:** the text says the verifier "computes the intertwiners", but the equations `c=0` and `d=0` are typed in and then confirmed. Build the rows from `T rho_0 = rho_1 T`.
7. **`README.md:15`:** the "two exact Jacobian implementations" (`rank_strike3.py:50-73`, `vector1_positivity.py:771-790`) use essentially identical code. Say "two copies", or write a real alternative such as symbolic differentiation.
8. **Collision searches:**
   - `vector1_q8sq_hunt.py:52-60` includes both `v` and `-v`, so 340 candidates are 278 distinct pairs. The 62 distinct pairs from that stage are already settled by the parity theorem.
   - The script never reports how many pairs had equal datasets.
   - `vector1_positivity.py:884` passes automatically when no two samples share a dataset.
   - Report distinct pairs and actual dataset collisions.
9. **`MANUSCRIPT.md:172`:** `S(L^4)=3` is correct (I checked it by hand), but the code only tests `vol > 0` (`verify_hg_frontier.py:2158`). Add an exact comparison.
10. **Dead or wrong code:**
    - `verify_hg_frontier.py:654-671` is a shadowed `main()` that calls undefined functions.
    - The "independent secondary route" helpers in that file (`jordan_comp`, `sharp_comp`, `omul_cd` and others) are never called.
    - The comment at line 39 wrongly says `run_r4` re-verifies the registry.
    - `tannakian_core.py:160-162` returns a wrong image basis. For `[[1,0],[1,0]]` it gives `(1,0)` instead of `(1,1)`. It is unused.
    - `quotient_algebra.py` is unused, marked deprecated and described as "correct only by luck". Delete all of these.
11. **`vector1_unitcorner.py:125`:** the guard tests `denominator % 25 != 0`, not coprimality, so `1/5` passes it. `pow` then raises, so it still fails closed. Use `gcd(d, q) == 1`.
12. **`verify_hg_frontier.py:880,1035`:** the "pure iff" docstrings are false. `x^4+1` at `Q=1` is pure and irreducible, but the function returns False. No verdict depends on this. Say "sufficient test; False may mean undecided".
13. **`stab_reverify.py:765`:** the log says 120 triples × 2 matrices, but the loop runs 60 × 2.
14. **Coverage limits worth stating or closing:**
    - The 12 math mutants touch 7 of the 22 non-prose groups and no companion script.
    - The oracle covers no truth-table cell, Jacobian rank or restricted-pairing result.
    - The oracle's kappa check repeats the verifier's formula (`independent_checks.py:1178`).
    - `verify_vector3.py:9` takes its algebras from the verifier it supports.
    - `run_r4.py:233-235` does not ban `/` in companions. I found no float leakage there.

## Verified strengths

- **Counts:** I recounted the comparisons by hand from the source and got exactly 5,691 items, 41 checks and 23 groups. The suite totals 27 cases (12 math, 2 prose, 12 refusals, 1 control).
- **Theorem V2.1:** the saturation-index argument is correct given the cited semiampleness result. `I g_m` lies in `M`, so `k_m` divides `I` and `c_2.f(m) <= 24 I`, which contradicts quadratic growth. The hypotheses are stated.
- **Riemann-Roch lock:** the diagonal defect 1 forces `kappa` into `6Z`, and `c_2` into `12 Lambda^v` follows from integrality. The companion checks integrality on all basis triples, which is enough for all four lattices.
- **Glennie data:** the witness Gram determinants are 36 and 72, giving a bound of exactly 72. The matching `Q_8^2` bound is 16, also attained.
- **Strike 3:** the multidegree is `(3,3,3)`, so four nodes per coordinate suffice for the parity and slope identities. The question of global determination is honestly left open.
- **Stabilizers:** 78 exact kernel elements plus rank 651 at two primes pin the dimension. The inequality is used in the valid direction, and 78/52/61/52 with orbits 26/17/26 are consistent.
- **Finite algebras:** I recomputed W1's `-12`, `-4`, its middle form and `S(L^4)=3` by hand. The W2 signature and the `12Ln - L^3` radical are also correct.
- **Seidel data:** the determinants 2048/2112/2160, the `t_i` formula, `5402 = 2 (mod 4)`, the odd-order switching gauge and `M = 3J (mod 4)` all check.
- **Exactness:** there are no bare asserts or float literals, and every companion division acts on `Fraction` values.
- **Mutation and seal logic:** a kill requires the named failure, its diagnostic, exit code 1, empty stderr and no `ERROR` line, so crashes never count. All three interpreter modes are run and compared at seal time. The manifest covers every delivered file except itself.
