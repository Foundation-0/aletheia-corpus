# OPUS56 Krawtchouk zero report (MO 515696, formal-conjectures #12691)

**Verdict: STRUCTURAL_PROGRESS.** No counterexample found. The conjecture is still open. Nothing here proves it.

## Statement
- Matches FC PR #12691 (open, `Mathoverflow515696.coeff_ne_zero`) exactly: `coeff A B k = Σ_{j≤k} (-1)^j C(A,j) C(B,k-j)`, with hypotheses `9 ≤ A ≤ k`, `2k+9 ≤ A+B`.
- The MO question has no answers. A GitHub search found no other claims about 515696.

## Reduction used by the search
- Duality: with `m = A+B-2k` and `k ≥ A`, `coeff(A,B,k) = 0` iff `R_{A,m}(k) = Σ_i (-1)^i C(k,i) C(m,A-2i) = 0`. This is a polynomial in `k` of degree ⌊A/2⌋.
- For each fixed (A,m), Descartes bisection inside the Cauchy bound finds all integer roots k ≥ A, of any size. Checked against the direct sum on 3000 random triples (0 mismatches). Every zero found was rechecked from the original sum.

## Search coverage (all exact)
- Region: **A = 9..40 × m = 9..3000, all k: 0 zeros.** About 95k (A,m) pairs, every k.
- Partial run, stopped at seal time: A = 41..80 with m ≤ 400 found 0 zeros, but did not finish. Not claimed.
- Oracle box: A ≤ 60, B ≤ 400, every k in the region: 1,673,711 triples, 0 zeros.
- A = 8, m = 9..50000: 0 zeros. A = 2..7 all have zeros with m ≥ 9: (2,79,36), (3,31,12), (4,1517,715), (5,62,28), (6,339,155), (7,1022,496). So the A-side threshold is sharp at 7 or 8, not shown at 8.
- m ≤ 8 with A = 9..~200 (partial run): m=0 gives a zero for every odd A, every k. m=3 gives the family (A, 3A+1, 2A-1) for each even A (checked for A = 2..398). Sporadic zeros: m=4: (14,84,47), (84,492,286). m=5: (23,44,31), (44,421,230), (61,116,86), (116,1103,607). m=6: (34,480,254), (62,870,463). m=8: (19,113,62), (31,183,103), (113,661,383), (183,1069,622). No zeros found for m = 1, 2, 7.

## Lean deliverable (`deliverable/`, package `KrawtchoukZero`)
- Lean 4.37.1, Init only, empty manifest. 6 modules, 36 theorems, 8 defs, 362 lines.
- `Pascal`: `coeff_succ_right`, `coeff_succ_left` (multiplying by 1±x), proved from the sum.
- `Fast`: `coeff_eq_entry`, proving the list evaluator `row` equals `coeff` for every k.
- `Parity`: `coeff_parity` (coeff ≡ C(A+B,k) mod 2) and `coeff_ne_zero_of_odd`. `Statement.conjecture_of_odd` proves the conjecture on every triple where C(A+B,k) is odd.
- `Certificates`: `boundary` (coeff 9 18 9 = -1709), 13 kernel-checked zeros outside the region, and `sharp_m` and `sharp_A7`.
- Not done, though the brief asked: a Lean proof of duality, of the reflection/m=0 law, of Lucas, or of a stripe theorem for A = 9. Duality and the m=0 law are checked only numerically.

## Verification
- `lake build --wfail`: RC 0, run under the guard.
- `AxiomAudit.lean` checks all 81 package constants programmatically: AXIOM_AUDIT_OK, axioms ⊆ {propext, Quot.sound}. In practice only `propext` appears.
- `leanchecker --fresh` on all 6 modules: rc=0 each. Total guarded run 8m20s; Certificates takes most of it.
- Source scan: no sorry, admit, native_decide, ofReduceBool, omega or Classical.
- Oracle `search/krawtchouk_oracle.py`, under `-I -B`, `-I -O -B` and `-I -B -W error`: all ORACLE_OK, RC 0. It checks 14 values three ways (sum, polynomial product, recurrence), cross-checks 18,928 values, and covers the box above.
- `search/root_search.py` gives the same output under all three modes.
- README prose gate (`--dupes --strict`): 0 failures, 0 warnings.
- `.lake` and `__pycache__` were removed before hashing. `sha256sum -c SHA256SUMS` OK (14 files).
- SHA256SUMS digest: `d45c0e59764672e066b33ba1d52393769db3a4c9e069e78aea4d4bc0c85970e8`.

## Prior art (N0/N1)
- Integer zeros of binary Krawtchouk polynomials are classical: Krasikov–Litsyn, Habsieger–Stanton, Stroeker–de Weger (degree ≤ 4). These were not reread in this sprint, so they are cited only generally.
- The parity law and the m=0 law are standard (N0). The m=8 zeros come from the MO post.
- The m=3 family, the sporadic m=4,5,6 zeros and the A = 8 gap may already be known; not checked (N1 at most).
- New here: the exact all-k root search over the stated (A,m) range, and the Init-only Lean package.

## Paths
- Work and logs: `work/` (`search.py`, `runs/`, `runs8.txt`, `lean_verify_final.log`).
- No commit, no push, no PR, no public comment.
