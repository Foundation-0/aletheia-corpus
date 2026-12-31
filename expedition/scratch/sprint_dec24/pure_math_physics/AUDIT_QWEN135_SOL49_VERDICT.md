VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 6 | P2: 4

## Audit method
All 9 files read in full. Every theorem, identity, counterexample, construction, and census count was hand-checked with exact rational arithmetic; code paths were traced statically. No scripts were executed (plan mode is read-only and no shell tool is available), so SHA-256 digest values and wall-clock parity were checked for structural/internal consistency only, not recomputed by running the seal. All hand-checkable mathematics and program logic were verified.

## P0 — Mathematical / soundness defects: none
Hand-verification confirms the mathematics is sound:
- **Thm 1** identity `Δ_coll = (2/N)Σ_i (1/n_i)Σ_{j<l} C_ij C_il` and the four-way equivalence are correct; the bound `Δ ≤ 1−1/m` follows from row-sum Cauchy–Schwarz. **Thm 2** stationarity/double-stochasticity and `detailed balance ⇔ C_ij=C_ji` are correct.
- **Census** totals independently recomputed from Stirling numbers: N=2:1×2=2; N=3:4×6=24; N=4:14×24=336; N=5:51×120=6120; total **6,482**. C₀ column (2,12,96,720) matches a hand count of fiber-permuting permutations; C₀+C₁+C₂=830+4548+1104=6482. No off-by-one.
- **Thm 3/4** depth bound `h ≤ N−m+1`, sharp cycle construction (`D_k=m+k−1`, `k*=N−m+1`) and balanced de Bruijn-style lower-bound construction (greedy cyclic 0/1 completion with balanced prefix/suffix marginals) are correct; case counts 55 and 413 match the loops.
- **Thm 5** centralizer obstruction converse (same-cycle shift, different-cycle `T^r`, equal-period swap) is sound; torus, minimal-branching, and binary-shift witnesses all hand-verified (incl. `Δ=1−g/q`, `D₂=q²/g`).
- **Thms 6–9** Cayley–Hamilton cutoff, gauge decomposition, weighted min-norm inverse, and trace identity are correct; rank-deficient `A⁺=(1/4)[[1,1],[1,1]]`, weighted `R_W=[[0,2/5,3/5],[1,−2/5,−3/5]]`, coordinate-exchange and two-mode values (3, 13, 381, 39801) all recomputed exactly.
- **Thm 10** risk/pairwise identity and the lower bound `(δ²/2N)(N−D)` are correct (the `1/n_w` factor cancels `n_w(n_w−1)` → `n_w−1`); all 9 isospectral risk table entries hand-recomputed and match. Minimality claims (m≥3, N≥4) are justified.
- **Exactness:** zero float literals and zero bare `assert`s in all four scripts (confirmed by search; `verify_bundle.py:146` only references `ast.Assert` to forbid it). All division is `Fraction`/`int`-floor; JSON guards reject floats. Primary and oracle share no functions/modules (witness tuple constants are shared mathematical data, not code).
- **Mutation rigor:** 29 anchored semantic mutants × 2 modes = 58 paired baselines/mutants; every mutant is a genuine semantic edit producing a clean labeled rejection (no crashes); negative control forces `wrong_scorer=0`, `crash_controls=29`; tamper and symlink/temp path controls are non-vacuous and reject before any recursion. Receipt counts (58/58/0/29/0/1/1/4/12) are internally consistent.
- **Scope honesty:** N0/N1/N2 accounting is consistent; the physical-limitation and synthesis paragraphs explicitly disclaim thermodynamic/continuous/spacetime extrapolation.

## P1 — Must-fix proof/code gaps (oracle completeness claim overstated)
`README.md:38` and `independent_oracle.py:2,6` claim the oracle "recomputes **every** certificate value from first principles." Several published values are not genuinely recomputed:

1. **Weighted inverse not independently recomputed (dead code).** `independent_oracle.py:550` computes `R_w_got = pseudo_inverse_full_rank(A_w)` — the *unweighted* pseudoinverse `[[0,1/2,1/2],[1,−1/2,−1/2]]`, which differs from the published W-weighted `R` — and never uses it. Lines 553–554 only check `R_expected·A = I`, satisfied by *any* left inverse; `wi["W"]` is never read. The defining property `R_W=(AᵀWA)⁻¹AᵀW` is therefore not independently verified.
2. **`balanced_construction_cases` copied, not recomputed.** `independent_oracle.py:570` sets `summary["balanced_cases"] = cert["balanced_construction_cases"]`; the 413 lower-bound constructions are never independently re-run or recounted.
3. **Binary-shift `pi_xor` fields unchecked.** `independent_oracle.py:498–513` verifies `k_x0`, `k_xor`, `delta_x0` only; the certificate's `pi_xor.counts` and `pi_xor.delta` are never recomputed/compared.
4. **SL₂ `P`/`mu` not recomputed; products hardcoded.** `independent_oracle.py:472–476` hardcodes `mu0_p01=F(1,2)*F(1,2)`, `mu1_p10=F(1,4)*F(0)` instead of deriving from `t_sl2/p_sl2`; `sl2["P"]` and `sl2["mu"]` are never checked.
5. **Equal-fiber `P` matrix unchecked.** `independent_oracle.py:484` verifies only `delta`; `ef["P"]` is never compared.
6. **Isospectral premise and `amp_C` unverified.** `independent_oracle.py:559–567` recomputes risks from the *certificate* matrices (never reconstructed from the media) and never checks `iso["amp_C"]`. Neither script verifies the eigenvalue claim `{1,1/2}` (`MANUSCRIPT.md:285`); the primary's only related check is a tautology (see P2-2). The falsification's central isospectrality premise is hand-true but machine-unchecked.

The mathematics behind all of these is correct (hand-verified above); these are coverage/claim gaps against checklist items 2 and 4, not soundness errors. Fix by genuinely recomputing the listed values (or narrowing the "every value" claim to what is actually recomputed).

## P2 — Minor polish
1. **Notation collision.** `MANUSCRIPT.md:197` defines the amplification *scalar* `A_k = ||R_k||_F²` while `A_k` is the observability *matrix* (§4; `MANUSCRIPT.md:226` "A_2 = [[1,1],[1,b]]"). Rename the scalar (e.g. `𝒜_k`/`amp_k`).
2. **Vacuous check.** `verify_equilibrium_observer.py:448` (`medium_factorization`) asserts `diag(1,2)·diag(1,1/4)=diag(1,1/2)`, a tautology verifying nothing about isospectrality. Replace with a characteristic-polynomial/eigenvalue check or remove.
3. **Algorithmic-independence nuance.** The oracle's rank-deficient `independent_minimum_norm_inverse` uses an RREF row-space basis — the same algorithm as the primary's `reduce_rows`/`filt` (code is distinct). README's "different algorithms" is slightly overstated for this path.
4. **Implicit `kstar` check.** `minimal_branching_obstruction.kstar=null` is not explicitly oracle-checked (it is implied by `counts=[2,3,3,3]` with N=4); add an explicit assertion for completeness.

## Bottom line
No mathematical defects; the bundle's theorems, census, witnesses, exactness discipline, and mutation controls are sound and honestly scoped. The verdict is **PASS_WITH_FIXES** solely because the independent oracle does not actually recompute every published certificate value it claims to (P1-1…6), plus minor polish (P2). Addressing the P1 coverage gaps — most importantly the weighted-inverse dead code — would bring the bundle to a clean PASS.
