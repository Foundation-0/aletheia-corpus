# Strike 06 rescue/verify/ship — verification log (2026-12-29/30)

## Lean (original workdir, under flock on lean.lock)
- lake build: RC=0, 12 jobs, deprecation warnings only (if_pos/if_neg/if_true).
- lake env leanchecker --fresh WittGolayDualityCert: LEANCHECKER_RC=0.
- lake env lean scratch/PrintAxioms.lean: AXIOMS_RC=0. All main theorems depend
  only on [propext, Classical.choice, Quot.sound] or subsets; V_lt, cert16,
  cert18, cert20, cert22 depend on NO axioms.
- Forbidden-construct scan (sorry/admit/axiom/native_decide/unsafe/
  implemented_by/partial): zero hits in code (two comment-only matches).
- Imports: Strike06Core.Sums (no import), Strike06Core.Bits -> Sums,
  WittGolay.Rank23 -> Bits, WittGolayDualityCert -> Rank23. Init-only chain.
- Theorem count: 113 (Sums 32, Bits 30, Rank23 51); 32 defs.

## Fresh-clone verification (commit 8d26607f, PR #494)
- sha256sum -c SHA256SUMS: all 11 files OK.
- 3x R4 parity of verify_witt_golay_rank23.py: rc=0 all modes, byte-identical
  stdout SHA-256 40bf20e509184b94d7b9cb0986d20d61c130e79c214b719f8d23906d3f614576,
  zero stderr (same hash as the original workdir run).
- lake build: LAKE_BUILD_RC=0 (12 jobs).
- leanchecker --fresh WittGolayDualityCert: LEANCHECKER_RC=0.
- VerifyAxioms.lean: AXIOMS_RC=0, standard axioms only (full list in session).

## Python verifier (verify_strike06.py / verify_witt_golay_rank23.py)
- Part A: all Rank23.lean kernel facts re-derived (V_gram_zero 100 entries,
  cert4_all, |R4|=15, certRank(6,1), k_x bounds, 8+8+7 layering, moments,
  cert16/18/20/22 PtR4+PtGen+Gap).
- Part B1: F4 field axioms, cube law, B(c,c)=wt(c) mod 2, Hermitian symmetry.
- Part B2: 582 subspaces of F4^n (n=1..4): rank0 -> all even (88 cases),
  rank1 -> #odd=3M/4 exactly (154), rank>=2 -> #odd,#even <= 5M/8 (340).
- Part B3: m=1 coset odd counts in [1,3]; m=2 in [6,10], even <= 10;
  N_r <= (1/2+2^{-m-1})M exact (Fraction).
- Part B4: 27 rank-1 F2-valued Hermitian forms (dim<=3): #odd = 3M/4 exactly.
- Part C: Krawtchouk q=4 recomputed two ways (binomial + generating poly);
  6 certificates verified (R0/R1/R2 x [98,16] d=61 and [116,7] d=83),
  columns >= 0, objectives strictly negative, branch B0/B1 match theorems.

## Trichotomy verdict
UNCONDITIONAL. Case split = Hermitian rank m of B|_C in {0,1,>=2}, intrinsic
and exhaustive; branch counts are theorems (finite cores exhaustively verified
in Parts B2-B4; general arguments in verifier header). No table cell, no
extension license. [116,7]_4 d=83 tagged N0 (Sambale lp_dual prior art).

## apros gate
- README.md: PASS 0 failures 0 warnings (--dupes --strict).
- PR body (staged): PASS 0/0. Live PR body re-fetched via gh pr view 494:
  PASS 0 failures 0 warnings (--dupes --strict).

## PR
- https://github.com/Foundation-0/math0/pull/494
- branch feat/witt-golay-rank23-duality-cert, commit
  8d26607fe4245c0d2b512b2de692e277300aa394, state OPEN.
