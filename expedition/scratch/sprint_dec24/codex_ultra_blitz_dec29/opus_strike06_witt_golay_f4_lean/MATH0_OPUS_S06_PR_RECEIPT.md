# MATH0 OPUS S06 PR RECEIPT — Witt/Golay rank-23 + F4 trichotomy

- PR: https://github.com/Foundation-0/math0/pull/494 (OPEN)
- Branch: `feat/witt-golay-rank23-duality-cert`
- Commit: `8d26607fe4245c0d2b512b2de692e277300aa394`
- Study dir: `studies/witt-golay-rank23-duality-cert/` (12 files + SHA256SUMS)

## Lean (pure-Init, Lean 4.37.1, Init-only import chain)
- Theorem count: 113 (Strike06Core/Sums 32, Strike06Core/Bits 30, WittGolay/Rank23 51); 32 defs.
- Forbidden constructs (sorry/admit/axiom/native_decide/unsafe/implemented_by/partial): 0 in code.
- `lake build`: RC=0, 12 jobs (original workdir AND fresh clone of the pushed commit).
- `leanchecker --fresh WittGolayDualityCert`: RC=0 (both locations, under flock on lean.lock).
- `#print axioms` on all main theorems: only `[propext, Classical.choice, Quot.sound]`
  or subsets; `V_lt`, `cert16/18/20/22` depend on no axioms at all.
- Root module `WittGolayDualityCert.lean` re-exports the main theorems; lakefile
  `defaultTargets` trimmed to it (empty `F4Herm` stub removed, not populated).

## Python (zero-float, exact int/Fraction, 0 bare asserts)
- Verifier: `verify_strike06.py` (workdir) = `verify_witt_golay_rank23.py` (study dir).
- 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`): all rc=0, byte-identical
  stdout, SHA-256 `40bf20e509184b94d7b9cb0986d20d61c130e79c214b719f8d23906d3f614576`,
  zero stderr — identical in original workdir and fresh clone.
- Part A: all Rank23.lean kernel facts independently re-derived (Gram zero,
  cert4_all, |R4|=15, certRank(6,1), k_x bounds, 8+8+7 layering, moments, quartics).
- Part B: F4 trichotomy finite cores exhaustive — 582 subspaces of F4^n (n<=4),
  coset splits m=1 ([1,3]) and m=2 ([6,10], even <=10), 27 rank-1 forms (dim<=3).
- Part C: Krawtchouk q=4 two independent ways; 6 Farkas certificates verified
  (R0/R1/R2 x [98,16] d=61 and [116,7] d=83), columns >= 0, objectives < 0.

## Trichotomy verdict ([98,16]_4 d=61): UNCONDITIONAL
- Case split = Hermitian rank m of B|_C in {0, 1, >=2}: intrinsic, exhaustive,
  no table cell, no extension license (eliminates the quotient-lp-bounds#50 dependency).
- Branch counts are theorems: m=0 all-even; m=1 exact #odd=3M/4, #even=M/4-1;
  m>=2 #odd<=5M/8, #nonzero-even<=5M/8-1 (2-dim nondegenerate slice + coset count).
- Honest caveat: branch theorems verified by exhaustive finite enumeration +
  elementary general arguments (verifier header); NOT yet formalized in Lean.
  Delsarte-MacWilliams nonnegativity cited as classical, not re-proved.
- [116,7]_4 d=83: tagged N0 (already in Sambale lp_dual changes); re-verified only.
- [98,16]_4 61->60: tagged N1 (strict over tables checked; searches recorded;
  not a claim of first publication).

## apros gate (verify_apros_gate.py --dupes --strict)
- README.md: PASS, 0 failures, 0 warnings.
- PR body (staged): PASS 0/0; live body re-fetched via `gh pr view 494`: PASS 0/0.
- Zero em dashes, zero @-mentions, zero internal IDs, zero host paths in both.

## Cleanup
- Both staging dirs (`math0_witt_golay_rank23`, `..._verify`) deleted; 0 remain.
- Full log: `scratch/S06_VERIFICATION_LOG.md` in the workdir.
