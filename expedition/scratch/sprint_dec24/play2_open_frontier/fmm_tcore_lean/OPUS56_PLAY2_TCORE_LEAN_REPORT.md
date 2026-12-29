# TcoreRank Lean package: final report

Location: `deliverable/` (Lean 4.37.1, core library only, no Mathlib).

## Result
- 9 Lean modules, 1050 lines (`TcoreRank.lean` plus 8 files in `TcoreRank/`), 89 source `theorem`s,
  71 `def`/`abbrev`/`structure`/`inductive`/`instance` declarations. 0 `sorry`, 0 `native_decide`.
- Headline statement `TcoreRank.summary` (new file `TcoreRank/Summary.lean`) bundles
  `T444_split`, `snf_rank_equiv_int`, `snf_rank_equiv_f2`, `snf_dyadic_equiv`,
  `tcore_dyadic_rank_le_16`, `tb_dyadic_rank_le_16`, `tcore_int_rank_le_17`, `tb_int_rank_le_17`,
  `tcore_f2_rank_le_17`, `tb_f2_rank_le_17`, `fmm444_int_rank_le_49`, `coreBin_rank_ge_14`,
  `tcore_f2_rank_ge_14`, `tcore_int_rank_ge_14`, `tb_f2_rank_ge_14`, `tb_int_rank_ge_14`.
  `dyadic16_odd` is a separate theorem, cited in the README.

## Classical.choice purge
- The `List.getD` replacement (`lget`) from the previous run was already in place.
- The new audit found one more leak: `dyadic16_odd` used `x % 2 != 0`, and the `BEq Int` instance
  goes through `Int.instLinearOrderPackage`, which uses `Classical.choice`. It is now
  `!decide (x % 2 = 0)`, which uses `Int.decEq`.
- `AxiomAudit.lean` runs `collectAxioms` on every constant in namespace `TcoreRank` and fails if any
  axiom other than `propext` and `Quot.sound` appears. Result: 299 constants (150 theorems,
  including generated auxiliary ones), all OK. Axioms used: `propext`, `Quot.sound`.
- Scratch `Taint.lean` moved to `work/scratch_taint/`.

## Verification (all run through `host_resource_guard.py --pool lean --min-mem-gib 10`)
- `lake build --wfail`: BUILD_RC=0, 71 s (mostly `Witness`, 70 s), 0 warnings.
- `lake env lean AxiomAudit.lean`: AUDIT_RC=0, 3 s.
- `lake env leanchecker --fresh TcoreRank`: LEANCHECKER_RC=0, 156 s.
- After a comment edit in `AxiomAudit.lean`, build and audit were rerun (RC=0); library unchanged.
- `verify_apros_gate.py --dupes --strict README.md`: 0 failures, 0 warnings.
- `SHA256SUMS`: 14 files, `LC_ALL=C` sorted, `.lake/` kept but excluded; `sha256sum -c` all OK.

## Scope
- Proved in Lean without extra axioms: `T444 = TA + TB`; `TB` and `Tcore` have equal rank over
  `ℤ`, `𝔽₂` and `ℤ[1/2]`; `R_{ℤ[1/2]}(Tcore) ≤ 16` with odd dyadic factors;
  `R_ℤ(Tcore) ≤ 17`; `R_{𝔽₂}(Tcore) ≤ 17`; `R_ℤ(T444) ≤ 49`; and
  `14 ≤ R_{𝔽₂}(Tcore) ≤ R_ℤ(Tcore)`. The same bounds hold for `TB`.
- The lower bound 14 is purely algebraic. It uses the 7 invertible slices of the plane
  `span{3, 20, 165}`, giving `7 · 8 ≤ 4 k`.
- Why it stops at 14: for the first slot, the LP relaxation of all slice-rank weight constraints
  has optimum 14, while the integer version admits 16 functionals. These figures come from the
  previous run's ILP log; they were not rerun here.
- Excluding 15 and 16 (exact `R_{𝔽₂} = 17`) is left to the parent study's SAT/Z3 refutation.
  `studies/fmm-444-remainder-rank17/` was not found on this host, so that companion result was not
  checked here.
