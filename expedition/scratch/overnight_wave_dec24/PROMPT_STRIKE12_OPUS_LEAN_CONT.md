ALETHEIA-SCOPE: pure-lean

# Continuation & Completion of Zero-Mathlib Lean 4 Formalization: Reversible-Mixture Polytope (`RevPolytope` -> `Foundation-0/quotient-lp-bounds`)

You are continuing and finishing an in-progress zero-Mathlib Lean 4.37.1 library that already has 9 modules (~232 KiB) written in `/tmp/wt_strike12_rev_polytope_lean/certificates/reversible_mixture_polytope/`:
- `RevPolytope/Basic.lean`
- `RevPolytope/Finite.lean`
- `RevPolytope/OrientedBarrier.lean`
- `RevPolytope/TightBlocks.lean`
- `RevPolytope/AllNIntegrality.lean`
- `RevPolytope/CycleRows.lean`
- `RevPolytope/RowInequality.lean`
- `RevPolytope/HeightWitness.lean`
- `RevPolytope/GeneralCycleHierarchy.lean`
- `RevPolytope.lean`

Original full specification for reference: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/PROMPT_STRIKE12_OPUS_LEAN.md`
Ground-truth Round 2 proofs if needed: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/round2_astra/ROUND2_AUDIT_AND_LEAN_BLUEPRINT.md`

## Exact Remaining Tasks (Finish Cleanly & Ship PR!)
1. Inspect `git status` and run `flock /tmp/aletheia_lean_build.lock lake build` inside `/tmp/wt_strike12_rev_polytope_lean/certificates/reversible_mixture_polytope/` to see the exact remaining compiler errors/warnings (it was compiling `GeneralCycleHierarchy.lean` when the previous session hit its wall-time limit).
2. Fix any remaining build errors/warnings across all modules, verify all core results from `PROMPT_STRIKE12_OPUS_LEAN.md` are cleanly proved with **0 `sorry`, 0 `native_decide`, 0 warnings**, including:
   - Universal oriented-subgraph / spanning-forest barrier (`RP-1`) & height-graded witness,
   - `F_N = cl(conv(R_N)) = T_N` for ALL `N >= 2` via tight-set contraction with labeled ports (`AllNIntegrality.lean`) + strict separation `T_N < C_N` for all `N >= 4` (`15/4 > 3`),
   - Unconditional asymmetric closure of `C_3` rank-2 supremum `(1 + 2*sqrt(2))/7` (`7 a^2 - 2 a - 1 < 0`),
   - Exact `C_4` (`1/2, 4/7, 2/3, 3/4`), `C_5`, and general rank-2 law `n t^{n-1} + (n - 1) t^n = 1` (`GeneralCycleHierarchy.lean`).
3. Add `Audit.lean` (environment-level audit verifying ONLY `{propext, Classical.choice, Quot.sound}`, `0 sorry`, `0 native_decide`, exact stated/audited theorem and declaration counts).
4. Run `flock /tmp/aletheia_lean_build.lock "$HOME/.local/bin/leanchecker" --fresh RevPolytope` — MUST exit `0`.
5. Run planted fault tests in a temporary copy (never committed): `sorry`, custom `axiom`, `native_decide`, and >= 3 corrupted constants must fail build/audit cleanly.
6. Write plain-English, first-principles `README.md` + `SHA256SUMS` (`sha256sum -c` PASS!).
   - **STRICT HYGIENE:** ZERO em dashes (`—`), ZERO internal IDs (`Strike`, `Round`, `Wave`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Track S*`, `CS-*`, `RP-*`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names, ZERO secrets, ZERO ML/attention terminology.
7. Commit cleanly on branch `feat/reversible-mixture-polytope-lean`, push to `origin` (`Foundation-0/quotient-lp-bounds`), re-verify `sha256sum -c SHA256SUMS` + `lake build` + `leanchecker --fresh RevPolytope` from a **fresh clone** of the pushed commit!
8. Open PR on `Foundation-0/quotient-lp-bounds` (`gh pr create`), confirm `OPEN` and `MERGEABLE`, remove `/tmp/wt_strike12_rev_polytope_lean` (`git worktree remove --force /tmp/wt_strike12_rev_polytope_lean`) and any temp clone, and write a concise `<= 30`-line summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike12_rev_polytope/lean_opus/SUMMARY_STRIKE12_LEAN.md`
   (PR URL, commit SHA, exact theorem & declaration counts, `leanchecker --fresh` RC, axiom audit, planted fault results, and any tightenings discovered).
