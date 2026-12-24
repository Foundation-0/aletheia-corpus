# Round-2 Repair Strike (`vpvnp-3cnf-hc-projection-bss-wall`): Close All 4 Adversarial Audit Defects in Lean 4.36.0

**STRICT SCOPE:** Stay strictly inside `$PWD` (`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection`). Do NOT push, do NOT run `gh`, and do NOT read files outside `$PWD`.

## Independent Audit Findings to Fix (Commit `62ce65fe`)
All mechanical checks (`lake build --wfail`, `leanchecker --fresh`, `#print axioms`, `3× R4`, hygiene) passed, **but** independent review flagged 4 substantive Lean-vs-prose gaps + 2 minor caveats:

1. **Defect 1 (Bounded-3 Occurrence Theorem Missing in Lean):**
   - `isBoundedThreeOccurrence` (`VPVNP/Bounded3CNF.lean:194`) was defined but NEVER proved for `splitCNF Φ`!
   - **FIX IN LEAN:** Prove `splitCNF_isBoundedThreeOccurrence (Φ : CNF3) : isBoundedThreeOccurrence (splitCNF Φ)` (or prove the exact occurrence-count bound `≤ 3` for every split variable `(v, i)` in `splitCNF Φ`, matching `README.md`!).
2. **Defect 2 (Converse of `splitCNF_eval_lift` & `weightedPoly` Equality Missing in Lean):**
   - Lean only proved forward `splitCNF_eval_lift`, NOT the converse (any satisfying assignment of `splitCNF Φ` must agree along the implication cycle and therefore restricts to a satisfying assignment of `Φ`), NOR `weightedPoly (splitCNF Φ) = weightedPoly Φ` (even though `sumOver_group_collapse` was proved at `:480`!).
   - **FIX IN LEAN:** Prove the cycle-consistency / converse theorem (`splitCNF_sat_iff` or `splitCNF_eval_converse`: `cnfEval b (splitCNF Φ) = true → ∃ a, b = liftAssign a ∧ cnfEval a Φ = true` on active split variables) AND connect it to `weightedPoly` (using `sumOver_group_collapse` to prove exact weighted sum / model-count preservation!).
3. **Defect 3 (Char-2 vs Odd-Char Separation & Permanent/Determinant Missing in Lean):**
   - `Char2Preservation.lean` currently lacks any permanent/determinant definition or odd-characteristic separation (`perm = det` in char 2 vs `perm ≠ det` in `ℤ` / odd char).
   - **FIX IN LEAN:** Define exact `perm2`, `det2` (and `perm3`, `det3`) over any `CommRing` / `Int` / `F2` in `Char2Preservation.lean`, and PROVE in Lean:
     - `perm2_eq_det2_F2` and `perm3_eq_det3_F2` (for ALL `2×2` and `3×3` matrices over `F2`, `perm = det`!),
     - `exists_perm2_ne_det2_Int` (explicit `2×2` witness `[[1, 1], [1, 1]]` over `Int` with `perm2 = 2 ≠ 0 = det2`, and similarly `perm3 ≠ det3` over `Int` / odd prime `ZMod p` for odd `p` or `Int`!).
4. **Defect 4 (Honest Framing of `HamiltonianProjection.lean` & `BSSTransferWall.lean` + Caveats):**
   - Either prove a genuine symbolic clause/variable gadget correspondence in `HamiltonianProjection.lean`, OR make `README.md`'s title, intro, and Scope Table 100% strictly faithful to what Lean actually proves (do NOT claim a full general 3-CNF → HC `p`-projection is proved in Lean if only `K3`/`K4` symbolic cycle polynomials + functoriality are proved in Lean — state clearly what IS proved in Lean vs what is verified on concrete instances in Python!).
   - Fix `scripts/verify_vpvnp_bss.py:366-368` to remove the 3 vacuous `if idx == 0 else True` checks so every counted check in `TOTAL_CHECKS` is genuinely nontrivial!
   - Rename heading `"Law-4 scope table"` in `README.md:36` to `"Scope table"`.

## Verification & Commit Requirements
1. Update the Lean files in `repo/results/vpvnp-3cnf-hc-projection-bss-wall/VPVNP/`, `scripts/verify_vpvnp_bss.py`, and `README.md`.
2. Run inside `repo/results/vpvnp-3cnf-hc-projection-bss-wall`:
   - `lake build --wfail` (RC=0, 0 warnings),
   - `lake env "$HOME/.local/bin/leanchecker" --fresh` on ALL 6 modules (RC=0),
   - `#print axioms` on ALL new + existing exported theorems (zero `sorryAx`, zero custom axioms),
   - `3× R4` on `scripts/verify_vpvnp_bss.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, identical stdout SHA-256, 0 bare `assert`s).
3. Verify hygiene (`RG_EXIT=1`, `git diff --check`, `.lake/` and `__pycache__/` untracked), commit cleanly on `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (amend or add a clean second commit).
4. Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP_R2.md` detailing every newly proved Lean theorem, exact axiom lists, `3× R4` SHA-256, and honest scope reconciliation.
