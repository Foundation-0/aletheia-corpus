# Continuation: Finish Round-2 Repair for `vpvnp-3cnf-hc-projection-bss-wall`

**STRICT SCOPE:** Stay strictly inside `$PWD` (`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection`). Do NOT push, do NOT run `gh`, and do NOT read files outside `$PWD`.

You already updated `repo/results/vpvnp-3cnf-hc-projection-bss-wall/VPVNP/Char2Preservation.lean` (+53 lines). Check what's in `Char2Preservation.lean` (keep/complete the `perm2`/`det2`/`perm3`/`det3` char-2 vs `Int` separation theorems!), and finish the remaining 3 targeted fixes cleanly and quickly:

1. **`VPVNP/Bounded3CNF.lean`:**
   - Prove `splitCNF_isBoundedThreeOccurrence` (`isBoundedThreeOccurrence (splitCNF Φ)` — every split variable `(v, i)` occurs at most 3 times in `splitCNF Φ`).
   - Prove the converse / equisatisfiability of `splitCNF` (`cnfEval b (splitCNF Φ) = true → ∃ a, ... ∧ cnfEval a Φ = true`, AND connect via `sumOver_group_collapse` to exact weighted-sum / `weightedPoly` equality!).
2. **`README.md` & `scripts/verify_vpvnp_bss.py`:**
   - Ensure `README.md` title, intro, and `Scope table` (rename `"Law-4 scope table"` → `"Scope table"`) match 1-to-1 ONLY what is actually proved in Lean (be completely honest about `HamiltonianProjection.lean` proving `K3`/`K4` symbolic cycle polynomials + functoriality rather than a full general 3-CNF → HC `p`-projection, and about `BSSTransferWall`/`BSSExponentWall` formalizing exact rational cost/exponent walls).
   - Remove the 3 vacuous `if idx == 0 else True` checks at `scripts/verify_vpvnp_bss.py:366-368` so every check counted in `TOTAL_CHECKS` is genuinely nontrivial.
3. **Verify & Commit:**
   - Inside `repo/results/vpvnp-3cnf-hc-projection-bss-wall`:
     - `lake build --wfail` (RC=0, 0 warnings),
     - `lake env "$HOME/.local/bin/leanchecker" --fresh` on all 6 modules (RC=0),
     - `#print axioms` on all newly added + key exported theorems (0 `sorryAx`, 0 custom axioms),
     - `3× R4` on `scripts/verify_vpvnp_bss.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, identical stdout SHA-256, 0 bare `assert`s).
   - Hygiene scan (`RG_EXIT=1`, `git diff --check`, `.lake/` and `__pycache__/` untracked), commit cleanly on `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
4. **Write Receipt (`<=25` lines)** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP_R2.md`.
