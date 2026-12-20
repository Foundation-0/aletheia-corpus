# Rung 1 Clean Closure — `vpvnp-3cnf-hc-projection-bss-wall` (Pure-`Init` Lean `4.36.0`)

## Target Staging Repo
- Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`
- Branch: `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` (1 commit over `origin/main` + uncommitted edit in `VPVNP/Char2Preservation.lean`)
- Package dir: `results/vpvnp-3cnf-hc-projection-bss-wall/`
- Toolchain: Pure-`Init` Lean `4.36.0` (NO Mathlib; `lake build --wfail` takes ~2 seconds!).

## Objective
Fix ALL 4 blocking defects and ALL 3 non-blocking caveats found in the Round-1 audit so that every claim in `README.md` and module docstrings matches the machine-checked Lean theorems 1-to-1 with ZERO overclaiming, ZERO vacuous checks, and ZERO warnings.

## Required Fixes (Exact Checklist)
1. **Defect 4 (`VPVNP/Char2Preservation.lean`):**
   - Inspect `git diff` first: there is already an uncommitted edit adding `perm2`/`det2`/`perm3`/`det3` char-2 vs `Int` separation.
   - Verify and complete it cleanly so `Char2Preservation.lean` formally proves (with ZERO `sorry`/`admit`/`axiom`/`native_decide`):
     - `perm2 = det2` and `perm3 = det3` in characteristic 2 (`Bool`/mod-2 or any commutative ring with `1 + 1 = 0`), AND
     - explicit `Int` separation witnesses (`perm2 ≠ det2`, `perm3 ≠ det3` on concrete integer matrices).
2. **Defects 1 & 2 (`VPVNP/Bounded3CNF.lean` + `README.md`):**
   - Inspect `VPVNP/Bounded3CNF.lean` around `isBoundedThreeOccurrence`, `splitBodyAux_bound`, `sumOver_group_collapse`, and `splitCNF_eval_lift`.
   - Timebox Lean proof attempts strictly to <=250s total:
     - **Preferred:** Prove (a) `splitCNF_isBoundedThreeOccurrence` (or the exact clean occurrence bound `≤ 3` on split copy variables) AND (b) the converse `splitCNF_eval_restrict` (every satisfying assignment of `splitCNF Φ` restricts to a satisfying assignment of `Φ`, yielding `weightedPoly (splitCNF Φ) = weightedPoly Φ` via `sumOver_group_collapse`), keeping proofs clean, modular, and warning-free.
     - **Honest Fallback (Law 4):** If either proof requires rewriting >150 lines or risks running close to timeout, prove what closes cleanly and **explicitly remove/narrow any unproved claim in `README.md` and module docstrings** so `README.md` claims ONLY theorems that actually exist in Lean (clearly marking Python-only checks as empirical checks on finite instances, NEVER "Proved in Lean").
3. **Defect 3 (`VPVNP/HamiltonianProjection.lean` + `README.md`):**
   - Retitle `README.md` and rewrite its opening summary so it NEVER claims a general 3-CNF-to-Hamiltonian-cycle projection. Accurately state that `HamiltonianProjection.lean` formalizes explicit `K_3`/`K_4` finite-graph cycle-polynomial identities alongside `Bounded3CNF.lean`, `Char2Preservation.lean`, and `BSSTransferWall.lean`.
4. **Non-Blocking Caveats:**
   - In `scripts/verify_vpvnp_bss.py` (around lines 366–368), remove the 3 vacuous `require(... if idx == 0 else True)` checks and update `TOTAL_CHECKS` cleanly (zero bare `assert`s; exact `int`/`Fraction` only).
   - In `README.md` (around line 36), rename `"Law-4 scope table"` → `"Scope table"` and ensure ZERO internal jargon/IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `Rung`, `Law-4`), ZERO `/home/` paths, ZERO model/vendor/CLI names, and ZERO `Co-Authored-By` lines.

## Mandatory Verification Before Amending Commit
Run all of these inside `results/vpvnp-3cnf-hc-projection-bss-wall/` (with `PYTHONDONTWRITEBYTECODE=1`):
1. `lake build --wfail` (RC=0, 0 warnings).
2. `$HOME/.local/bin/leanchecker --fresh <Mod>` on ALL modules in the package (RC=0 on every module).
3. Verify `#print axioms` on all headline theorems uses ONLY subsets of `{propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 custom axioms; `rg` check for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial` returns 0 hits in proof files).
4. Python R4 3-mode parity on `scripts/verify_vpvnp_bss.py`:
   - `python3 -I -B scripts/verify_vpvnp_bss.py`
   - `python3 -I -O -B scripts/verify_vpvnp_bss.py`
   - `python3 -I -B -W error scripts/verify_vpvnp_bss.py`
   Confirm RC=0 and identical stdout SHA-256 across all 3 runs, and 0 bare `assert`s.
5. Ensure `.lake/` and `__pycache__/` are untracked/clean, `git diff --check` RC=0, and amend the single commit on `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (NO `Co-Authored-By`, do NOT push!).

## Output Receipt
Write a concise `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_OPUS_CLOSE.md` with:
- Exact commit SHA, changed files, theorem count, which of Defect 1/2 were formally proved vs honestly narrowed, `lake build --wfail` + `leanchecker --fresh` status, axiom sets, 3x R4 Python SHA-256, and hygiene verdict.
