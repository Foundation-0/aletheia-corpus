# Package & Open PR3 on `Foundation-0/math0`: 100% Unconditional DAZE Conserved-Current Confinement & Schur-Inlet Obstruction

## Mandatory First Step (SOP-24 `apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` if present) BEFORE writing `README.md` or the PR body. All public prose must follow `apros`: Raz's concise, grounded research voice, British spelling where natural, zero hype or stock AI intros, honest scope and attribution.

## Inputs (Already Compiled & Verified!)
- Lean 4.36.0 standalone module (ZERO `abc-lean` imports — 100% UNCONDITIONAL!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean`
- Exact standalone Python verifier (3× R4 PASS, zero bare `assert`s):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/verify_daze_local_confinement.py`
- Summary & technical peel (read for exact theorem signatures & Henriksson–Selberg litmus formulation — DO NOT leak internal IDs or private paths!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SUMMARY_DAZE_PEEL_LEAN.md`
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SOP27_WHY_PEEL_LPI163_DAZE.md`

## Privacy & Attribution Check
- Credit V. Arvidsson's DAZE framework cleanly and respectfully (from the peer-shared `DAZE_Parallel_Contact_AR_20261125.pdf` / `daze-core-2026-12-19` manuscript).
- Do NOT include ANY raw verbatim copy of the peer's unpublished tarball or PDF — ship ONLY our own independent Lean 4 formalization (`DazeConservedCurrent.lean`), our own independent exact Python oracle (`verify_daze_local_confinement.py`), and our own analytical `README.md` extending our prior `Foundation-0/math0` PR #180 prime-mirror Cayley scattering study!
- Check if `DazeConservedCurrent.lean` or `verify_daze_local_confinement.py` contains ANY `[REDACTED_SECRET:unix_home_path]` path or internal code (`LPI-`, `SOP-`, `CS-`, model/CLI name) — strip/clean comments only if any internal ID appears (and if touched, verify syntax/3× R4 cleanly; otherwise copy verbatim).

## Execution Steps
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, run `git fetch origin main` and create a clean temporary worktree:
   `git worktree add -B feat/daze-conserved-current-obstruction /tmp/wt_math0_daze_confinement origin/main`
2. Inside `/tmp/wt_math0_daze_confinement/studies/daze-conserved-current/`:
   - Place `DazeConservedCurrent.lean` under `lean/DazeConservedCurrent.lean`.
   - Place `verify_daze_local_confinement.py` under `scripts/verify_daze_local_confinement.py`. Run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) in the worktree and confirm all exit `0` with zero bare `assert`s.
   - Write a crisp, respectful, mathematically rigorous `README.md` following `apros`:
     - Emphasise up front: **100% unconditional** Lean 4.36.0 formalization (standard Mathlib only, zero `abc` or external conjecture dependency).
     - Present both sides of the audit cleanly:
       1. **Verified Local-to-Global Confinement:** Exact per-prime Möbius/Julia defect identity and conserved-current confinement (`0 = ∑_p (1 - p^(1-2σ)) |η_p|^2` with a nonzero component forces `σ = 1/2`), confirming that the local scattering algebra and Archimedean completion are mathematically clean.
       2. **Exact Schur-Inlet Non-Triviality Wall:** In the fixed-inlet linear system `(B - Q) x = E_0 b^* e_0`, whenever `B - Q` is injective and `b^* = 0`, the unique solution is `x = 0`, pinpointing why closing the program at a hypothetical off-line zero requires producing a genuine non-vanishing state / singularity cancellation rather than algebraic rearrangement.
       3. **The Henriksson–Selberg Adversarial Litmus Test:** Any purely Selberg-class construction of the global unitary coupling (`U_DAZE` + characteristic–kernel theorem) must fail on Henriksson's Lean-verified off-line zero (`hexagonmath.org/2612.03876v1`, `Re ρ ≈ 9/16`) unless discrete arithmetic rigidity (e.g. Euler-factor integrality over `ℤ[X]`, unramified twist families as in Li & Zhang `arXiv:2612.25674v1`, or isometric prime-power digit filtrations) enters the proof.
     - State verification receipts honestly: Lean `4.36.0` elaboration exit `0`, module `leanchecker -v DazeConservedCurrent` exit `0`, `#print axioms` confined to standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`/custom `axiom`/`native_decide`, plus exact Python `3× R4` PASS.
3. **Mandatory Leak Scan (Zero Tolerance):**
   Run `rg -n -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|aletheia-research)' /tmp/wt_math0_daze_confinement/studies/daze-conserved-current/` and ensure `0` matches! Ensure NO `.olean`, `.lake/`, or `__pycache__` files are staged (`git status`).
4. Commit cleanly, push `feat/daze-conserved-current-obstruction` to `origin`, and open a PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 ...`) with an `apros`-compliant body.
5. Remove the worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0 worktree remove --force /tmp/wt_math0_daze_confinement`).
6. Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/PR_RECEIPT_DAZE.md` with PR URL, branch, commit SHA, staged files + SHA-256s, 3× R4 result, and leak-scan `0` hits.
