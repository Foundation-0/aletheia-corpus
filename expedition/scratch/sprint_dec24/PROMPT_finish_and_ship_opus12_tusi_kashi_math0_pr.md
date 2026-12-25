# Task: Verify, Package & Ship Completed `TusiKashiSchurStiefel` Lean 4 Study to `Foundation-0/math0` PR (Off-Gemini Mechanical Shipper)

## Context
The Lean 4 study at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_tusi_kashi_schur_stiefel_lean/` already has all 6 modules (`Tusi.lean`, `Kashi.lean`, `Schur.lean`, `Loewner.lean`, `Gain.lean`, `Stiefel.lean`, `TusiKashiSchurStiefel.lean`, `VerifyAxioms.lean`), `axiom_audit.log`, `oracle.py`, and `certificate.json` written — the previous run only timed out during final oracle refinement/packaging before writing `README.md`, `PROOFS.md`, `SHA256SUMS`, and the receipt.

## Protocol (Zero GPU)
1. **Verify Existing Study First (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_tusi_kashi_schur_stiefel_lean/`):**
   - Run `lake build` (verify rc 0, 0 warnings, 0 `sorry`/`admit`/`native_decide`/custom `axiom`).
   - Run `leanchecker` one module per process on EVERY compiled study module + a negative control (deliberately false theorem rejected, removed after check).
   - Verify `VerifyAxioms.lean` / `axiom_audit.log` (only `propext`, `Classical.choice`, `Quot.sound`; count total declarations and named theorems).
   - Check `oracle.py` in all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`): confirm 0 floats, 0 bare `assert`s, 0 `__pycache__`, byte-identical `certificate.json`, and fix any small incomplete tail in `oracle.py` if needed (do NOT weaken any check!). Run a quick mutation-kill check (remove temp script after).
2. **Write Clean `README.md`, `PROOFS.md`, `SHA256SUMS` & Ship to `Foundation-0/math0` PR (`main` base):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Create a fresh isolated clone/worktree of `Foundation-0/math0` inside your CWD (`origin/main` base; NEVER edit existing clones under `$HOME/Projects/`).
   - Place the study at `studies/tusi-kashi-schur-stiefel-geometry/` on branch `feat/study-tusi-kashi-schur-stiefel-geometry` (ZERO `.lake/`, ZERO `__pycache__/`, `WEIGHTS=0`).
   - Polish `README.md`, `PROOFS.md`, commit message, PR title, and PR body to pass `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes --check-code <file>` (check exact path of `verify_apros_gate.py` via `apros/SKILL.md`) with **exit 0, 0 errors, 0 warnings**, ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/vendor/CLI names, ZERO em dashes (`—`), British spelling, and closing footnote `> Automated posting by agentic team with human oversight.`.
   - Generate and verify `sha256sum -c --strict SHA256SUMS` inside the committed study tree (and copy `README.md`, `PROOFS.md`, `SHA256SUMS` back to `opus56_tusi_kashi_schur_stiefel_lean/` as well).
   - Re-verify `lake build` (using external `.lake` cache cleanly without committing `.lake/`), `leanchecker` per module, and 3-mode `oracle.py` parity inside the committed tree.
   - Commit, push, open PR on `Foundation-0/math0` against `main`, confirm remote head SHA matches local commit SHA and live PR title/body match the checked files.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md` (complete technical receipt: exact decl/theorem counts, `leanchecker` module replay, 3-mode oracle check count, qualifications, and live PR URL + commit SHA + `SHA256SUMS` manifest SHA).
