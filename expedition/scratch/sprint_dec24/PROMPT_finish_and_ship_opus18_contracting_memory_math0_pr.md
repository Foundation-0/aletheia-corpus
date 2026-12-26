# Task: Verify, Package & Ship `ContractingMemory` Lean 4 Study to `Foundation-0/math0` PR (Solo Lean #3 Finalize & Ship)

## Context
The pure-math Lean 4 study at `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_contracting_memory_lean/` already contains all 9 Lean 4 modules (`TaskQuotient.lean`, `GridMemory.lean`, `FeedbackWindow.lean`, `DelayParity.lean`, `IdleCycles.lean`, `GroupCodes.lean`, `RoundingFloor.lean`, `PairHorizon.lean`, `OddGrid.lean`), umbrella `ContractingMemory.lean`, `VerifyAxioms.lean` (15.9 KiB), `axiom_audit.log` (25.6 KiB), `oracle.py` (25.3 KiB), `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`. The previous formalization run reached its wall-clock timeout right near final polishing/replay/receipt writing.

## Hard Constraints (Zero GPU, Pure-Math Hygiene)
- STRICTLY CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU calls.
- ZERO ML/neural/model/domain jargon anywhere in Lean code, `README.md`, `PROOFS.md`, commit message, PR title, or PR body — keep 100% pure discrete mathematics (finite automata, contracting integer workspaces, de Bruijn combinatorics, group actions, integer rounding dynamics, lattice geometry).
- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s; `#print axioms` MUST be a subset of `{propext, Classical.choice, Quot.sound}`.

## Protocol
1. **Verify Source Study (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_contracting_memory_lean/`):**
   - Run `lake build` (`rc=0`, `0` warnings; if the previous run timed out mid-edit on any lemma — e.g. `RoundingFloor.lean` — inspect carefully and finish cleanly WITHOUT weakening any theorem statement or adding axioms).
   - Run `VerifyAxioms.lean` (warnings treated as errors) and verify/refresh `axiom_audit.log` (confirm ONLY `{propext, Classical.choice, Quot.sound}`; count exact total declarations and named theorems per module).
   - Run `leanchecker` ONE module per process on EVERY compiled module (`ContractingMemory.TaskQuotient`, `GridMemory`, `FeedbackWindow`, `DelayParity`, `IdleCycles`, `GroupCodes`, `RoundingFloor`, `PairHorizon`, `OddGrid`, umbrella `ContractingMemory`, `VerifyAxioms`) + a deliberately false control theorem (rejected by both Lean kernel and `leanchecker`, removed immediately afterward).
   - Verify `oracle.py` in ALL THREE isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm ZERO bare `assert`s, ZERO floats, ZERO `__pycache__`, byte-identical `certificate.json`, and run a brief mutation-kill check (removing temp script afterward).
2. **Write `README.md`, `PROOFS.md`, `SHA256SUMS` & Ship to `Foundation-0/math0` PR (`main` base):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/source-examples.md`.
   - Create a fresh isolated clone of `Foundation-0/math0` inside your CWD (`origin/main` base; NEVER edit existing clones under `$HOME/Projects/`).
   - Check `gh pr list --repo Foundation-0/math0 --state all --head feat/study-contracting-workspace-and-protected-memory` for duplicates before pushing.
   - Place the study at `studies/contracting-workspace-and-protected-memory/` on branch `feat/study-contracting-workspace-and-protected-memory` (ZERO `.lake/`, ZERO `__pycache__/`, `WEIGHTS=0`).
   - Ensure `README.md`, `PROOFS.md`, commit message, PR title, and PR body pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --check-code <file>` (and `--dupes` on PR title/body) with **exit 0, 0 errors, 0 warnings**, ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`/`EXP-*`/`SOP-*`/`LPI-*`), ZERO model/vendor/CLI names, ZERO em dashes, British spelling where natural, and closing footnote `> Automated posting by agentic team with human oversight.`.
   - Generate and verify `sha256sum -c --strict SHA256SUMS` inside the committed study tree (and copy `README.md`, `PROOFS.md`, `SHA256SUMS`, `axiom_audit.log`, `certificate.json` back to `opus56_contracting_memory_lean/`).
   - Re-verify `lake build` (reusing `.lake` cache cleanly without committing `.lake/`), per-module `leanchecker` replay, and 3-mode `oracle.py` parity inside the committed tree.
   - Commit, push, open PR on `Foundation-0/math0` targeting `main`, verify live PR readback passes `verify_apros_gate.py --dupes` (`exit 0`), confirm remote head SHA matches local commit SHA.

## Deliverable
Write concise receipt (`<=40L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_CONTRACTING_MEMORY_LEAN_RECEIPT.md` with:
- Live PR URL, branch, base/head SHA, `SHA256SUMS` SHA & entry count
- Per-module declaration & named theorem counts across all 9+2 modules, per-module `leanchecker` replay results, axiom set, negative-control result
- 3-mode `oracle.py` check counts & `certificate.json` SHA-256, `verify_apros_gate.py` pre & post readback results.
