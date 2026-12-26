# Task: Verify, Package & Ship Completed `SpinorWY` (`PCS-WY / Hopf / LLG`) Lean 4 Study to `Foundation-0/math0` PR (Solo Lean #2)

## Context
The Lean 4 study at `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_pcs_wy_hopf_llg_lean/` already contains all 7 Lean 4 modules (`SpinorWY/CompactWY.lean`, `SpinorWY/Factor.lean`, `SpinorWY/Flow.lean`, `SpinorWY/GeneralField.lean`, `SpinorWY/Hopf.lean`, `SpinorWY/PolarMap.lean`, `SpinorWY/Rotation.lean`, `SpinorWY/Schemes.lean`), umbrella `SpinorWY.lean`, `VerifyAxioms.lean`, `oracle.py` (32 KiB), `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`. The previous run was halted by host OOMD before final build/replay/packaging/PR shipping.

## Protocol (STRICTLY CPU-only `CUDA_VISIBLE_DEVICES=""`, ZERO GPU)
1. **Verify Existing Study First (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_pcs_wy_hopf_llg_lean/`):**
   - Run `lake build` (verify `rc=0`, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom `axiom`). If any minor Lean error/warning remains, fix it cleanly WITHOUT weakening any theorem statement or adding axioms.
   - Run `leanchecker` ONE module per process on EVERY compiled study module (`SpinorWY.CompactWY`, `SpinorWY.Factor`, `SpinorWY.Flow`, `SpinorWY.GeneralField`, `SpinorWY.Hopf`, `SpinorWY.PolarMap`, `SpinorWY.Rotation`, `SpinorWY.Schemes`, umbrella `SpinorWY`, `VerifyAxioms`) + a false-theorem negative control (rejected by kernel & `leanchecker`, removed immediately after check).
   - Run `VerifyAxioms.lean` (warnings treated as errors) and save clean `axiom_audit.log` (confirm ONLY `propext`, `Classical.choice`, `Quot.sound`; count exact declarations and named theorems).
   - Verify `oracle.py` in ALL THREE isolated Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): confirm ZERO bare `assert`s, ZERO floats where exact rational/integer checks are expected, ZERO `__pycache__`, byte-identical JSON certificate output, and run a brief mutation-kill check (removing temp script afterward).
2. **Write Clean `README.md`, `PROOFS.md`, `SHA256SUMS` & Ship to `Foundation-0/math0` PR (`main` base):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/source-examples.md`.
   - Create a fresh isolated clone of `Foundation-0/math0` inside your CWD (`origin/main` base; NEVER edit existing clones under `$HOME/Projects/`).
   - Check `gh pr list --repo Foundation-0/math0 --state all --head feat/study-spinor-wy-hopf-llg` for duplicates before pushing.
   - Place the study at `studies/spinor-wy-hopf-llg/` on branch `feat/study-spinor-wy-hopf-llg` (ZERO `.lake/`, ZERO `__pycache__/`, `WEIGHTS=0`).
   - Ensure `README.md`, `PROOFS.md`, commit message, PR title, and PR body pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --check-code <file>` with **exit 0, 0 errors, 0 warnings**, ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`/`EXP-*`/`SOP-*`/`LPI-*`), ZERO model/vendor/CLI names, ZERO em dashes, British spelling, and closing footnote `> Automated posting by agentic team with human oversight.`.
   - Generate and verify `sha256sum -c --strict SHA256SUMS` inside the committed study tree (and copy `README.md`, `PROOFS.md`, `SHA256SUMS`, `axiom_audit.log` back to `opus56_pcs_wy_hopf_llg_lean/`).
   - Re-verify `lake build` (reusing `.lake` cache cleanly without committing `.lake/`), per-module `leanchecker` replay, and 3-mode `oracle.py` parity inside the committed tree.
   - Commit, push, open PR on `Foundation-0/math0` targeting `main`, verify live PR readback passes `verify_apros_gate.py --dupes` (`exit 0`) and remote head SHA matches local commit SHA.

## Deliverable
Write concise receipt (`<=38L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_SPINOR_WY_HOPF_LLG_RECEIPT.md` with:
- Live PR URL, branch, base/head SHA, `SHA256SUMS` SHA & file count
- Exact per-module declaration & theorem counts, per-module `leanchecker` replay results, axiom set, negative-control result
- 3-mode `oracle.py` check counts & certificate SHA-256, `verify_apros_gate.py` pre & post readback results.
