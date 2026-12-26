# Siliquant #143 / Tooling + Wishart Ridge Execution Brief (2026-12-08)

Load profile: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (STRICT `H4` PERMANENT: **0 Claude**).
Also load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before posting any GitHub review/comment (`SOP-24`).

## Context
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SILIQUANT_DEC08_AUDIT.md` (summary + relevant sections).

## Tasks
1. Check `Moissanite-Labs/siliquant#143` (`exp/gemma-27b-1e`) for any new commits since `04f6a1e85d4a` (i.e. whether `hA16BG128:b560s16` landed).
2. Post a crisp, constructive `apros`-vetted PR comment/review on `Moissanite-Labs/siliquant#143` (under `SOP-11b` Build-in-Public):
   - Confirm the verified `27B` block-rate advantage (`hZBG128` `11.81%`, `hEBG128` `12.95%` vs matched `@16` stock) and `91.8%` CPU `Q8_K` bias removal.
   - Present the `hEBG128` Coset-Zero-Absence Ghost-Noise Theorem (`floor=0.01` + $E_8$ half-integer coset -> `ffn_gate/up` `-17.51/-17.74 dB`, cured `-9.25 dB` by Wishart ridge $H_a=H+aI$), plus prediction for `hA16BG128:b560s16`.
   - List the exact 4 doc/math fixes needed before merge (`experimenter-m1` L309-310 `7.4886/3.8841`, L118 `7.2990`, SE `0.207`/`1.990`, PR body backtick slots).
3. On a fresh branch from `Moissanite-Labs/siliquant` `main` (e.g. `fix/1e-ball-invariant-wishart-ci`), implement and open a clean PR (`SOP-11b` + `apros`):
   - Add `other_tensors_that_differ` + `file_sha256` to `run.py`'s ball-arm branch (`run.py:1396-1430`).
   - Add optional `--imatrix-ridge` Wishart shrinkage ($a > 0$) to column preconditioning in `run.py` + unit test proving `-9.25 dB` (or exact improvement) on shifted Hessian vs `floor=0.01`.
   - Fix `analyze.py` (`gemma-3-27b-it-q8ref`, `hEBG128`, `hA16BG128`, `@16`, log-linear interpolation matching `PREREG-1E`).
   - Add CI workflow running `test_run.py`, `test_analyze.py`, and `checks/` (`3x -I -B`).
   - Verify all tests pass locally (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s in new library code) and `audit-check` passes before pushing & opening PR.
4. Final turn: `post_message` (`<=8L` / `<=1500 B` `[done]` with PR URL/SHA, `#143` review status, and test counts) + `swarm_wait`.
