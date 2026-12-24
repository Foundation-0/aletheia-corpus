# BRIEF: `EXP-UPSTREAM-CONTRIB-WAVE-1` — Verified Upstream Author-Repo PRs & Issues (`SOP-23` + `SOP-24` `apros`)

- **Authority:** PI explicitly directed on `2026-12-14`: *"lets make sure to keep contributing back to all these repos of the authors whose work we are using!"* (condensed to **1 surgical PR per permissive repo**, **zero spam**, **100% locally verified & blinded-audited**).
- **Hard Guards:**
  - Strictly **`H4` (`0` Claude)**. Use blinded European `vibe` (`mistral-large-4-0`) RO audit on an `a-w` snapshot BEFORE creating ANY PR or issue.
  - **MANDATORY `apros` (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` & `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST. Draft every PR title, PR body, commit message, and issue body in Raz's genuine concise technical voice: humble, direct, reproducible, ZERO AI/LLM/model/vendor/CLI/swarm mentions, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `P6xx`, `CONV-*`, `KG-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO hype.
  - Use `/var/tmp/exp_upstream_wave1/` (NEVER `/tmp`), `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if PyTorch/numpy needed.
  - Check `gh auth status` (`@ahrazzle`), live `isPrivate == false`, exact SPDX `license`, `CONTRIBUTING.md`, AND live open PRs/issues (`gh pr list`, `gh issue list`) on EVERY repo RIGHT BEFORE writing. Drop any item that is already fixed upstream or duplicated by an existing open PR/issue!

## Target Set A — Permissive Repos (`MIT` / `Apache-2.0` -> `1` Condensed Surgical PR Each)
Read the full target files on fresh upstream `main` FIRST, reproduce each defect locally, verify upstream tests pass with your minimal patch, and open **1 condensed surgical PR per repo** (fork under `@ahrazzle` via `gh repo fork --clone=false` if needed, push clean feature branch, open PR):
1. **`Sphere-AI-Lab/pion`** (`MIT`, NeurIPS 2026): Inspect `verl/verl/custom_optimizer/muon.py:13-27` (unguarded `bfloat16()` 5-step Newton–Schulz instability on small/ill-conditioned blocks) and `megatron-lm/.../pion.py:51-62` (`left_mult`/`right_mult` guard). Reproduce locally in CPU PyTorch (`CUDA_VISIBLE_DEVICES=""`), apply the cleanest minimal fix + focused unit test (only touch lines that are genuinely buggy after reading the full file!).
2. **`Knihalani/nanodisco`** (`MIT`): Inspect `envgroups.py:93,98,103` (hardcoded `24`), `README.md:167` (stale args), `git ls-files '*.pyc'` (tracked bytecode), and `rule_episodic.py:245-283` (`KEY_EMA` un-stamped centering; verify `rule_episodic.py:479` Hole-5 is already fixed and DO NOT touch it). Reproduce locally, fix cleanly with unit tests in 1 PR.
3. **`Mira-Cult/math`** (dual `MIT`/`CC-BY-4.0`/`Apache-2.0`): Inspect open PR `#62` (`gh pr diff 62 --repo Mira-Cult/math`) to guarantee **0 file/line overlap**. Verify `proof.md:51` missing orbit `92` against their own verification script AND verify `replay/check_stabs.py:25,43` bare `assert`s bypassed under `python3 -O`. Fix minimally in 1 PR with exact replay verification.
4. **`energy-based-model/ems`** (`Apache-2.0`): Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ems_optin_hmc_patch/` (`433bc206fe3b`), apply cleanly to fresh upstream `main` (`0` fuzz), re-run upstream tests + added unit tests locally, verify clean diff.
5. **`goombalab/ark`** (`MIT`): Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ark_kbias_patch/` (`bbfac909bc09`), apply cleanly to fresh upstream `main` (`0` fuzz), re-run upstream tests + added unit tests locally, verify clean diff.

## Target Set B — Quarantined (`license: null`) / Paper Errata -> Respectful `ISSUE_ONLY` (`0` Copied Code!)
Confirm live `license == null` and zero duplicate open issues/PRs first; post concise, constructive, self-contained technical issues (NEVER open bare "add a license" issues without real technical value!):
1. **`rishabbala/Steering-Vector-Transfer`**: Exact $\lambda=0$ `pinv` numerical cliff at `base_class.py:392` (include short self-contained synthetic numerical repro + Tikhonov/Woodbury damping suggestion) + polite question on whether they plan to add a `LICENSE` file.
2. **`MasterZhou1/Reasoning-Flow`**: Exact `fp32` Heron catastrophic cancellation at `utils_stat.py:249-264` (with minimal repro + Kahan sorted-sides cure), Proposition D.8 sign typo in the paper, and polite `LICENSE` file question (constructive, appreciative tone).
3. **`sangyun884/llm-sleep`**: Exact discrepancy between Algorithm 1 zero-initialization and `rule110/models.py:312-315` + polite `LICENSE` file question.
4. **`VictorTaelin/polyregular-lean`**: Check open PR `#3` & open issues first (zero duplication!); report unused `View.prev` (only if still present and not covered) + polite `LICENSE` file question.
5. **`jlee5814/fused-attention`**: Check open issues/PRs first; post a brief appreciative technical note on `k8v4-decode` (4-bit key softmax-routing sensitivity vs linear value compression) + polite `LICENSE` file question (skip `jeremylu916/OSD` unless a concrete technical finding warrants an issue).

## Mandatory Pre-Submit Gate (FAIL-CLOSED!)
1. Stage ALL final git diffs, test logs, PR bodies, and issue drafts into `$HOME/.cache/aletheia-snaps/upstream_wave1_audit/` (`chmod -R a-w`).
2. Run `aletheia audit-check --safety-scan --include-host-hygiene` on the staged packet -> MUST `PASS` with `0` findings (`0` secrets, `0` `[REDACTED_SECRET:unix_home_path]`, `0` internal IDs, `0` AI/vendor/CLI strings).
3. Run ONE blinded European `vibe` (`mistral-large-4-0`) RO audit reviewing every diff, test repro, license check, and `apros` PR/issue body -> MUST return `PASS` / `PASS_WITH_MINORS` (`0` blockers). Fix any minor or drop any target that doesn't pass cleanly BEFORE running `gh pr create` or `gh issue create`!
4. Also fix the `1` pre-existing `unix_home_path` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md:5453` (`Portal 628`) flagged earlier, and verify `aletheia audit-check` passes on it.

## Ship, Clean Up & Record
1. Open the verified PRs and issues cleanly under `@ahrazzle` (standalone `gh` / `git push` commands).
2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`SUBMITTED` + live URLs/SHAs) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
3. Purge `$HOME/.cache/aletheia-snaps/upstream_wave1_audit/` (after `chmod -R u+w`) + `/var/tmp/exp_upstream_wave1/`.
4. Write compact `<= 30L` digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_UPSTREAM_CONTRIB_WAVE_1_DEC14.md` and return a `<= 12L` `[done]` summary listing every submitted PR & issue URL and any cleanly skipped targets.
