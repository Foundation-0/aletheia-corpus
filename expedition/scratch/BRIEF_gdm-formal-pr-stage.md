# Brief: gdm-formal-pr-stage

Role: Surgical Lean `4.36.0` verifier engineer (`SOP-23` / `SOP-24`, `$0.00` spend, local staging ONLY — NEVER push or open any GitHub PR/issue on `google-deepmind/formal-papers`!).

## Context & Required Skills
- Read `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory on ALL PR/issue prose!).
- Read `$HOME/Projects/expedition/scratch/GDM_FORMAL_PAPERS_EXCAVATION.md` (`sha256:654a8ca9...`) and `$HOME/Projects/expedition/scratch/GDM_FORMAL_PAPERS_UPSTREAM_LEADS.md` (`sha256:5351f598...`).

## Tasks
1. Inspect `google-deepmind/formal-papers` verifier code & `CONTRIBUTING.md` / CLA requirements (shallow clone `--depth=1` of the main repo ONLY — do NOT clone the 42 multi-GB shards! Use `gh repo view` + `CONTRIBUTING.md` + `git status`).
2. Reproduce cleanly & verify every verifier bypass reported in `GDM_FORMAL_PAPERS_EXCAVATION.md`:
   - `#sr_verify_against` `Nat -> Prop` bypass (`rc=0` vs expected `rc=1`)
   - `#sr_check_nonvacuous` `1=2` / `MyEq` vacuity bypass (`rc=0` vs `False rc=1`)
   - `cso {}` bypass
   - Also check `BoundedExpansion.jsonl` / `toc-v021a009` / `2407.14091` 404 / `30` case collisions (document accurately as issue or separate hygiene PR).
3. Develop a **minimal, surgical, rock-solid fix patch** (`formal-papers-verifier.patch`) closing the verifier bypasses without breaking ANY of their `90/90` existing tests!
   - Add adversarial negative-control regression tests proving every bypass is rejected (`rc != 0`) while all valid specs pass (`90/90` + new tests).
   - Run `lake build -j2` / test suite cleanly (stay light on RAM!) and verify zero new warnings or `sorry`/custom axioms.
4. Draft a concise, respectful, technically bulletproof **`apros`** PR/issue package (and check whether Google CLA is required in `CONTRIBUTING.md`, noting it cleanly for PI sign-off!) in:
   `$HOME/Projects/expedition/scratch/upstream_prs_gdm/`
   - `formal-papers-verifier.patch`
   - `GDM_FORMAL_PAPERS_PR_DRAFT.md` (exact minimal reproducers, root cause, fix, test output, `0` internal IDs/host paths/secrets)
   - `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` (case collisions / `2407.14091` 404 / `BoundedExpansion.jsonl` / `leanchecker --fresh` CI suggestion)
5. Run `audit-check --safety-scan --include-host-hygiene` on all drafted files + receipt (`0` leaks/paths/internal IDs/secrets), append `google-deepmind/formal-papers` & `GAIR-NLP/daVinci-Prover` cleanly to `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`, and write receipt to:
   `$HOME/Projects/expedition/scratch/GDM_FORMAL_PR_STAGE_RECEIPT.md`.

## Constraints
- **ZERO external GitHub pushes, PRs, or issues!** Local staging + verification ONLY (blinded audit + PI sign-off required!).
- Do NOT download the 4.23 GiB shard repos; keep `MemAvailable` safe (`-j2` max).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, reproduced bypass counts, test counts, CLA note) + `swarm_wait`.
