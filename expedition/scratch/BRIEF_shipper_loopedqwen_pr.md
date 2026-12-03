# Worker Brief: `shipper-loopedqwen-pr` — Fork & Open Audited (`0H/0M PASS`) Form-A PR on `jasontitus/loopedqwen`

## Mission & Strict Etiquette / Hygiene Rules (`Law 4`, `SOP-14`)
- **CPU-ONLY EXTERNAL GITHUB PR SUBMISSION.** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), NEVER invoke Claude, NEVER modify `track-s199-loopedqwen-symbiosis/` verified audit artifacts!
- **ZERO INTERNAL IDs (`0` LEAKS!):** Double-check EVERY committed file, commit message, branch name, AND PR title/body to confirm **ZERO** internal expedition/swarm IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`/`#49xx`, `unix_home_path`, `aletheia`, `Moissanite` internal track names)!
- **HONEST `Law 4` SCOPE STATEMENT IN PR BODY:** Explicitly and humbly state in the PR description that all 6 bugfixes, opt-in `loop_guards.py`, standalone `form_a_u1_quant.py`, `torch.compile(fullgraph=True)` checks, and upstream `test_vllm_flash_plugin.py` were verified on CPU/mock tensors (`3x -I` + `pytest`), and live 27B multi-GPU validation on real weights has not yet been run on our 8 GiB laptop — inviting maintainer feedback!

## Execution Procedure
1. Verify `gh repo view jasontitus/loopedqwen --json isPrivate,defaultBranchRef 2>/dev/null` (`isPrivate == false`). Check upstream `main` HEAD SHA vs our local branch base (`e48b14fc6b1c3cde655e3220d226a5ef9baf93b8`). If upstream advanced, check if `fix/checkpoint-compat-and-loop-guards` (`876382b81a7a60d4eff5259882cf884f89472911` in `$HOME/.cache/p241-loopedqwen-pr/`) applies cleanly without conflict (and re-run tests if rebased!).
2. Inspect `$HOME/.cache/p241-loopedqwen-pr/` git log & diff (`git status`, `git diff origin/main..HEAD --stat`) and `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/PR_DRAFT_LOOPEDQWEN.md` (`1baeb956...`):
   - Confirm ALL commits are cleanly signed off (`git commit -s`), clean author/committer hygiene, `PYCACHE=0`, `WEIGHTS=0`, `0` internal IDs (`grep -iE "track[-_ ]s[0-9]|exp-q[0-9]|kg-[a-z]|sop-[0-9]|cs-[0-9]|audit-s[0-9]|[REDACTED_SECRET:unix_home_path]"` == 0 matches!).
   - Run quick final sanity check in `$HOME/.cache/p241-loopedqwen-pr/`: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -m pytest -q tests/test_vllm_flash_plugin.py tests/test_loop_guards_and_compat.py` -> `PASS`.
3. Create/verify our public fork of `jasontitus/loopedqwen` (`gh repo fork jasontitus/loopedqwen --clone=false --remote=false 2>/dev/null || true`), add fork remote, push branch `fix/checkpoint-compat-and-loop-guards` cleanly (NEVER `--force`), and open ONE clean normal PR on `jasontitus/loopedqwen` (`gh pr create -R jasontitus/loopedqwen --head <OUR_USER>:fix/checkpoint-compat-and-loop-guards --base main --title "..." --body-file ...`, NEVER `--draft`/`--admin`).
4. Verify live `gh pr view <PR_NUM> -R jasontitus/loopedqwen --json url,state,headRefOid,mergeable 2>/dev/null` and append concise PR URL receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (with `audit-check` clean on tail).

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (live PR URL, head SHA, mergeable status, `0` internal IDs/leaks verified, pytest PASS) AND call `swarm_wait` in the **same final turn**!
