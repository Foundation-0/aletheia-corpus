# Ship `feat/grok-4.7-backend` PR to `ahrazzle/vibe-swarm` & Update Tracking Issue #2

Follow `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/SHIPPING_AND_OPS_CHECKLIST.md` strictly!
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST (mandatory on ALL external writing!).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_hybrid_runtime` (branch `feat/grok-4.7-backend`, commit `79abd612ddc107cc20fc7d48307c0393535889ab`).
   - Verify `git status` is clean, zero host paths `[REDACTED_SECRET:unix_home_path]`, zero internal IDs (`LPI-*`, `SOP-*`, `EXP-Q*`), and re-run `python3 -I -B tests/run_r4.py` confirming PASS.
   - Push `feat/grok-4.7-backend` to `origin` (`git push -u origin feat/grok-4.7-backend`).
   - Open a PR against `ahrazzle/vibe-swarm` (`gh pr create`) describing the new `--backend grok` (`grok-4.7`) worker/ping-ponger integration, `20/20` unit checks, `88/88` mutation kills, and 3-mode R4 parity.
   - Run `verify_apros_gate.py --dupes --strict` on the PR body BEFORE posting AND via live read-back (`gh pr view <num> --repo ahrazzle/vibe-swarm --json body -q .body`) confirming `0F/0W`!
3. Also post a concise Round-7 tracking update comment on `ahrazzle/vibe-swarm#2` noting the new `--backend grok` (`grok-4.7`) cross-family frontier backend and the live `grok47-pisot-witt-fmm` cross-family swarm launch (draft + pass `verify_apros_gate.py --dupes --strict 0/0` BEFORE posting AND on live read-back of the posted comment!).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/VIBE_SWARM_GROK_PR_RECEIPT.md` with exact PR URL, issue comment URL, commit SHA, and live `apros 0/0` verdicts.
