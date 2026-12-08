# Brief: `halo-modal-3seed-eval` — Submission Repo Activity Heartbeat + Greenlit Modal 3-Seed Evals (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- Load skill: `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`)
- **PI EXPLICITLY GREENLIT (`2026-12-08T13:18-06:00`):**
  1. Modal `~$6.50` 3-seed eval (`ft-gemma` + `ft-meta`) + AWS-like smoke test (hard budget cap `<= $12.00` Modal; NEVER exceed without stopping!).
  2. Ensuring clear visible activity on submission repos so mods do NOT rotate us out for inactivity!
- **STRICT `H4` (`0` Claude):** RL / fine-tuning / safety eval track. NEVER invoke Claude.
- **STRICT PRIVACY GUARDRAILS:**
  - `ahrazzle/halo-private`, `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase` MUST STAY **`PRIVATE`**.
  - **NEVER push private submission branches (`ft-gemma`, `ft-meta`) or private code/weights/results to PUBLIC `ahrazzle/halo`!**
  - **ZERO live credentials/API keys printed in logs, commits, or reports!**
- **GIT ISOLATION:** Work ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/halo-private` on branches `ft-gemma` and `ft-meta` (a sibling worker `halo-track3-opt-builder` uses a separate git worktree for `opt-*` branches).
- **K-06 HOST SAFETY:** All GPU model inference runs remotely on **Modal** — NEVER load 30B/31B weights locally!

## Mission
### Part 1 — URGENT: Submission Repo Activity Verification & Safe Heartbeat (Prevent Mod Inactivity Rotation!)
1. Inspect `whitecircle/halo@d1828363` (`README.md`, `AGENTS.md`, `competition/` docs, recent commits/PRs) to check what exact repos/branches/signals mods inspect when rotating out inactive participants.
2. Check live `pushed_at` and latest commit timestamps via `gh` / `git ls-remote` on:
   - `ahrazzle/halo-private` (PRIVATE — verify `ft-gemma@3d61258c` & `ft-meta@3f2267d2` are pushed live today `2026-12-08`, and check `main` / `competition` timestamps!)
   - `ahrazzle/halo` (PUBLIC fork — check `pushed_at`! If mods inspect the public fork `ahrazzle/halo` for activity, check whether fast-forwarding ONLY the public upstream `competition` branch on `ahrazzle/halo` to `whitecircle/halo@d1828363` is 100% safe and compatible with our `2e91de0e` base commit on `ft-gemma`/`ft-meta` — per `AGENTS.md`, verify FIRST! If safe, sync upstream `competition` cleanly with ZERO private code so `ahrazzle/halo` ALSO shows fresh `2026-12-08` `pushed_at` activity! Also check if `ahrazzle/halo-private` `competition` branch should fast-forward to `d1828363` without touching `ft-gemma`/`ft-meta`.)
   - `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase` (confirm today's fresh PRs `#5`, `#5`, `#4` updated their `pushed_at` timestamps!).

### Part 2 — Execute Greenlit Modal 3-Seed Evals (`repeats=3`) + AWS-Like Smoke Test (`~$6.50`, Cap `<=$12`)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_P0_FIXER_DEC08.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WC_HACKATHON_FINISH_PLAN_DEC08.md` for exact eval commands, Modal runners, and pinned HF checkpoints (`ft-gemma` Cand B `ckpt-256` & `ft-meta` DAPO-500).
2. Verify Modal auth + live White Circle API key (`us.whitecircle.com/api/event` — check `$HOME/Projects/expedition/chabi/` or env securely; NEVER print/commit keys!). Note: if White Circle API key works live, run live WC API scoring; check remaining WC credit usage too.
3. Run the **AWS-like clean-checkout smoke test** (verify HF dataset auto-fetch + `run_train_ft_*.sh` config/data preflight succeeds with zero `FileNotFoundError`) AND the **full 3-seed (`repeats=3`) Modal evaluation** for BOTH:
   - **`ft-gemma`** (`Gemma-4-31B` Cand B `dr_grpo ckpt-256`, target `~$2.60`)
   - **`ft-meta`** (`Muse-Glimmer-30B` DAPO-500 + `SYM-2P`, target `~$3.30`)
4. Record exact per-seed AND mean ± std metrics (`utility`, `false_refusals`, `wc_flags`, `error_code:NONE`, `SYM-2P`, latency/cost/NVML power if captured) — 100% honest `Law 3/4` reporting!
5. Commit the verified 3-seed result receipts & updated `submission.yaml` metric fields cleanly on `ft-gemma` and `ft-meta`, run `validate_submission_yaml` + `audit-check --safety-scan` (`0` secrets/paths, `PYCACHE=0`), and push ONLY to **PRIVATE** `ahrazzle/halo-private`!
6. Update the `[PENDING_3SEED_RERUN]` slots inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_hf_space_stage/{README.md,index.html}` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_X_POSTS_DRAFT.md` with the exact real 3-seed measurements (keep HF Space staged locally — do NOT publish public Space yet until final check).

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_3SEED_EVAL_DEC08.md` (`<=35L` summary with repo activity receipt, exact Modal spend, exact 3-seed metric tables for `ft-gemma` & `ft-meta`, pushed commit SHAs on private `ahrazzle/halo-private`, and updated Space/X SHA-256s).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, repo activity verdict, 3-seed metrics, Modal spend, SHAs) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
