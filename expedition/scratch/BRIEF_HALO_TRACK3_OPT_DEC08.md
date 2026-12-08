# Brief: `halo-track3-opt-builder` — Build & Verify Track #3 Optimization Entry (`opt-gemma` / `opt-inkling`) on Private `halo-private` (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- Load skill: `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`)
- **PI EXPLICITLY GREENLIT (`2026-12-08T13:18-06:00`):** Build & run Track #3 optimization submission on Modal within `~$2–$5` budget (hard cap `<= $8.00` Modal; NEVER exceed without stopping!).
- **STRICT `H4` (`0` Claude):** Inference/kernel optimization track. NEVER invoke Claude.
- **STRICT PRIVACY & ISOLATION GUARDRAILS:**
  - **GIT WORKTREE ISOLATION (MANDATORY):** Do NOT checkout branches inside `[REDACTED_SECRET:unix_home_path]/Projects/halo-private` (`halo-modal-3seed-eval` owns that worktree for `ft-gemma`/`ft-meta`!). Create a separate worktree under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/halo-track3-opt` from `[REDACTED_SECRET:unix_home_path]/Projects/halo-private` (and remove the temp worktree when done after pushing!).
  - Push ONLY the new optimization branch(es) (e.g., `opt-gemma` or official track name verified from `whitecircle/halo@d1828363`) to **PRIVATE** `ahrazzle/halo-private`! **NEVER push to public `ahrazzle/halo`!**
  - Keep `Foundation-0/wc-opti` and `ahrazzle/halo-private` **`PRIVATE`**.
  - **K-06 HOST SAFETY:** Do NOT load multi-GB weights on local host! Run official target benchmarks (`compare.py --repeats 3`) on Modal matching the competition hardware spec (e.g., 16-vCPU `*-cpu16` or official GPU spec).

## Mission
Dec-3 field intel noted *"post-training crowded, Gemma optimization nearly empty"* and the deadline extended to **Dec 13 23:59 PT**! Also pushing a fresh verified optimization branch to `ahrazzle/halo-private` adds strong active competition footprint.

1. **Verify Official Optimization Track Rules (`whitecircle/halo@d1828363`):**
   - Inspect `whitecircle/halo@d1828363` (`competition/` templates, `AGENTS.md`, `compare.py`, official track names, allowed optimizations, hardware targets, `repeats >= 3`, tolerance/exactness requirements, `submission.yaml` schema).
   - Inspect our existing verified bit-exact `5.66x` optimization work in `[REDACTED_SECRET:unix_home_path]/Projects/wc-opti` (`simulated_submission/`, PR `#5`, `feat/orthtriad-qsi-gate-p441`) and pick the highest-EV track where our exact/verified kernel engineering yields a real, clean, reproducible speedup (`opt-gemma` and/or `opt-inkling` `*-cpu16` or GPU — verify exact target track name & hardware spec in `whitecircle/halo@d1828363`!).
2. **Implement Clean, Competition-Compliant Optimization Branch in Isolated Worktree:**
   - Branch off `2e91de0e` (or `d1828363` if optimization track requires latest `competition` base — verify `AGENTS.md` FIRST!) inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/halo-track3-opt`.
   - Implement clean, zero-hack, exact-verified optimization code + `submission.yaml` + reproducible setup/run scripts + unit tests (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).
3. **Run Official `compare.py --repeats 3` Benchmark on Modal (`<=$8` cap):**
   - Verify exact numerical parity / bit-exactness (or strict within-spec tolerance) across all `3` repeats AND record honest baseline vs optimized wall time, throughput, speedup ratio, hardware spec, and exact Modal cost.
   - If a candidate kernel fails exactness or fails to beat baseline cleanly on real target hardware (`Law 3/4`), diagnose & steelman (`Law 2`) — NEVER fabricate or weaken correctness gates!
4. **Audit, Push to PRIVATE `ahrazzle/halo-private`, & Clean Up Worktree:**
   - Run `validate_submission_yaml` + `audit-check --safety-scan` (`0` secrets, `0` host paths, `PYCACHE=0`, `WEIGHTS=0`).
   - Push the new optimization branch ONLY to **PRIVATE** `ahrazzle/halo-private`.
   - Remove the temp worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/halo-track3-opt` cleanly (`git worktree remove`).

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_TRACK3_OPT_DEC08.md` (`<=35L` summary with exact track name, branch SHA on private `ahrazzle/halo-private`, exact 3-repeat `compare.py` baseline vs optimized numbers, parity verdict, Modal cost, and `validate_submission_yaml`/`audit-check` verdicts).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, track/branch SHA, 3-repeat speedup + parity, Modal cost) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
