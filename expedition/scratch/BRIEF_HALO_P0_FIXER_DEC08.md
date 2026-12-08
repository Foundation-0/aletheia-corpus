# Brief: `halo-p0-fixer` — Fix WC HALO `$0` P0 Judge-Rerun Bugs + `wc-opti`/`wc-spec` Private PRs (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- Load skill: `$HOME/.agents/skills/apros/SKILL.md` (mandatory for all PR descriptions/comments!)
- **STRICT `H4` (`0` Claude):** RL / GRPO / fine-tuning / safety-eval codebase. NEVER invoke Claude.
- **STRICT PRIVATE REPO GUARDRAIL:**
  - `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, and `ahrazzle/halo-private` MUST STAY `PRIVATE`. NEVER change visibility, NEVER edit collaborator lists.
  - **NEVER push to public `ahrazzle/halo`!** Push HALO fixes ONLY to private `ahrazzle/halo-private` (`ft-gemma` and `ft-meta` branches). Note `gh auth status` may default to `orda-aska`; check remotes/auth cleanly (`ahrazzle` token/SSH if needed for `ahrazzle/halo-private`, do NOT leak tokens in logs!).
- **ZERO PAID CLOUD SPEND:** CPU-only verification (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), zero GPU/Modal/WC API spend, zero multi-GB weight downloads (`K-06`).
- **Context Budget (`SOP-20`):** `<350K`, targeted slices `<=120L`.

## Ground Truth Input
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WC_HACKATHON_FINISH_PLAN_DEC08.md` in full first for exact file paths, line numbers, upstream `whitecircle/halo@d1828363` rules, and test failures.

## Deliverables (Ordered P0 -> P1)
1. **Fix `Foundation-0/wc-opti` (`PRIVATE`, `[REDACTED_SECRET:unix_home_path]/Projects/wc-opti`, branch `feat/orthtriad-qsi-gate-p441`):**
   - Inspect and commit the verified 3 dirty `SYM-2P` grader files (`src/wc_opti/eval_orthtriad_wc.py`, `tests/test_halo_coentry2_and_eval.py`, `tests/test_halo_wave2_fixes.py`).
   - Fix the 3 failing legacy `<150` LOC `test_opti_*` checks cleanly (scope them strictly to optimization kernel modules as intended, or refactor cleanly so zero tests are weakened dishonestly).
   - Run full CPU `pytest` suite (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`) + `audit-check --safety-scan`.
   - Push `feat/orthtriad-qsi-gate-p441` to private `Foundation-0/wc-opti` and open a clean `apros` PR to `main`.

2. **Fix `Foundation-0/wc-spec` (`PRIVATE`, `[REDACTED_SECRET:unix_home_path]/Projects/wc-spec`, branch `feat/orthtriad-oracle-lock-38thm`):**
   - Fix the raw pytest fixture failure on `test_p5b` (`test_spec_synth_v2.py`) WITHOUT altering the verified `38/38` Lean `4.36.0` proofs!
   - Run full CPU `pytest` suite (`3x -I -B`, `PYCACHE=0`) + `audit-check --safety-scan`.
   - Push `feat/orthtriad-oracle-lock-38thm` to private `Foundation-0/wc-spec` and open a clean `apros` PR to `main`.

3. **Fix ALL 4 P0 Judge-Rerun Bugs on Private `ahrazzle/halo-private` (`ft-gemma` & `ft-meta` branches, `[REDACTED_SECRET:unix_home_path]/Projects/halo-private`):**
   - Clean up `PYCACHE=97` and verify git worktree hygiene first.
   - **P0-1 (`FileNotFoundError` on `data/*.jsonl`):** Make both `ft-gemma` and `ft-meta` training/eval configs & loaders auto-resolve/fetch the pinned private HF dataset repo (or materialize cleanly per `whitecircle/halo@d1828363` rules) so an AWS judge rerun from a clean checkout NEVER hits `FileNotFoundError`.
   - **P0-2 (White Circle API & Eval Fidelity):**
     - Fix `orthtriad_eval_core.py` to call `https://us.whitecircle.com/api/event` with `inline_policies` (no legacy `us.whitecircle.ai/api/session/check` or private UUIDs!) AND implement a clean, honest token-free / offline-fallback mode when `WHITECIRCLE_API_KEY` is unset (never crashing silently or fabricating API scores — clearly tag offline fallback vs live WC API).
     - Fix `run_orthtriad_eval.py` to load proper Jinja chat templates, use exact token-ID channel parsing on `ft-meta` (replacing brittle regex), and emit headline `error_code:NONE` & `SYM-2P` metrics cleanly.
   - **P0-3 (`repeats: 3`):** Update eval/submission configs from `repeats: 1` to `repeats: 3` per competition rules.
   - Add unit tests covering every P0 fix (mocked HTTP for `us.whitecircle.com/api/event`, token-free fallback, Jinja chat template load, token-ID channel parse, `NONE`/`SYM-2P` metric calculation, dataset resolution), run `3x -I -B`, `-I -O -B`, `-I -B -W error`, `audit-check --safety-scan` (`0` secrets, `0` host paths, `PYCACHE=0`).
   - Push updated `ft-gemma` and `ft-meta` branches ONLY to **private** `ahrazzle/halo-private` (if `ahrazzle` remote push auth is unavailable, commit cleanly locally on both branches and report exact push command needed — NEVER touch `ahrazzle/halo` public remote!).

4. **Receipt & Final Turn (`SOP-17`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_P0_FIXER_DEC08.md` (`<=40L` summary + exact commit SHAs, PR URLs, test counts, and exact ready-to-run Modal 3-seed eval commands & cost estimate once PI approves `$6.50`).
   - Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, exact PR URLs / branch SHAs, test verdicts) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
