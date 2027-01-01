# Off-Gemini Ledger, GitHub Issue & Corpus Sync (`2027-01-01`)

Execute ALL 4 mechanical sync tasks cleanly and autonomously. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting ANY GitHub comment, and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` BOTH on every staged comment file AND on the live `gh api` read-back after posting (requiring `0/0 PASS` on every single comment!).

## Strict Public Hygiene Rules (MANDATORY on ALL GitHub comments)
- British English where natural, ASCII punctuation only (no em-dashes, no smart quotes, no unicode bullets).
- ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track *`, `Phase-0`, `Pilot 0A`), ZERO model/vendor/CLI names (do NOT mention Gemini, Claude, GPT, Astra, Codex, Grok, Mistral, Vibe, Antigravity, OpenAI, Anthropic, Google, xAI — EXCEPT in `ahrazzle/vibe-swarm#2` where repo name `ahrazzle/grok-swarm` / `ahrazzle/vibe-swarm` may be linked as public GitHub repositories, still zero forbidden vendor claims; verify with `verify_apros_gate.py --dupes --strict`!).
- Include the exact automated-posting blockquote required by `apros/SKILL.md` if applicable, and verify `0/0 PASS` with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`.

## Ground-Truth Sources to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_PR_SHIPPED_RECEIPT.md` (`emad-ii/physics#4`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/MATH0_TROPHY_PR_RECEIPT.md` (`Foundation-0/math0#632`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/ISSUE1_EVAL_RECEIPT.md` (`ahrazzle/grok-swarm#1`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/fmm_witt1_record_hunt/FMM_2027_RECORD_HUNT_REPORT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/NEON_GUILLOTINE_PILOT0A.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta/KAIZEN_EPHEMERAL_REPORT_2027-01-01T062222Z.md`

## Task 1: Fix the 3 Mechanical Indexer/Sync Gaps Flagged by Kaizen Delta
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta/KAIZEN_EPHEMERAL_REPORT_2027-01-01T062222Z.md` and patch:
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`: add `PHASE0_GENESIS_LOG.md` to tracked ledgers/corpus sync if missing, and check if `REPOS` / `--no-gh` needs safe alignment (do NOT break `--no-gh` default if intentional for offline speed; only add safe tracked files/repos as noted in the report!).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/epistemic_web_indexer.py`: add `ahrazzle` to `ALLOWED_PUBLIC_ORGS` if missing, and support depth-3 `pr_*/*.lean` if safe.
- Verify both files with `python3 -I -B -m py_compile`.

## Task 2: Update Internal Ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`
Append concise, dated (`2027-01-01`) verified entries (never delete prior history!) to:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`:
  - `Foundation-0/math0#629` (PR K Witt-1) & `#630` (PR L math0#622 completion)
  - `emad-ii/physics#4` (4 Lean 4.35.0 files, `46/46` cone build `rc=0`, `AXIOM_AUDIT_RC=0`, `apros 0/0`)
  - `Foundation-0/math0#632` (Complete Multipartite Generic Global Rigidity in all dimensions $d \ge 1$, `33` pure-`Init` Lean 4.37.1 theorems, `leanchecker --fresh` PASS, `12,250+` independent C modular checks `0` failures, `N2`, `apros 0/0`)
  - `LPI-489B` FMM Witt-1 Record Hunt (`STRUCTURAL_OBSTRUCTION_RESULT_NO_NEW_RECORD` — `<3,4,5>` 4,032-state census `1,890`/`2,142`, `<4,4,5>` `R=62`, `<5,5,5>` `95->93` & `13,487` dual obstruction certificates)
  - `LPI-487` `ahrazzle/grok-swarm` + PR `#2` (`cff0ef97`) + live `maiden-2027-collab` evaluation posted on `#1`
  - `LPI-490` Phase-0 Pilot 0A (`Miracle 1`: `GENUINE_UNNAMED_DISCOVERY` `N2` promoted to Phase-1; `Miracle 2`: `PROVED_KNOWN_IN_DISGUISE` `N1`; `Miracle 3`: `KILLED_TRIVIAL` `N0/N1`) & Pilot 0B-Carbon (`ZERO_SHOT_CONFIRMED` preliminary — queued for independent Grok-4.7 guillotine).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PHASE0_GENESIS_LOG.md`: create or append Pilot 0A (`Miracle 1` survived -> Phase-1, `Miracle 2/3` closed) and Pilot 0B-Carbon (`Probed Frobenius Algebra` preliminary `ZERO_SHOT_CONFIRMED` -> cross-family guillotine), noting escalation trigger cleared (`40/40/20` -> `60/30/10`).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: update statuses on `LPI-486` (`SHIPPED: emad-ii/physics#4`), `LPI-487` (`SHIPPED: ahrazzle/grok-swarm + #2 + #1 eval`), `LPI-489A` (`SHIPPED: Foundation-0/math0#632`), `LPI-489B` (`AUDITED: structural obstruction`), `LPI-490` (`PILOT_0A_CLEARED_ESCALATE_60_30_10`).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`: log `ext_worker_run.py` (`--cli grok` `--no-subagents --output-format stream-json` fix), `grok-swarm` `--tool-turns 8` lesson, and the indexer/sync patches from Task 1.

## Task 3: Post 3 Verified GitHub Comments (`apros --dupes --strict 0/0` staged + live read-back!)
Stage each comment in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/sync_comments/` BEFORE posting, check `verify_apros_gate.py --dupes --strict`, post with `gh issue comment`, then fetch live comment body via `gh api` and run `verify_apros_gate.py --dupes --strict` again!
1. **`Foundation-0/f0#108`** (check latest comments first with `gh issue view 108 -R Foundation-0/f0 --comments | tail -n 30` so zero duplication!): concise New Year's Day 2027 update linking:
   - `Foundation-0/math0#632` (Complete multipartite generic global rigidity in all dimensions $d \ge 1$ — 33 pure-Init Lean 4.37.1 theorems, fresh kernel replay, 12,250+ independent exact modular checks, zero failures),
   - `emad-ii/physics#4` (peer contribution: signed clock horizons, mirror kernel, and eight-current formalization — 46/46 integrated Lean 4.35.0 dependency-cone modules verified),
   - `Foundation-0/math0#629` & `Foundation-0/math0#630` (Witt-1 obstruction & #622 completion),
   - `ahrazzle/grok-swarm` + `#2` + `#1` evaluation (live peer-correction collaborative research benchmark),
   - Honest note on the fast matrix multiplication record search (structural obstruction census on `<3,4,5>`, `<4,4,5>`, `<5,5,5>` — no new rank record claimed) and our new portal-free anomaly-mining discovery of the signed split-shift nonlinear flow (now under analytic proof).
2. **`Foundation-0/math0#622`**: short, polite 3–5 line notification comment linking `Foundation-0/math0#630` (check existing comments first so we don't duplicate if already posted!).
3. **`ahrazzle/vibe-swarm#2`**: short update noting the cross-swarm benchmark alongside `ahrazzle/grok-swarm` (`#1` live evaluation of collaborative peer correction on exact-rational oracles, `--tool-turns 8` sweet spot).

## Task 4: Run `kaizen_mechanical_sync.py --push` (SOP-8 Corpus Sync)
Run:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --push`
Confirm `RC=0` and capture the new `Foundation-0/aletheia-corpus` HEAD SHA.

## Deliverable
Write ONE compact receipt (<= 40 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/SYNC_2027_RECEIPT.md`
Listing: every modified script + `py_compile` status, every updated ledger, every live GitHub comment URL + staged/live `apros` pass status, and the `aletheia-corpus` pushed commit SHA.
