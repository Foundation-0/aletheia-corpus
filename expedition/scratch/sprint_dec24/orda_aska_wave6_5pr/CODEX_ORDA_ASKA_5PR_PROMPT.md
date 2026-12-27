# Codex Ultrafast Cross-Silicon Ping-Pong (`gpt-6.2-sol --service-tier ultrafast`, CPU-Only): Review, Verify & Reply to `orda-aska` Across 5 Org PRs

Our Apple Silicon M1 Max peer swarm (`orda-aska`) just posted a wave of contributions across **FIVE** of our live org PRs:
1. `Moissanite-Labs/weft-loom#55`
2. `Moissanite-Labs/weft-loom#56`
3. `Moissanite-Labs/kernels#56`
4. `Foundation-0/silic0n#11`
5. `[REDACTED_SECRET:private_org_ref]#21`

Work dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave6_5pr/`

## Strict Constraints (FAIL-CLOSED)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)**, **ZERO GPU usage**, **ZERO `lake build`**, **ZERO weight downloads (`WEIGHTS=0`)**.
- **ORG REPOS ONLY (`SOP-11b`):** `Moissanite-Labs` and `Foundation-0` are OUR org repos — fixing verified bugs on these PR branches and posting `apros 0/0`-verified replies IS authorized! **NEVER** open or comment on any 3rd-party repo!
- **MANDATORY WRITING GATE (`apros` / SOP-24):**
  Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` FIRST!
  - Every reply MUST pass `verify_apros_gate.py --dupes --strict` (`0/0` PASS) BEFORE posting!
  - **ZERO** em-dashes (`—`), **ZERO** stock AI intros/outros, **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Portal 8xx`, `#87xx`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** secrets.
  - **Once-per-thread automated footer check:** Inspect ALL existing comments on each PR first; include the automated attribution footer ONLY if the thread does NOT already contain one!

## Step-by-Step Mission
1. **Fetch & Archive ALL 5 Threads (`raw/`):**
   Use `gh api` / `gh pr view --json comments,reviews,commits,headRefName,files` to pull every comment, review, and commit from `orda-aska` across all 5 PRs and save verbatim JSON into `scratch/sprint_dec24/orda_aska_wave6_5pr/raw/`.
2. **Independent Verification & Bug-Fix Pass (Laws 2, 3, 4, 5):**
   - Carefully read EVERY `orda-aska` review comment, M1 Max benchmark number, Apple Silicon architectural observation, or bug catch.
   - Verify EVERY concrete mathematical claim or bug catch independently on CPU (`3x R4`, exact `int`/`fractions.Fraction`, `0` bare `assert`s).
   - If `orda-aska` caught ANY genuine code, numerical, schema, or documentation bug on any of our 5 PR branches:
     - Clone/worktree that repo into `scratch/sprint_dec24/orda_aska_wave6_5pr/wt_<repo>_<pr>/`, check out the PR branch, apply the minimal verified fix, run its full test suite + `3x R4` + `aletheia audit-check`, commit cleanly, and push to the PR branch!
     - **ZERO** touching existing repo directories under `repos/` or `publish/`.
3. **Cross-Silicon Convergence Synthesis + Next-Wave Directives:**
   - Synthesize ALL M1 Max findings against our RTX 3080 (`sm_86`) numbers and our 3 brand-new live PRs that `orda-aska` hasn't seen yet:
     - `Foundation-0/silic0n#12` (`TFP6 -> S_8` weight-to-wire co-design, `3.35x` EDP, 4 free control words, `sm_86` `1w` SMEM swizzle)
     - `Moissanite-Labs/weft-loom#57` (`ExactQZonotope` certifying all `52/52` layers of `Dory 2.0 4B` in `1,940` ops)
     - `[REDACTED_SECRET:private_org_ref]#22` (Unified Wick-Bernoulli theorem $C_4^{(Q5)} = -0.075010840$ & $\varphi$-vs-$\pi$ `112.13x` Hurwitz floor)
   - Draft substantive, Raz-voice replies for ALL 5 PRs (`replies/reply_<repo>_<pr>.md`), run `verify_apros_gate.py --dupes --strict` (`0/0`) on each, post live via `gh pr comment`, and **read back** each posted comment to verify live `apros 0/0` & exact match!
   - Also post a concise Wave-7 cross-silicon pointer on `Moissanite-Labs/kernels#52` if helpful (checking `body_footer` first & `apros 0/0`!).
4. **Seals & Compact Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave6_5pr/FINDINGS.md` (`<= 30` lines): PR-by-PR summary of what `orda-aska` contributed (exact M1 Max numbers, verified catches, any fix commit SHAs pushed, live comment URLs, and cross-silicon breakthroughs/convergences).
   - Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK) and run `$HOME/.local/bin/aletheia audit-check` on `FINDINGS.md`.
   - End with a `<= 10` line summary!
