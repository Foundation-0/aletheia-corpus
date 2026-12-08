# Worker Brief: `u1-sgq4-v2c-prep` — `U-1` (`EXP-SGQ4-V2C` Build + Prereg) & Open PR/Meta-Tail Readiness Audit

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **STRICT `H4` (`0` Claude):** This includes RLVR / `Dr.GRPO` / `MOPD` — ZERO Claude CLIs or models!
- **STRICT `$0` SPEND GATE:** Do NOT launch paid Modal GPUs, paid Brev GPUs, or paid Meta API requests! Build, dry-run verify, unit-test, and preregister everything cleanly so PI can greenlight execution with 1 word.
- **HOST RAM GUARD (`MemAvailable ~3.9 GiB`):** Pure lightweight CPU Python/git/gh operations only (`<1 GiB` RAM, zero local multi-GB model loads).
- **PRIVATE WC GUARD:** Do NOT touch, modify, merge, or publicize `ahrazzle/halo-private`, `Foundation-0/wc-*`, or `wc-showcase#1` (`qualia-extract`). Do NOT open 3rd-party PRs (`SOP-23`).

## Mission
### Part A — `U-1` (`EXP-SGQ4-V2C-ASYM-DRGRPO-CASCADE`, `#1` Queue Item, `EV/cost = 152/3`)
1. Inspect existing `EXP-SGQ4-V2B-1`/`V2B-2` runner scripts, checkpoints/configs, and `Foundation-0/math0#82` `AdvantageSignPreservation.lean` (`254/256` naive inversions vs `0/6,561` with $A_{\mathrm{safe}} = \min(0, r - \bar{r})$ for $r \le 0$).
2. Implement the complete, standalone, clean-room `EXP-SGQ4-V2C` training/eval module + Modal H200 launcher script under `$HOME/Projects/expedition/scratch/sgq4_v2c/` (or its existing project repo if there is a clean branch-protected home — check where `V2B-1`/`V2B-2` live!):
   - **Asymmetric-Clip `Dr.GRPO` advantage estimator:** Enforce $A_{\mathrm{safe}} = \min(0, r - \bar{r})$ for all $r \le 0$ (`0/6,561` zero-pass inversions verified by an independent exact-$\mathbb{Q}$ `fractions.Fraction` oracle).
   - **`10%/5%` epoch anchor difficulty filter** (`P548` `2512.13607` §4.6.2) with deterministic seed handling and edge-case guards (empty strata, tie-breaking, zero-variance batches).
   - **Dense same-SFT specialist Cascade-2 MOPD bridge:** Token-level advantage $a_t = \log \pi^{\mathrm{dom}}(y_t|x, y_{<t}) - \log \pi^{\mathrm{train}}(y_t|x, y_{<t})$ with optional `DetReduce-TSD` deterministic sum hook and KL/norm bounds.
   - **Preregistered Kill Gates & `--dry-run` Verified Launcher:** Hard-code preregistered kill gates (`Pass@8 >= 63.0%` beating `B4 61.0%`, `8/8 >= 48/200`, `tampered <= 15`, `leanchecker --fresh RC=0`), explicit `--max-budget-usd` hard cap, NVML telemetry, and `--dry-run` config/CLI validation (`$0` spent).
3. Run `3x` Python test matrix (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) + exact-$\mathbb{Q}$ oracle verifying `0/6,561` vs `254/256` inversions, filter invariants, and MOPD advantage math; compute SHA-256 preregistration digest of the frozen spec+code.

### Part B — Row 5 Open PR Readiness Sweep + Row 10 `SOP-23` Batch + Expiring Meta `$3.103313` Proposal
1. Query read-only `gh pr view` / `gh pr checks` across our open non-WC org PRs (`Foundation-0/math0#82`, `Moissanite-Labs/siliquant#145/#144/#143`, `Foundation-0/gravity#32`, `Foundation-0/0ld-ways#3`, `Foundation-0/aletheia#96`, `Moissanite-Labs/pc-wsc#5`, `aska-physical/optifab#30`, `Foundation-0/ground0#17/#25`, `Foundation-0/continuum#42/#43`, `Foundation-0/point-charges#26`, `Foundation-0/aletheia-corpus#5`) and record exact CI/mergeable/review/conflict status in `$HOME/Projects/expedition/scratch/PR_READINESS_DEC08.md` (DO NOT force-merge or push unless a trivial CI fix is needed on a non-WC org PR; just audit cleanly!).
2. Summarize the `SOP-23` Lane-2 3rd-party PR queue (`ems`, `ark`, `prh-debates`, any others in `cartography/UPSTREAM_PR_QUEUE.md`) in a crisp 1-click PI sign-off table in that same report.
3. Check `cartography/COMPUTE_CREDITS.md` and prior Meta Phase-1/2/2b runs to stage a crisp 1-click **`$3.10` Meta API Final Sweep** preregistration (`expiring 2026-12-09 15:00 PST`, `0600` private storage per `HOLD_PRIVATE_TOS`, `$0` spent now!) so PI can greenlight it immediately before expiry tomorrow.

### Delivery
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U1_AND_PR_DRAIN_DEC08.md` (`<=30L`: exact `U-1` SHA-256 prereg, oracle counts, cost estimate, open PR readiness tally, 1-click Meta `$3.10` & `SOP-23` summary, `sha256`).
- Post `[done]` on the swarm board (`<=8L`, `<=1,500 B`) + `swarm_wait` in the same final turn.
