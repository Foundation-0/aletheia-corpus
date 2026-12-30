# Surgical Closer Brief: Finish Lean Build, Fix -W error Stderr & Open Verified PRs for OPUS-08 (`Foundation-0/quotient-lp-bounds` & `Foundation-0/math0`)

## Context & Current State (95% Complete!)
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188`

The previous worker ALREADY completed:
- `audit/r4_run{1,2,3}.json`: ALL 3 modes `RC=0`, byte-identical SHA-256 `7d175820d5dd7a61824e8b3ae7d83b2e7dbfa95ea2b9dcd1598a575965b55c78`, `floats_used: false`, `ALL CHECKS PASSED`. (Check why `audit/r4_run3.err` is non-empty (`33639 B`) — if `opus08_verify.py` emits `ResourceWarning` on unclosed `open(...)` under `-W error` or subprocess warnings, fix `with open(...)` cleanly in the staged verifier so all 3 R4 modes have `0 B` stderr and byte-identical stdout!)
- `lean/`: `LibPart.olean`, `LPPart.olean`, `TrackAData.olean` already compiled; `TrackA.lean`, `CertData.lean`, `Main.lean`, `lakefile.toml`, `lean-toolchain` already written!
- `audit/prA/` and `audit/prB/` already drafted (`README.md`, PR bodies, etc.) — inspect what's in `audit/prA/` and `audit/prB/` before staging!

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 hangs forever and leaks 10–16 GiB RAM on `--help`/`--version`. Always run `timeout 300 $HOME/.local/bin/leanchecker --fresh <Module>` directly!
2. **NO GPU + Lean overlap & Host Guard (`K-06`):** Before running `lake build` or `leanchecker --fresh`, verify `MemAvailable >= 12 GiB` and GPU memory `< 200 MiB`, and serialize Lean checks with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
3. **Staging hygiene:** Stage clones strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete ALL staging directories after pushing and fresh-clone verifying!

## Exact Steps (Finish Cleanly Within 20 Minutes)
1. **Finish Pure-`Init` Lean 4.37.1 Build & `leanchecker --fresh`:**
   - Check `lean/{LibPart,LPPart,TrackAData,TrackA,CertData,Main}.lean` have ONLY `import Init`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`.
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, run `lake build` (`RC=0`), verify `#print axioms` on main theorems (standard `[propext, Quot.sound, Classical.choice]` only), and run `timeout 300 $HOME/.local/bin/leanchecker --fresh <MainModule>` (`RC=0`).
   - If `CertData.lean` (`154 KB`) is too large for a single `leanchecker --fresh` within 240s, check why and split/keep the exact unconditional strict-win certificates crisp so `lake build` AND `leanchecker --fresh` BOTH exit `RC=0` cleanly!
2. **Inspect `audit/prA/`, `audit/prB/`, and `audit/r4_run3.err`:**
   - Fix any unclosed-file warning in the staged exact verifier so `-I -B`, `-I -O -B`, and `-I -B -W error` ALL exit `RC=0` with **0 B stderr** and byte-identical stdout SHA-256!
   - Confirm honest Law-4 novelty tags:
     - **Track B (`Foundation-0/quotient-lp-bounds`, distinct folder/branch from PR #50):** Report the exact count & list of unconditional `N1` strict wins over live `codetables.de` from the 3,490-cell sweep (explicitly noting `[116,7]_4 d=83` is `N0` already known by Sambale, and highlighting all cells upgraded from PR #50's extension-licensed status to UNCONDITIONAL, e.g. `[143,13]_4: 97->96`, `[197,7]_4: 144->143`, `[98,16]_4: 61->60`, `[191,10]_4: 136->135`, `[195,10]_4: 139->138`, plus any others verified in `r4_run1.json`!).
     - **Track A (`Foundation-0/math0`, distinct folder/branch from PR #494):** Honest `N0` parameter-point disclosure for `[[192,12,14]]` (already on `unitaryfoundation/qldpc-challenge` board), highlighting the explicit non-Abelian `SmallGroup(96,17)` 2BGA realization, exact independent cluster-DFS distance proof, pure-`Init` Lean certification, and completed census findings.
3. **Mandatory `apros` Gate, Fresh-Clone Verify & Open PR(s):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` first.
   - Check `gh pr list` on `Foundation-0/quotient-lp-bounds` and `Foundation-0/math0` to confirm zero branch/path collisions.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0/0`) on each `README.md`, staged PR body, and re-fetched live PR body. Confirm zero em dashes, zero `@`-mentions, zero `/home/` paths, zero internal IDs (`OPUS-*`, `READY-*`, `Track *`, `LPI-*`, `SOP-*`, `CS-*`, `Door *`), zero model/vendor/CLI names. End every PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - For each pushed PR, clone pushed commit fresh into `$HOME/.cache/pr_stage/<slug>_verify/`, confirm `sha256sum -c SHA256SUMS` OK, 3× R4 exact verifier `RC=0` (0 B stderr, byte-identical SHA-256), and `lake build` + `timeout 300 $HOME/.local/bin/leanchecker --fresh` `RC=0` under `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
   - Delete ALL `$HOME/.cache/pr_stage/<slug>*` staging dirs after verification.
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188/OPUS08_FINISH_SHIP_RECEIPT.md` (`<= 80 lines`) with both live PR URLs, commit SHAs, exact Track B unconditional `N1` table vs live `codetables.de`, Track A `[[192,12,14]]` + census summary, Lean theorem counts + `#print axioms` + `leanchecker --fresh` fresh-clone RC=0, 3× R4 SHA-256 (0 B stderr), `apros 0/0` confirmation, and cleanup confirmation.
