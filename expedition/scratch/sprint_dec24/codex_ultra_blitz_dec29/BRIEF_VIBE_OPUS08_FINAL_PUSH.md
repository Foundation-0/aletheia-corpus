# Brief: Final-Mile Verification & PR Push for `OPUS-8` (PRs #112 & #113)

## Context — Almost Everything Is Already Done!
In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188/`:
- 3x R4 parity ALREADY passed with 0-byte stderr (`audit/r4_sha.txt`: `7d175820d5dd7a61824e8b3ae7d83b2e7dbfa95ea2b9dcd1598a575965b55c78`, RC1=RC2=RC3=0).
- `lean/.lake/build/lib/lean/` ALREADY has compiled `.olean`s for `LibPart`, `LPPart`, `TrackAData`, and `CertData` (7.4 MB!). Do NOT clean or rebuild `CertData.olean` from scratch unless it fails!
- Packaged directories ALREADY exist at `audit/prB/pkg/` (Track B for `Foundation-0/quotient-lp-bounds`) and `audit/prA/pkg/` (Track A for `Foundation-0/math0`).

Your job is strictly the final mile: finish compiling/checking `TrackA` + `Main`, run `leanchecker --fresh`, verify `apros 0/0`, and open both PRs!

## Critical Guardrails
- **NEVER run `leanchecker --help` or `leanchecker --version`!** (RAM-leak bug in Lean 4.37.1!) Always run `timeout 300 $HOME/.local/bin/leanchecker --fresh <Module>`.
- **ALWAYS wrap `lake build` and `leanchecker --fresh` in `flock "$HOME/.cache/aletheia-pools/lean.lock"`** after checking `MemAvailable >= 12 GiB` and GPU idle (`< 200 MiB`).
- **Stage ALL PR clones strictly in `$HOME/.cache/pr_stage/<slug>/`** (NEVER `/tmp`), and delete all staging/verify dirs after push!
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before touching any README or PR body.
- Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` (`0` failures, `0` warnings) on:
  - Both READMEs (`audit/prB/pkg/README.md`, `audit/prA/pkg/README.md`),
  - Both staged PR body files,
  - Both live re-fetched PR bodies (`gh pr view <num> -R <repo> --json body --jq .body`).
- ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track A`, `Track B`, `EXP-Q*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!
- End BOTH PR bodies with exact line: `Posted via an automated research workflow on behalf of ahrazzle.`

## Exact Step-by-Step Plan
1. **Finish Lean Build & Kernel Verification (under `flock "$HOME/.cache/aletheia-pools/lean.lock"`):**
   - In `lean/`, run `lake build` (should only need `TrackA.lean` + `Main.lean` since `LibPart`, `LPPart`, `TrackAData`, `CertData` `.olean`s are already built!).
   - Verify ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial` in code across all `.lean` files.
   - Run `#print axioms` on key theorems in `CertData` and `TrackA` (confirm standard axioms only: `propext`, `Classical.choice`, `Quot.sound` or empty).
   - Run `timeout 300 $HOME/.local/bin/leanchecker --fresh CertData` and `timeout 300 $HOME/.local/bin/leanchecker --fresh TrackA` and `timeout 300 $HOME/.local/bin/leanchecker --fresh Main` (all RC=0).
   - Check that `audit/prB/pkg/lean/` and `audit/prA/pkg/lean/` match the verified Lean sources and have valid `lakefile.lean` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) + `lake-manifest.json` (no `.lake/` build dirs committed!).
2. **Ship PR B -> `Foundation-0/quotient-lp-bounds` (`studies/f4-hermitian-rank-split-sweep/`):**
   - Check `audit/prB/pkg/README.md` for honest Law-4 scope (3,490/3,490 F_4 cells swept against pinned live `codetables.de` HTML SHA-256s; exact unconditional exclusions like `[143,13]_4 d=97`, `[197,7]_4 d=144`, `[98,16]_4 d=61`, `[191,10]_4 d=136`, `[195,10]_4 d=139`; clearly separate Lean kernel-proved certificates from Python exact-rational sweep; remove any internal labels like `Track B` or `OPUS-8`).
   - Run 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_f4_hsplit_sweep.py` inside `audit/prB/pkg/` (all RC=0, 0-byte stderr, byte-identical SHA-256).
   - Generate `SHA256SUMS` inside `audit/prB/pkg/` and confirm `sha256sum -c SHA256SUMS` all OK.
   - Stage in `$HOME/.cache/pr_stage/qlp_f4_hsplit/` on branch `feat/f4-hermitian-rank-split-sweep` -> `main`, push, open PR (`gh pr create`), re-fetch live PR body & pass `verify_apros_gate.py --dupes --strict` (`0/0`).
   - Fresh-clone verify pushed commit (`sha256sum -c SHA256SUMS` + 3x R4 parity), then `rm -rf "$HOME/.cache/pr_stage/qlp_f4_hsplit"*`.
3. **Ship PR A -> `Foundation-0/math0` (`studies/nonabelian-2bga-w6-css-192-12-14/`):**
   - Check `audit/prA/pkg/README.md` for honest Law-4 scope (non-Abelian `SmallGroup(96,17)` weight-6 `[[192,12,14]]` 2BGA CSS code; explicitly and honestly note `N0` parameter point vs existing qldpc-challenge leaderboard, while certifying the non-Abelian group construction + exact CSS orthogonality/rank/weight-6 + distance verification; remove any internal labels like `Track A` or `OPUS-8`).
   - Run 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_2bga_css_codes.py` inside `audit/prA/pkg/` (all RC=0, 0-byte stderr, byte-identical SHA-256).
   - Generate `SHA256SUMS` inside `audit/prA/pkg/` and confirm `sha256sum -c SHA256SUMS` all OK.
   - Stage in `$HOME/.cache/pr_stage/math0_2bga_192/` on branch `feat/nonabelian-2bga-w6-css-192-12-14` -> `main`, push, open PR (`gh pr create`), re-fetch live PR body & pass `verify_apros_gate.py --dupes --strict` (`0/0`).
   - Fresh-clone verify pushed commit (`sha256sum -c SHA256SUMS` + 3x R4 parity + `flock lean.lock` `lake build` + `leanchecker --fresh` on Track A lean package), then `rm -rf "$HOME/.cache/pr_stage/math0_2bga_192"*`.
4. **Write Receipt (`<= 45` lines):**
   Save `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188/OPUS08_FINISH_SHIP_RECEIPT.md` with BOTH PR URLs, commit SHAs, theorem counts, `leanchecker --fresh` RC=0 timings, 3x R4 SHA-256s, `SHA256SUMS` counts, `apros 0/0` confirmation, and staging cleanup confirmation.
