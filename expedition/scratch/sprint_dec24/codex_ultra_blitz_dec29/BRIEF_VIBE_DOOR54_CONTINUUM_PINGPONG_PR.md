# Mission: Compile Lean Module & Ship Door 54 Continuum Clock-Wall GR Reply to Foundation-0/continuum#103

## CRITICAL K-06 PRE-FLIGHT CHECK
Before running `lake build` or `leanchecker`, verify `host_resource_guard.py --status` shows `heavy=0/1` (zero GPU jobs running!) AND execute `lake build` + `leanchecker --fresh` ONLY through `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- ...`.

## Source Payload
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door54_continuum_clock_wall_gr/`
Allowlisted 8 files:
- `DOOR54_CONTINUUM_CLOCK_WALL_REPORT.md` -> rename to `REPORT.md`
- `verify_door54_clock_wall.py` -> rename to `verify_clock_wall.py`
- `R4.txt`
- `ClockWallObstructions.lean`
- `lakefile.toml`
- `lean-toolchain`
- `STAGING.md`
- `SHA256SUMS`

## Target Repository & PR
- **Repo:** `Foundation-0/continuum`
- **Existing Draft PR:** `#103` (check exact head branch of `Foundation-0/continuum#103` via `gh pr view 103 --repo Foundation-0/continuum --json headRefName,baseRefName,title,body` first!).
- **Stage ONLY in `$HOME/.cache/pr_stage/continuum-pr103-clock-wall/`** (NEVER `/tmp`). Delete after live push & verification.
- **Destination directory inside PR #103 branch:** `studies/entropic-madelung-equilibrium/analysis/clock-wall-interiors/` (preserve all existing files in PR #103 untouched!).

## Mandatory Rules & Verification
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.** Apply `apros` strictly to `REPORT.md`, `STAGING.md`, PR comment/update text, and any `README.md`: Raz's voice, zero em dashes (`—`), zero `@`-mentions (address `orda-aska` cleanly without `@`), zero internal IDs (`Door 54`, `door54`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
2. **Consistent renames & scrub:** Rename `DOOR54_CONTINUUM_CLOCK_WALL_REPORT.md` -> `REPORT.md` and `verify_door54_clock_wall.py` -> `verify_clock_wall.py`; scrub `Door 54` / `door54` / `Door54` in `REPORT.md`, `STAGING.md`, `ClockWallObstructions.lean` (namespace if needed), and `verify_clock_wall.py`. Confirm `git grep -iE 'door.?54|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` returns ZERO matches inside the new directory!
3. **Compile & Kernel-Verify `ClockWallObstructions.lean` (`leanprover/lean4:v4.37.1`, `import Init` only):**
   - Run under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`:
     - `lake build` -> MUST exit `0` with ZERO warnings (apply minimal syntax fixes if needed for Lean `v4.37.1` and record every repair in receipt).
     - `lake env "$HOME/.local/bin/leanchecker" --fresh ClockWallObstructions` -> MUST exit `0`!
   - Confirm zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, zero custom axioms.
   - Delete `.lake/` before committing (never commit `.lake/` build artifacts!).
4. **R4 3-Mode Python Verification (`verify_clock_wall.py`):**
   - Run via `$HOME/.venvs/aletheia-gpu/bin/python3` (or local Python with `sympy` + `mpmath` — check `CUDA_VISIBLE_DEVICES=""`) in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) -> MUST exit `0` with byte-identical stdout, matching refreshed `R4.txt`!
5. **Regenerate & Verify `SHA256SUMS`:**
   - Regenerate `SHA256SUMS` over all committed files in `studies/entropic-madelung-equilibrium/analysis/clock-wall-interiors/` (excluding `.lake/` and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` exits `0` (`100% OK`).
6. **`apros` Gate (`--dupes --strict`):**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `REPORT.md`, `STAGING.md`, and the PR update comment file -> ALL MUST exit `0` with `0` failures and `0` warnings!
7. **Push & Post Concise Ping-Pong Update on `Foundation-0/continuum#103`:**
   - Commit and push cleanly onto PR `#103`'s head branch (NEVER force-push!).
   - Post a concise `apros`-verified reply comment on `Foundation-0/continuum#103` summarizing the exact findings for `orda-aska`'s `#102` and `#104` (including $\kappa_-$ undefined on the running charged clock, cubic trace obstruction to Gürses-Gürsey Kerr-Schild rotation, slow-rotation diagnostic pair $r^4 \dot{\Omega}/a - 4QB$ and $a\dot{B} + Q\Omega$, ring-free inner-extremal Kerr-Newman comparison geometry, reversible entropy identity + Fisher bound, and the `leanchecker --fresh`-verified `ClockWallObstructions.lean` module).
   - Re-fetch the live comment via `gh api` / `gh pr view 103 --comments` and confirm `verify_apros_gate.py --dupes --strict` passes `0/0`.
   - Clean up `$HOME/.cache/pr_stage/continuum-pr103-clock-wall/`.
8. **Write Receipt:**
   - Save full receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door54_continuum_clock_wall_gr/CONTINUUM_DOOR54_PR103_RECEIPT.md`.
