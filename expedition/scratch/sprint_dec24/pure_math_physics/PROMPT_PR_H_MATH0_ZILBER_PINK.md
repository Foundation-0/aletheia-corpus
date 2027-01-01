# PR H Packaging Task — `Foundation-0/math0` (Zilber-Pink Unlikely Intersections, Unbounded $\{2,3\}$-Unit $x+y=1$, Skolem $V^{\mathrm{oa}}$ & P124 Bridge — `154` Lean `4.37.1` Theorems)

## Source Artifacts (Verified `6/6 OK` via `SHA256SUMS.txt`, ALREADY `apros --dupes --strict 0F/0W`!)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_zilber_pink_opus56/`
Files to check & commit cleanly under `studies/zilber_pink_unlikely_intersections/` in a fresh clean clone of `Foundation-0/math0` (`/tmp/pr_h_math0_zilber_pink`, branch `feat/zilber-pink-unlikely-intersections` off `origin/main`):
- `ZilberPinkUnlikelyIntersectionBridge.lean` (`4,274` lines, `import Std`, `154` theorems, `0` sorry, `0` custom axioms, `0` `native_decide`)
- Both R4 Python verifiers (check exact filenames in `SHA256SUMS.txt` in the source directory!)
- `ZILBER_PINK_BRIDGE_MONOGRAPH.md`
- `README.md` (crisp study README with exact commands, theorem inventory, honest scope tags)
- `SHA256SUMS.txt` (re-sealed over the committed files in `studies/zilber_pink_unlikely_intersections/` and verified via `sha256sum -c SHA256SUMS.txt`)

## Strict Pre-Push Verification & Hygiene Rules
1. **MANDATORY `apros` Skill Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Sanitize any `[REDACTED_SECRET:unix_home_path]` host paths, internal IDs (`LPI-*`, `SOP-*`, `W3C`, `Wave 3*`, `EXP-Q*`, `Track S*`, `#8898`), or vendor/CLI names from ALL committed files (including comments in `.lean`/`.py` if any!).
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` returns **`0/0`** on `README.md`, `ZILBER_PINK_BRIDGE_MONOGRAPH.md`, and the PR title + body!
   - Include the standard automated-posting blockquote at the top of the PR body and zero duplicate URLs.
2. **MANDATORY Guarded Lean Build + `leanchecker --fresh` (NEVER run `leanchecker --help`!):**
   From `studies/zilber_pink_unlikely_intersections/` inside the clean clone:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o ZilberPinkUnlikelyIntersectionBridge.olean ZilberPinkUnlikelyIntersectionBridge.lean
   LEAN_PATH="." python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh ZilberPinkUnlikelyIntersectionBridge
   rm -f ZilberPinkUnlikelyIntersectionBridge.olean
   ```
   Require `RC=0`, `0` errors, `0` warnings!
3. **MANDATORY Dual R4 3-Mode Verifier Parity:**
   Run BOTH committed Python verifiers across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm byte-identical stdout and `RC=0`, `0` bare `assert`s, `0` float literals!
4. **Git & Live Read-Back:**
   - Check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT touch workflows).
   - Commit on `feat/zilber-pink-unlikely-intersections`, push standalone (`git push -u origin feat/zilber-pink-unlikely-intersections`), open PR via `gh pr create --repo Foundation-0/math0 ...`.
   - **LIVE READ-BACK:** Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr_h_live.md` and run `verify_apros_gate.py --dupes --strict /tmp/pr_h_live.md` -> MUST pass `0/0`!
5. **Receipt:**
   Write compact receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_H_MATH0_ZILBER_PINK_RECEIPT.md` with PR URL, commit SHA, Lean `leanchecker --fresh RC=0`, dual R4 stdout hashes, `SHA256SUMS.txt` seal, and live `apros 0/0` confirmation.
