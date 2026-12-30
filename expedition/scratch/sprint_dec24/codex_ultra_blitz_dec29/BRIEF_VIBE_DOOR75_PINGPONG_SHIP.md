# Vibe Flash Ping-Pong Critic + PR Shipper: Door 75 Weighing Matrices & Kharaghani Correction -> `Foundation-0/math0`

You are a `vibe mistral-5-0-flash` adversarial verifier, ping-pong critic, and PR shipper.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door75_weighing_butson_legendre_wave2/`

## Part 1 — Ping-Pong Value Amplification Memo (Quick & Surgical!)
Read `DOOR75_WEIGHING_BUTSON_LEGENDRE_WAVE2_REPORT.md` thoroughly. Before shipping, write a concise, high-signal ping-pong critique file `PINGPONG_CRITIQUE_DOOR75.md` inside the source directory (do NOT commit this critique file into the PR!) answering:
1. Exact verification of the `SS-2024-0379` Kharaghani array correction (is every premise airtight? Should we also log a polite upstream note/erratum candidate?).
2. Which specific remaining open orders in Perreault's Table 3 (`n <= 256` or `260..300`, e.g., `188, 196, 200, 204, 208, 212, 220, 224, 228, 236, 240, 244` or Butson/Legendre gaps) can IMMEDIATELY fall to the exact same corrected amicable-Kharaghani + Golay/circulant mechanism in a targeted follow-up search?
3. Any subtle hygiene, Lean, or replay edge cases found and resolved.

## Part 2 — Verified PR Ship to `Foundation-0/math0`
- Repo: `Foundation-0/math0`
- Branch: `feat/weighing-matrices-kharaghani-wave2` (off fresh `origin/main`)
- Study path: `studies/weighing-matrices-kharaghani-wave2/`
- Stage clone ONLY inside `$HOME/.cache/pr_stage/math0-door75/` (NEVER `/tmp`!). Delete completely after verifying live PR!

### Strict Mandatory Verification Steps
1. Shallow-clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0-door75/` and copy ONLY clean reproducible source, witnesses, verifiers, Lean files, and docs into `studies/weighing-matrices-kharaghani-wave2/` (exclude `.log`, `PINGPONG_CRITIQUE_DOOR75.md`, `__pycache__`, `.pyc`, ELF binaries, `.lake`, `lake-manifest.json`, and third-party PDFs!).
2. Rename `DOOR75_WEIGHING_BUTSON_LEGENDRE_WAVE2_REPORT.md` to `REPORT.md` and write a crisp `README.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Strip ALL internal IDs (`Door *`, `Wave *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), `/home/` or `/Users/` paths, model/CLI/vendor names, `@`-mentions, and em dashes (`—`, U+2014)!
3. **Lean 4.37.1 Verification (if any `.lean` file exists):**
   - Place in `lean/` with standalone `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lakefile.toml`.
   - Compile & kernel-check under Host Resource Guard:
     `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh <ModuleName>'`
   - Verify 0 `sorry/admit/axiom/native_decide/unsafe`, single `import Init`. Delete `.lake/` and `lake-manifest.json` before committing!
4. **3x R4 Replay & `SHA256SUMS`:**
   - Run the study's exact verifier in all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` and confirm byte-identical stdout, 0 bare `assert`s, and 100% mutation rejection!
   - Regenerate `SHA256SUMS` over all tracked files in the study directory (excluding `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` exits `0`.
5. **`apros` Gate (`--dupes --strict` 0 failures):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, PR title & PR body file — MUST be 0 failures!
6. **Commit, Push, Open PR, Re-verify Live PR, Clean Stage:**
   - Open PR via `gh pr create --repo Foundation-0/math0 ...`, re-fetch live PR title & body via `gh pr view`, re-run `verify_apros_gate.py --dupes --strict` (`0` failures), delete `$HOME/.cache/pr_stage/math0-door75/`.
7. **Write Receipt:**
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door75_weighing_butson_legendre_wave2/MATH0_DOOR75_PR_RECEIPT.md` (include Live PR URL, Commit SHA, Lean/R4/SHA256SUMS/apros receipts, cleanup confirmation, AND a 5-line pointer to `PINGPONG_CRITIQUE_DOOR75.md`!).
