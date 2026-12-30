# Task: Compile Lean Certificate & Ship Door 43 Ordinary Laver Inverse Limit Study PR to `Foundation-0/math0`

You are a meticulous formal-verification and PR packaging worker. Take the completed Ordinary Laver Inverse Limit & Second-Order Arithmetic study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door43_laver_inverse_limit/` (78.5B exhaustive LD triples through $A_{12}$, exact compressed computation through $A_{32}$ with `12,756` maximal masks & $p(9)..p(32)=16$, 100% arithmetic decoding through $A_{16}$, exact quantifier-rank/variable minima, R4 `3/3 PASS`, PLUS `LaverInverseLimitCert.lean` `105 KB`), compile & formally verify `LaverInverseLimitCert.lean` with Lean `v4.37.1` + `leanchecker --fresh`, and ship the entire verified study as a clean PR to `Foundation-0/math0`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door43-laver/`** — NEVER clone or stage in `/tmp`! Clean up (`rm -rf "$HOME/.cache/pr_stage/math0-door43-laver"`) AFTER the PR is open and verified live.
2. **Guarded Lean `v4.37.1` Compilation & `leanchecker --fresh` Replay (`K-06`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door43_laver_inverse_limit/LaverInverseLimitCert.lean` first.
   - Check `Foundation-0/math0`'s exact Lean toolchain & `studies/` layout (compare against `Foundation-0/math0#458` / `studies/bilinear-rank-and-coxeter-cutoff` or `Foundation-0/math0#453`!).
   - ALWAYS wrap `lake build` and `$HOME/.local/bin/leanchecker --fresh` inside:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 12 --wait-seconds 600 --timeout-seconds 900 -- ...`
   - If `LaverInverseLimitCert.lean` has minor Lean `v4.37.1` syntax/tactic friction (like missing `ac_rfl` / `simp only` / pure-`Init` import tweaks), make minimal surgical proof repairs (NEVER introduce `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, or non-`Init` imports!) until:
     - `lake build` exits `0` with `0` warnings,
     - `$HOME/.local/bin/leanchecker --fresh` exits `0` with `0` warnings on every module,
     - Axiom audit confirms ZERO custom axioms (only standard `propext`, `Classical.choice`, `Quot.sound`), and record exact theorem count & any proof repairs in the receipt!
   - If for any reason a section of `LaverInverseLimitCert.lean` cannot be repaired cleanly within time budget, keep the verified compiled core modules 100% passing `leanchecker --fresh` and honestly tag any uncompiled remainder — NEVER weaken any theorem statement!
3. **Verify C11 + Python R4 `3/3` on the Final Staged Tree:**
   - Exclude `astra_ultra_door43.log`, compiled binaries, `.lake/` build artifacts, and `__pycache__`.
   - Test compiling `laver_engine.c` and `tower_extension.c` (`gcc -O3 -std=c11 ...`), run the Python verification scripts in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical PASS, then remove compiled binaries & `.lake/` before `git add`!
   - Regenerate `SHA256SUMS` covering all shipped study files and confirm `sha256sum -c SHA256SUMS` exits `0`.
4. **Target repo, branch & path:**
   - Clone `Foundation-0/math0` (`origin/main`) into `$HOME/.cache/pr_stage/math0-door43-laver/`.
   - Branch: `feat/ordinary-laver-inverse-limit-soa`
   - Staged directory: `studies/ordinary-laver-inverse-limit-soa/`
5. **Hygiene & External Writing Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, `REPORT.md`, and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 43`, `door43`, `opus56_v27_`, `opus56_`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`. (Rename `verify_door43_laver.py` -> `verify_laver_limit.py` and `DOOR43_LAVER_INVERSE_LIMIT_REPORT.md` -> `REPORT.md`, scrub the `opus56_*` internal scratch path citations in the Provenance section into clean public academic attribution to the December 26, 2026 working draft *Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit*, and update internal script references & `SHA256SUMS`!)
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, honest Law-4 scope (finite computational verification through $A_{12}$ exhaustive LD / $A_{32}$ compressed / $A_{16}$ decoding + quantifier-rank/variable bounds + exact Lean `v4.37.1` theorem count & `leanchecker --fresh` replay status).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body, PR title, `README.md`, and `REPORT.md` — require **0/0** errors!
   - Hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, `.lake/`, compiled binaries, and `__pycache__`.
6. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Foundation-0/math0` via `gh pr create`.
   - Verify live PR via `gh pr view`, then `rm -rf "$HOME/.cache/pr_stage/math0-door43-laver"`.
7. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door43_laver_inverse_limit/MATH0_DOOR43_LAVER_PR_RECEIPT.md` with PR URL, branch, commit SHA, Lean theorem count, `lake build` + `leanchecker --fresh` exit status, R4 `3/3` receipt, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
