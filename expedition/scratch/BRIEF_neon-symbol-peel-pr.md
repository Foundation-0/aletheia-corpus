# Pure-Neon Strike: SOP-27 Why-Peel, Tightening Probe, and Clean `Foundation-0/math0` PR for Hilbert-Book Signed-Inertia Work

## Strict Rules
- **Pure-Neon Local Execution:** Do NOT invoke external CLIs (`codex`, `vibe`, `hermes`, `claude`, `opencode`, `qwen`, `devin`, `muse`, `commandcode`). Work purely with your own tools, Python (`python3 -I -B`), and Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`).
- **Zero Leaks & Public Prose (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing the public `README.md` and `PR_BODY.md`. Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `duo-*`), zero model/CLI/vendor names, zero `Co-Authored-By` trailers. Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- **Zero Bare Asserts (`R4`):** No bare `assert` statements in Python scripts; test under `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Source Material
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/`
- Key files: `FINDINGS.md`, `REPORT_duo-symbol.md`, `DuoSymbolMaster.lean`, and all 19 Lean modules + `verify_duo_symbol.py`.

## Tasks
1. **Full SOP-27 Retrodictive Why-Peel & False-Bedrock Sieve (T1–T4):**
   - Peel `REPORT_duo-symbol.md` and `DuoSymbolMaster.lean` layer by layer to certified bedrock.
   - Apply T1–T4 false-bedrock tests specifically to:
     (a) the signed-arm gap $2 + 8\sqrt{r} < n_{\min}(r) \le 8r + 3$ (can we close exact $n_{\min}(3)$ or tighten the general upper/lower bound in Lean 4.36.0 right now?),
     (b) the fold saturation $2\Delta_{\mathrm{int}} = (8r+2)^2$ and the rank-$r$ prime-log inertia equality $\mathrm{ind}_-(G_{\mathrm{bord}}(\log p)) - 1 = \mathrm{ind}_-(K_{1/B}) = \mathrm{rank}\,F = -\Delta\Phi/(2\pi) = r$,
     (c) the dual-cone minimax $P_Q(x,y) = \min_{t \ge_Q y} \langle x, t \rangle$ and what breaks if the cone $Q$ is non-polyhedral or indefinite.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/SOP27_WHY_PEEL_DUO_SYMBOL.md` with clear `TRUE_BEDROCK` vs `FALSE_BEDROCK_SUSPECT` verdicts and exact equations.
   - If you crack a concrete bonus theorem (e.g. exact $n_{\min}(3)$ or tighter $n_{\min}(r)$ bound), formalize & `leanchecker -v` verify it in Lean 4.36.0!

2. **Stage a Clean, Verified `Foundation-0/math0` PR (Do NOT Push — Stage Locally):**
   - Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_hilbert_book`, create branch `feat/hilbert-book-signed-inertia-cone`.
   - Copy all verified Lean modules and the Python oracle into `studies/hilbert-book-signed-inertia/` (ensure self-contained imports — include any needed `DazeCounting.lean` cleanly if imported, with proper attribution, zero broken imports).
   - Remove any internal jargon/paths/model names from comments and module headers if present.
   - Verify EVERY `.lean` file compiles with `lean -DwarningAsError=true` and passes `leanchecker -v`, with all public theorems using only `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `axiom`, 0 `native_decide`).
   - Run `3x R4` on the Python oracle (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Write `studies/hilbert-book-signed-inertia/README.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/PR_BODY_HILBERT_BOOK.md` in Raz's voice (`apros`).
   - Run a leak grep across the staged folder confirming ZERO `[REDACTED_SECRET:unix_home_path]`, zero `LPI-`/`SOP-`/`duo-`, zero model/CLI names.
   - Commit cleanly with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`. Do NOT push (coordinator pushes standalone).

3. **Draft a `site/records.json` `headliners` Snippet:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/HEADLINER_ENTRY.json` (valid JSON object with `title`, `tex`, `text`, `evidence`, `url`, `problem` matching `math0#200` `site/records.json` `headliners.theorems` schema, in `apros` prose, placeholder `url` to be filled once PR is opened).

4. **Finish Protocol (SOP-17):**
   - Write compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/PEEL_PR_FINDINGS.md` (`<=30L`, verbatim claims, SHA-256 hashes, `leanchecker -v` count, branch & commit SHA, `SOP-27` verdict counts).
   - Call `post_message` (`<=8L`/`<=1500B` `[done]` with `PEEL_PR_FINDINGS.md` path, SHA-256, branch, commit SHA, verdicts) AND `swarm_wait` in the same final turn.
