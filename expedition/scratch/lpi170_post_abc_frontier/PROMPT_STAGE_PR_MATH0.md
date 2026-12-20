# Stage Public Org PR for Foundation-0/math0 (Post-abc Internal Engine, 181/16 Rational Refinement & Fin-4 Non-Tree Witness)

You are staging a clean, verified PR branch for `Foundation-0/math0` (our own public org repo — PR-first per SOP-11b). DO NOT run `git push` or `gh pr create`; leave the verified committed branch ready in `/tmp/pr_math0_post_abc` so the coordinator executes the standalone push & PR creation.

## Mandatory Prose Gate (SOP-24 / apros)
BEFORE writing `README.md` or `PR_BODY_MATH0.md`, you MUST read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (if present; check `ls [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/`)
Write ALL external prose (`README.md`, `PR_BODY_MATH0.md`, commit messages) in Raz's composed scientific voice: direct, dense causal connections, British spelling where natural, honest about boundaries/scope, zero stock intros, zero AI filler.

## Strict Zero-Leak Rules & Apache-2.0 Attribution
ZERO occurrences in ANY committed file, Lean comment, Python script, `README.md`, commit message, or `PR_BODY_MATH0.md` of:
- `[REDACTED_SECRET:unix_home_path]` or any local user/home path
- Internal tracking IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`, `S1`–`S7`, `W1`–`W5`, `B1`–`B4`, `N0`/`N1`/`N2`, `AUDIT-*`, `Track S*`)
- Model, CLI, or vendor names (`Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `OpenAI`, `Anthropic`, `Co-Authored-By`)
- **Attribution:** Clearly credit `lsernau/abc-lean` (Apache-2.0) in `README.md` and `NOTICE` for the upstream Witt/Vojta infrastructure that `RationalAbcRefinement.lean`, `RationalAbcStep32.lean`, and `InternalEngineBeyondAbc.lean` build upon.

## Step-by-Step Execution (<= 240s)
1. Clone `https://github.com/Foundation-0/math0.git` (depth 1) into `/tmp/pr_math0_post_abc`, inspect `studies/` layout, and create branch `feat/post-abc-internal-engine-refinement`.
2. Create `studies/post-abc-internal-engine/` containing clean, sanitized-comment copies (preserving 100% of mathematical definitions/proofs, renaming `S1Rational`->`RationalAbcStep16` if safe or keeping module names clean so imports compile without clashes, stripping any internal IDs/host paths/model names from comments and headers!):
   - `RationalAbcStep16.lean` (from `S1Rational.lean` — slope `91/8 = 11.375`, `min(⌊23t/2⌋+82, ⌊91t/8⌋+84)`)
   - `RationalAbcStep32.lean` (from `S6RationalTighter.lean` — slope `181/16 = 11.3125` at `k=32`, beating `91/8` for `n >= 4464`, with documented exact asymptotic infimum `1437/128 = 11.2265625`)
   - `InternalEngineBeyondAbc.lean` (from `InternalEngineBeyondAbc.lean` — fixed-arity `O(q log(q+1))` short-tangent exponent, formalized 3-level tower obstruction `16(l+3) > 59(t+2)`, direct $(n+1)$-term $S$-unit / primitive integer / power-sum index bounds)
   - `FiniteNonTreeWitness.lean` (from `S3_HeadlineAttack.lean` — constructive `Fin 4` metric witness behind `Tensor.HasNonTreeFunctional K`)
   - `finite_nontree_oracle.py` (from `s3_exact_oracle.py` — sanitized comments, 0 bare asserts, verified in 3x R4 modes!)
   - `NOTICE` (Apache-2.0 upstream attribution to `lsernau/abc-lean`) + `README.md` (`apros` voice, exact theorem inventory, honest scope & limitations, reproducible Lean `v4.36.0` build & `leanchecker -v` commands).
3. **Fresh Clean-Room Verification inside `/tmp/pr_math0_post_abc`:**
   - Compile ALL 4 `.lean` files using pinned Lean `v4.36.0` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`, plus upstream `abc-lean` oleans from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` and its packages) into `/tmp/pr_math0_olean` (OUTSIDE the git repo!).
   - Run `leanchecker -v` on ALL 4 modules (must exit 0!).
   - Run `finite_nontree_oracle.py` in all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, identical stdout, exit 0).
   - Remove `/tmp/pr_math0_olean` after verification (zero `.olean` or `__pycache__` committed!).
4. **Zero-Leak Scan & Clean Commit:**
   - Run `rg -n` across all staged files AND `PR_BODY_MATH0.md` for forbidden patterns (`/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `Co-Authored-By`, `S1Rational`, `S3_`, `S6Rational`, `sorry`, `admit`, `native_decide`). Must have **0 hits**!
   - Commit on branch `feat/post-abc-internal-engine-refinement` with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/PR_BODY_MATH0.md` (`apros` prose, zero leaks).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/STAGE_MATH0_SUMMARY.md` (`<=20` lines: branch, commit SHA, 4/4 leanchecker + 3/3 R4 status, leak-scan=0, PR title).
