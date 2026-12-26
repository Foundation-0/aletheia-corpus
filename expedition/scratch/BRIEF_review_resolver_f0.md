# Brief: `review-resolver-f0` (Resolve ALL Inline Code Reviews Across 5 `Foundation-0` Repos)

**Profile:** Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for ALL PR replies, inline thread responses, and edited docs/READMEs).
**Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), **0 GPU use**, **0 pushes to `main`**, `gh` active account `orda-aska`, `WEIGHTS=0`, `0` secrets, `0` `/home/` paths, `0` internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave *`, `#7xxx`), `0` AI/model/vendor names in public PR text.
**Lean Lock (MANDATORY):** Wrap EVERY `lake build` or `$HOME/.local/bin/leanchecker --fresh` command in:
`flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" ...`
NEVER run `leanchecker --help`.

## Target Repositories (Strictly Disjoint from `review-resolver-ml`)
1. `Foundation-0/verge`
2. `Foundation-0/ground0`
3. `Foundation-0/incentre-lattices`
4. `Foundation-0/abios`
5. `Foundation-0/transverse-interp`

## Exact Protocol (Zero Skipped Comments — `K-11` Anti-Skim)
For EACH of the 5 repos:
1. **Audit PR Status:** Query recent merged + all open PRs (`gh pr list --repo <org>/<repo> --state all --limit 25 --json number,title,state,reviewDecision,headRefName,mergedAt`). Record which PRs were merged vs still open!
2. **Fetch EVERY Review & Inline Comment on EVERY Open PR:**
   - Pull `gh api --paginate repos/<org>/<repo>/pulls/<N>/comments` (inline diff comments),
   - Pull `gh api --paginate repos/<org>/<repo>/pulls/<N>/reviews` (review bodies & verdicts),
   - Pull `gh api --paginate repos/<org>/<repo>/issues/<N>/comments` (top-level PR comments).
   - Also check `gh pr view <N> --repo <org>/<repo> --json mergeable,mergeStateStatus,statusCheckRollup` for any merge conflicts or failing CI checks!
3. **Resolve Every Single Comment Thoroughly:**
   - Work in a clean temp clone under `/tmp/rev-f0-<repo>-<N>` (delete when done!).
   - Read every inline comment carefully (`Law 2` steelman: fix root causes honestly, never paper over a real bug, vacuous `Prop` binder, non-`[]` axiom, overclaim, broken test, or merge conflict).
   - Note on `Foundation-0/verge#11`: if open, check both all reviewer comments AND any `Expr.beta` propagation cap / fresh replay feedback cleanly.
   - Note on `Foundation-0/ground0`: preserve strict Pure-`Init` `[]`-axiom + `0` unused `Prop` binders + `leanchecker --fresh RC=0` + all `ground0` CI scripts!
   - Re-run all relevant verification tests (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, C11 `-O3` + ASan/UBSan if C touched, `flock` Lean `lake build` + `leanchecker --fresh` if Lean touched, `sha256sum -c SHA256SUMS` if manifest touched, `$HOME/.local/bin/aletheia audit-check <dir>`).
   - Push clean commits to the PR head branch (NEVER `main`), wait briefly & confirm CI status checks pass (`statusCheckRollup`).
   - Reply in natural, grounded **`apros`** prose to each review comment/thread (or post one clear itemized response referencing every comment ID / file:line + exact fix commit SHA + verification evidence).

## Deliverable & Exit Protocol (`SOP-17`)
- Write compact receipt (`<=35L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_REVIEW_RESOLVER_F0_DEC11.md` listing for all 5 repos:
  - Merged PRs confirmed,
  - Every open PR fixed: PR#, count of review comments resolved, new commit SHA, CI check summary, and any remaining items (if any).
- Post `<=8L` / `<=1,500 B` `@coordinator [done]` summary to the swarm board with receipt path & SHA-256, and call `swarm_wait` in the same final turn (`0` `tool_calls=[]`).
