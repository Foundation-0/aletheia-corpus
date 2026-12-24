You are a fast GitHub repository scout working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math`.

TASK:
Find the exact public GitHub repository related to integer matrix multiplication that `1337isnot1337` has (or forked) AND to which `ahrazzle` previously contributed (check PRs/commits/issues by `ahrazzle`).

STEPS:
1. Run `gh repo list 1337isnot1337 --limit 100 --json name,isFork,parent,description,url` (or `gh api users/1337isnot1337/repos?per_page=100`) to find any matrix-multiplication / matmul / tensor-rank / Strassen repo. If it is a fork, inspect `parent.full_name` and `source.full_name` via `gh api repos/1337isnot1337/<repo>`.
2. Run `gh search prs --author ahrazzle --limit 50 --json repository,number,title,state,url` (and check `aviv-stack/matmul-explicit-schemes` or any matmul repo found in step 1!) to find the exact upstream repo where `ahrazzle` already contributed!
3. Once you identify the exact canonical upstream repo (`<owner>/<repo>`):
   - Inspect its default branch file tree, `README.md`, `CONTRIBUTING.md`, `LICENSE`, open/merged PRs (especially `ahrazzle`'s previous PRs and any open PRs by `1337isnot1337` or others!), and open issues.
   - Check specifically what ALREADY exists in that repo regarding:
     (a) `<2,2,2>`, `<2,2,3>`, `<2,3,3>`, `<3,3,3>` integer schemes and lowest `nnz` (`139`? lower?),
     (b) Lean 4 formal proofs (`R(2,2,2)=7`, `20p <= 6r`, scheme certificates),
     (c) flip-graph / shear orbit sparsity searches.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/MATMUL_UPSTREAM_TARGET.md` (<= 45 lines, ZERO em/en dashes) with:
   - Exact canonical upstream repo URL, license, and `1337isnot1337` fork/PR relationship.
   - Exact `ahrazzle` prior PR(s) (number, title, state, URL, what it changed).
   - What ALREADY exists vs what is GENUINELY NEW from our `LPI-272C_astra` artifacts (`MatmulRankBounds.lean` zero-import Lean 4 proofs of `R(2,2,2)=7`, `R(2,2,1)=4`, `20p <= 6r`, `144->139` certified path, and `verify_matmul_schemes.py` 576-vertex exhaustive component check).
   - Recommended contribution shape (e.g., Lean 4 formalization PR, or verify/flip-graph PR, or whether we should push for an even sparser scheme `<139` first!).

Return a concise <=10 line summary.
