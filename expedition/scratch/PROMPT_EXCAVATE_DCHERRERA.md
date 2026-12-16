Execute a full **`SOP-9` + `SOP-10` + `SOP-18` + `SOP-19` Author-Graph Portal Excavation** on GitHub user **`dcherrera`** (invited collaborator who explicitly asked for contributions — we want to open a high-signal two-way scientific/formalization stream!).

CWD: `$HOME/Projects/expedition/scratch/portal_dcherrera`
(READ-ONLY excavation — ZERO pushes, ZERO PRs, ZERO comments posted in this discovery pass!)

Steps:
1. **Full Public Repo Enumeration (`SOP-10`, `isPrivate == false`):**
   - Use `gh api users/dcherrera --jq '{login,name,bio,blog,company,location,public_repos}'` and `gh api --paginate "users/dcherrera/repos?per_page=100&type=owner"` (filter `isPrivate == false` / `private == false`, sort by `pushed_at` descending!).
   - Also check any public orgs/gists or personal website (`blog`) linked from the profile (public-only, 0 CAPTCHA bypass, `SOP-18`).
2. **Full-Branch, Open-PR & Open-Issue Excavation (`SOP-9`):**
   - For the top active / research-relevant repos of `dcherrera` (especially any math, Lean 4, formal verification, physics, ML/quantization, optimization, systems, or open-problem repos, plus any repo with `CONTRIBUTING.md`, `REVIEW.md`, open issues, `help wanted`, `sorry`s, or open PRs):
     - Enumerate non-`main` branches, open PRs, open issues, recent commits, `README.md`, `CONTRIBUTING.md`, and `lean-toolchain` (if Lean).
     - Inspect key proof/code/spec files (shallow HTTPS clone into `$HOME/.cache/aletheia-work/dcherrera_<repo>` ONLY if needed, and `rm -rf` or keep clean — note any `sorry`, axioms, unformalized gaps, performance bottlenecks, or exact algebraic/numerical conjectures!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip labels (`Stage A -> Stage B`) to raw mathematical/systems primitives across `dcherrera`'s highest-signal repos and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Portal: GitHub dcherrera author-graph" --text "<domain-stripped primitives>" --json`
     (check hits across all 7 pillars: `SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`!).
   - Record honest **Law-4 novelty** (`N0`/`N1`) and **Law-5 exact-operator transfer/obstruction** (0 vocabulary smuggling!).
4. **Rank Concrete Two-Way Contribution & Convergence Targets:**
   - Identify the **top 3 concrete, high-signal contribution targets** (where we can either close a Lean `sorry`/axiom/gap, supply an exact-$\mathbb{Z}/\mathbb{Q}$ certificate, fix a real bug/perf bottleneck, or cross-pollinate one of our proven theorems cleanly into `dcherrera`'s repo, AND identify what `dcherrera`'s work brings back to our repos!).
   - Check `H4` boundary explicitly: tag each target as **`H4_CLEAN`** (pure math, formal verification, physics, compilers, UI/UX — eligible for Claude + Codex + Qwen + Muse) vs **`H4_ML_NON_CLAUDE`** (ML/RL/quant/inference/weights — ZERO Claude!).
5. **Write Structured Dossier & Crisp Receipt:**
   - Save full inventory JSON/markdown dossier to `$HOME/Projects/expedition/scratch/portal_dcherrera/DCHERRERA_DOSSIER.md` (clean, zero secrets/host paths).
   - Write concise `<= 20` line receipt to `$HOME/Projects/expedition/scratch/portal_dcherrera_receipt.txt`:
     - `PROFILE=...`, `PUBLIC_REPOS=...`, `ACTIVE_RESEARCH_REPOS=...`,
     - `TOP_REPO_1=...` (name, language/toolchain, open issues/PRs/branches, `H4` tag, exact gap/contribution hook),
     - `TOP_REPO_2=...`, `TOP_REPO_3=...`,
     - `SOP19_INTERPOSE_HITS=...`,
     - `TWO_WAY_INBOUND=...` (what `dcherrera` unlocks for our orgs!),
     - `TWO_WAY_OUTBOUND=...` (exact surgical PR #1 we can build & verify next!),
     - `AUDIT_CHECK=PASS` (run `$HOME/.local/bin/aletheia audit-check .` in CWD after cleaning any hidden sandbox dotfiles!).
