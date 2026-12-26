# W18-C — Package Verified W16-C (1,245/1,245 Exact MatMul) + W15-A3 (GRH Shells / Collatz n=25 / K_64 Cycles) to Draft PR on Foundation-0/math0

## Objective
Package our two uncaptured, already-verified exact-math waves into a clean, self-contained **Draft PR** on **`Foundation-0/math0`** per `SOP-11b` and `SOP-14`.
- **DO NOT INCLUDE `W17-D` (DAZE `12-19`)** — that is held private locally pending PI confirmation.
- **NEVER** write temporary clones/files to `/tmp` (use `$HOME/Projects/expedition/scratch/pr_stage_w18c_math0` or a worktree of the local `math0` checkout).
- **NEVER** force-push, never leak `/home/<user>` paths, secrets, `chabi/*`, or binary weights (`WEIGHTS=0`), and use `0` bare `assert`s in all Python code.

## Source Artifacts to Inspect & Package
Locate all exact source scripts, JSON results, peel reports, and receipts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`:
1. **`W16-C` (Exact MatMul Schemes Corpus — `aviv-stack/matmul-explicit-schemes`):**
   - Receipt: `RECEIPT_W16C_FULL_1245_PARETO_AND_SYNC.md` (`1,245/1,245 PASS`, `0 FAIL`, `0 SKIP`; `pure_int=158`, `pure_dyadic=646`, `non_dyadic=441`; best $\omega_{\mathrm{eff}} = 2.795563039594824$; universal exact lower bound $G \ge mnp$ with empirical corpus floor $G/(mnp) = 803/20 = 40.15$; `29` nondominated integer/dyadic Pareto schemes; `25/25` independent `Fraction` reference checks + `60/60` corruption rejections; `3× R4` SHA-256 `4f5d8e2c2292b1635cd8d069f9e34d167e3cc79766bade74675f906c35a97a33`).
   - Find the exact `W15-B`/`W15-B3`/`W15-C`/`W16-C` verifier scripts, reports, and JSON summary files (do NOT commit massive multi-MB upstream corpus dumps if external; include our verifier script, compact verified summary JSON/CSV of the 29 Pareto schemes + full-corpus statistics, exact proof of $G \ge mnp$, `SOP-27` peel, and clear upstream reproduction instructions!).
2. **`W15-A3` (GRH Shells `IsCutBessel` + Collatz `n=25, m=2/7` Rotating Cut + Zenodo `25445161` $K_{64}$ `1,953/1,953` Cycles):**
   - Receipt: `RECEIPT_W15A3_GRH_SHELLS_COLLATZ.md` & `RECEIPT_W15A_GOLDBACH_COLLATZ.md`.
   - Find the exact `W15-A`/`W15-A2`/`W15-A3` exact-integer probe script (SHA `98e0cd04…`, `3× R4` SHA `63a4d4d745f0bbd57238a052e631f5ffd4d2cda2bdec0ef63fffbebfeed56ae4`), Collatz row-2 `(t,k)=(2605281674813,1643749725074)` (`n=25, m=2/7`) and row-3 candidate `(3798934114911,2396860564955)` (`m=3/7`) exact checks, `lsernau/grh-lean` source-level operator audit (`IsCutBessel`, `GaugesDifferLe.of_succ` — clearly marked `source-inspected / full Lean replay OPEN` per Law 4!), and Zenodo `25445161` $K_{64}$ `1,953/1,953` Hamiltonian cycle verification!

## Repo Conventions & Verification Gates
1. Check existing local `math0` clone (e.g., `$HOME/Projects/math0` or `$HOME/Projects/Foundation-0/math0`, or inspect `git remote -v` / `gh repo clone Foundation-0/math0 "$HOME/Projects/expedition/scratch/pr_stage_w18c_math0"`). Inspect recent directory structure and PR conventions on `Foundation-0/math0` (`origin/main`).
2. Create clean branch `w18c-exact-matmul-collatz-grh-audits` off `origin/main`.
3. Place the packaged work cleanly under e.g. `research/exact_matmul_1245_and_number_theory_audits/` (or match `math0`'s existing layout — check `ls` on `origin/main` first!) with:
   - `README.md` (clear, direct, Law-4 honest novelty/scope tags: exact verified vs `OPEN` Lean full-build / practical runtime boundary; `0` internal tracking IDs like `W15-A3`/`W16-C`/`LPI-*`/`SOP-*` in public prose? Wait — `math0` is our own org repo and Raz said we don't need `apros` for our own repos, just clean clear engineering prose, `0` `/home/<user>` paths, `0` secrets!).
   - Clean self-contained Python verifiers (`0` bare `assert`s, `py_compile` PASS) + exact `3× R4` verification run on all self-contained scripts (`Collatz`/`K_64` probe and, if the local cloned matmul corpus is available, run or verify the `W16-C` verifier and include the compact verified Pareto/summary JSON).
   - Structured reports & verification receipts with SHA-256s.
4. Pre-push audit:
   - `0` bare `assert`s (AST check across all `.py` files added)
   - `0` `/home/` paths (`rg -n '/home/'` on staged diff)
   - `0` secrets / credentials / `chabi`
   - `WEIGHTS=0` (no `.pt`/`.bin`/`.safetensors`/large binaries)
   - `git diff --check` PASS, `py_compile` PASS
5. Commit with exact author/committer:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"`
   - `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"`
   - `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
6. Push branch to `origin` and open a **Draft PR** (`gh pr create --draft`) on `Foundation-0/math0`.
7. Write a compact **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18C_MATH0_PR.md` containing: PR URL, branch, commit SHA, file count, fresh `3× R4` verifier SHAs, and audit counts (`asserts=0`, `host_paths=0`, `secrets=0`, `WEIGHTS=0`).
