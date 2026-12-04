# Mission: `f0-incentre-shipper` — Promote Blinded-Passed (`16/16 PASS`) `212`-Theorem Pure-`Init` Silver-Polytope Package to `Foundation-0/incentre-lattices`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT load multi-GB PyTorch/HF models or touch local GPU.
- **Public vs Private Hygiene (`SOP-14` / `SOP-15`):**
  - Check `gh repo view Foundation-0/incentre-lattices --json isPrivate,defaultBranchRef,url` (standalone `gh` command!).
  - Check `gh api repos/Foundation-0/incentre-lattices/code-scanning/default-setup --jq .state 2>/dev/null` before touching any CI/CodeQL workflows.
  - **Zero Internal IDs & Zero Leaks:** Strip ANY internal tracking IDs (`EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `#60xx`), auditor model/CLI names, and host paths (`unix_home_path`) from promoted docs/code! Keep pure Law-4 scientific prose (`exact`/`sampled`, honest `FALSIFIED` note on Arm B2 `d=64` LLM MSE RVQ!).
  - **PR Discipline:** If `isPrivate == false` (public), push to a clean feature branch `feat/silver-polytope-pure-init-lean` and open a clean PR on `Foundation-0/incentre-lattices` (so CI runs cleanly before merge!). If `isPrivate == true`, push cleanly to `main` or PR per repo conventions.
  - **Standalone Unsandboxed Commands (`SOP-20`):** Run `git -C <dir> push ...` and `gh ...` as standalone commands (no `&&`/`;`/`||`/`$(...)`).

## Execution Steps
1. Inspect `Foundation-0/incentre-lattices` (locate local clone under `$HOME/Projects/` or clone cleanly into `$HOME/Projects/incentre-lattices` if absent; inspect existing branches, open PRs per `SOP-9`, existing Lean modules, and CI).
2. Copy verified artifacts from `$HOME/Projects/expedition/studies/silver_polytope_rescue/` (which just passed blinded external R1 audit `P0=0 | P1=0`, `121/121` mutate, `212` Pure-`Init` Lean 4.36.0 thms) into a clean directory matching `incentre-lattices`'s repo layout (e.g., `silver_polytope_lean/` or `studies/silver_polytope/`, zero `__pycache__`/`.lake` artifacts, zero overlap/destruction of existing files).
3. Polish `README.md` for external/scientific readers (Law 4 scope & honest attribution: `212` Pure-`Init` Lean 4.36.0 theorems / `290` decls, `leanchecker --fresh RC=0`, `0` Choice/sorry, exact $\mathbb{Q}(\sqrt{2})$ angle-halving `max_err=5.55e-17`, Pell-Lucas, `CaB_6`/all-$n$ Farkas SOS, `274,625`-cell `d=64, L=3` census `630.90x min_r` vs centroid, AND honest falsification of `d=64` Silver-Inc-RVQ vs `BW_16^int`/`NVFP4` for LLM weight MSE).
4. Re-verify inside the `incentre-lattices` tree:
   - Cold `lake build -R` + `-DwarningAsError` + `leanchecker --fresh RC=0` (`0` Choice/sorry/dsimp/simp).
   - `3x -I -B` bit-identical oracle + test run (`0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <target_dir> --safety-scan --lean-audit --include-host-hygiene` (exit 0, `0` secrets, `0` host paths, `PYCACHE=0`, `WEIGHTS=0`).
5. Commit cleanly, push standalone (`git -C ... push -u origin feat/silver-polytope-pure-init-lean`), open a clean PR on `Foundation-0/incentre-lattices` (or push `main` if private), and post a concise update on `incentre-lattices`'s open Breakthrough Tracker issue if one exists (`SOP-15`, standalone `gh`).
6. Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, PR/commit URL + SHA + `isPrivate` + `audit-check 0` + theorem count) + `swarm_wait(since=<head>)` in the same final turn!
