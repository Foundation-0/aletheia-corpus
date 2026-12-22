# Final Production Build, Verification & PR (`gpt-6.3-astra`): Unified Regime-Gated Metaheuristic Upgrade for `Foundation-0/verge`

## Handoff Context
An earlier run started implementing the unified regime-gated metaheuristic upgrade on branch `feat/regime-gated-meta-search` inside `[REDACTED_SECRET:unix_home_path]/Projects/verge` (leaving `verge/meta_search.py`, `lean/VergeCore/MetaSearch.lean`, and edits to `lean/VergeCore.lean`, `lean/VerifyAxioms.lean`, `verge/ef_compression.py`, `verge/lean_axiom_auditor.py`, `verge/reverse_math.py`), then hit a mid-session model-policy fallback + timeout before finishing CLI integration, tests, benchmarks, Lean builds, docs, and the PR.
You are taking over the **entire** task cleanly to audit every line already written, finish the implementation strictly to spec, pass EVERY verification & Lean gate, polish public docs under `apros`, commit, push, and open the PR on `Foundation-0/verge`!

## Primary Specification & Evidence to Follow Strictly
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/SPEC_VERGE_METAHEURISTIC_UNIFIED.md` (binding production spec: Gates 0–4, Keep/Kill list, 7 Pure-`Init` `[]`-axiom Lean 4 theorems, `V1–V5` release gates!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/FINDINGS.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/SOP27_WHY_PEEL_VERGE_METAHEURISTIC.md`
4. **Mandatory Public Prose Standard (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE editing `README.md`, docs, or the PR description!

## Execution Checklist (Complete All Steps Within 900s!)
1. **Audit & Complete Implementation on Branch `feat/regime-gated-meta-search` (`[REDACTED_SECRET:unix_home_path]/Projects/verge`):**
   - Inspect all modified/untracked files (`git status`, `git diff`, `verge/meta_search.py`, `lean/VergeCore/MetaSearch.lean`).
   - Verify EVERY `KEEP_CORE` & `KEEP_GATED` requirement from `SPEC_VERGE_METAHEURISTIC_UNIFIED.md` is cleanly, faithfully implemented (Gate 0 Rayleigh/`M13` fast-path; Gate 1 Two-Stage Orbit Quotient with NO period-K loop bug; Gate 2 OPT-IN 4-conjunct Port Leverage; Gate 3 `BlamedPartialRestartBees` with `e/m` multi-site, exact `blame` + untried 1-swap, `stlim` + exact `closed` partial restart, verified-only credit `A_safe` [ZERO positive credit on uncertified states!], non-improvement `ngh` shrink + partial-restart reset + VND `r=1`; Gate 4 unconditional isolated Terminal Firewall `Gate(I, c)` + per-goal `DI-1` / live `M9` axiom audit!).
   - Verify ZERO `KILL_DESTRUCTIVE` / `KILL_DECORATIVE` operators remain anywhere (no graded positive HCF/MMAS pheromone on unverified states, no Physarum conductance, no ACS local evaporation, no non-quotient centre anti-pheromone!).
   - Wire cleanly into `verge/cli.py` and existing test/verification harness (`tests/` or `verge/verify_meta_search.py`) without breaking backward compatibility on `python3 -B -m verge` (`Q_Schur`, `Q_WCS`, `Q_MM`, Suites A/B/C!).
2. **Lean 4 Formal Verification (7/7 Pure-`Init` `[]`-Axiom Theorems):**
   - Audit `lean/VergeCore/MetaSearch.lean`, `lean/VergeCore.lean`, and `lean/VerifyAxioms.lean`.
   - Run `lake build` (inside `[REDACTED_SECRET:unix_home_path]/Projects/verge/lean` or repo root where `lakefile.*` lives) AND check `#print axioms` + `$HOME/.local/bin/leanchecker --fresh` (if available) to verify **0 `sorry`**, **7/7 Pure-`Init` `[]`-axiom theorems** (zero `Classical.choice`, zero `propext`, zero `Quot.sound`, zero `Lean.ofReduceBool`!), and `rc=0`!
3. **Run All `V1–V5` Release Gates, 3-Mode R4 Parity, Tamper Suite & 20-Seed Benchmark:**
   - Ensure ZERO bare `assert`s anywhere in new/modified Python modules (`raise RuntimeError(...)` / `verge.exact.require`).
   - Run 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1 python3 -B`, `-O -B`, `-B -W error`) on BOTH `python3 -B -m verge` AND the new meta-search verification/tamper suite — verify bit-identical stdout SHA-256!
   - Run the controlled 20-seed Holm-Bonferroni verification benchmark confirming:
     - Gate 0–4 unified engine beats/matches baselines across S1–S4, Suites A–D, and `G(16,8)` with **ZERO destructive interference**!
     - Per-goal `DI-1` & terminal firewall tamper tests: 100% rejected!
4. **Public Hygiene, `apros` Docs, Push & Open PR on `Foundation-0/verge`:**
   - Update `README.md` / docs cleanly in `apros` voice (**ZERO em dashes `U+2014` or en dashes `U+2013`**, **ZERO internal tracking IDs** like `LPI-*`, `SOP-*`, `CS-*`, `SGQ4`, `EXP-*`, `Track S*`, `AUDIT-*`, `#45xx` — use standard math names like *verified-only credit*, *negative-only update*, *two-stage orbit quotient*, *partial-restart Bees*! **ZERO `/home/<user>` paths**, **ZERO private repo mentions**, **ZERO secrets**, **ZERO `__pycache__`/`.pyc` files**!).
   - Run full hygiene grep across the entire git diff confirming `0` leaks.
   - Commit cleanly on `feat/regime-gated-meta-search`, `git push -u origin feat/regime-gated-meta-search`, and open a clean `apros`-polished PR via `gh pr create --repo Foundation-0/verge --base main --head feat/regime-gated-meta-search ...`.
5. **Final Receipt (`<= 30 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/RECEIPT_VERGE_FINAL_BUILD.md` containing:
     - Repo, branch, commit SHA, and PR URL
     - Implemented Gates 0–4 + excluded KILL list summary
     - Benchmark numbers across S1–S4 / A–D / G(16,8) / Verge Suites A–C (`0` destructive interference)
     - Exact check counts, tamper-test counts, 3-mode R4 stdout SHA-256
     - Lean 4 theorem count (`7/7`), `lake build` RC, `leanchecker --fresh` RC, exact `#print axioms` (`[]`)
     - Hygiene audit (`host_paths=0`, `internal_ids=0`, `em_en_dashes=0`, `secrets=0`, `apros=PASS`) + honest handoff note (initial partial draft on branch audited & completed by unrestricted peer after mid-session policy fallback on `claude-opus-5-6`).
