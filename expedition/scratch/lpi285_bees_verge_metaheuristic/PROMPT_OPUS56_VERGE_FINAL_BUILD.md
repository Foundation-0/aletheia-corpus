# Final Production Build & PR (`claude-opus-5-6`): Unified Regime-Gated Metaheuristic Upgrade for `Foundation-0/verge`

**Domain:** Pure combinatorial optimization, exact rational linear algebra (`LDL^T`, `M13` RREF, `M2` symmetry quotient, proof-DAG verification), Lean 4 pure-`Init` formal verification, and Python systems engineering.

## Primary Specification & Evidence to Follow Strictly
Read these files completely BEFORE editing `[REDACTED_SECRET:unix_home_path]/Projects/verge`:
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/SPEC_VERGE_METAHEURISTIC_UNIFIED.md`** (binding production specification — follow EVERY module, interface, invariant, Keep/Kill gate, Lean theorem, and `V1–V5` release gate!)
2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/FINDINGS.md`**
3. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/SOP27_WHY_PEEL_VERGE_METAHEURISTIC.md`**
4. Existing repository `[REDACTED_SECRET:unix_home_path]/Projects/verge/` (`README.md`, `verge/*.py`, `verge_phys_v2/*.py`, `lean/` or existing tests/CI workflows).
5. **Mandatory Public Prose Standard (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE writing any public docs, `README.md` updates, or PR body!

## Execution Plan (Budget 900s Cleanly — Ship a Rock-Solid Verified PR!)
1. **Branch Setup (`[REDACTED_SECRET:unix_home_path]/Projects/verge`):**
   - Check `git status`, `git branch`, and remote `origin` (`Foundation-0/verge`).
   - Ensure `main` is clean and up to date, then create a clean feature branch: `git checkout -b feat/regime-gated-meta-search`.
2. **Implement the Unified Architecture (`SPEC_VERGE_METAHEURISTIC_UNIFIED.md`):**
   - Implement ONLY the `KEEP_CORE` and `KEEP_GATED` operators:
     - **Gate 0:** Analytical `M13` / Rayleigh fast-path
     - **Gate 1:** Two-Stage Orbit Quotient (`M2` Stage-1 1 rep/orbit + Stage-2 raw fallback — NO period-$K$ loop bug!)
     - **Gate 2 (OPT-IN):** 4-conjunct Port Leverage (`unquotiented AND max_keys_per_port == 1 AND max_port_mult <= hi/lo AND hub_fail`)
     - **Gate 3:** `BlamedPartialRestartBees` (`e/m` multi-site allocation, exact `blame` + untried 1-swap, `stlim` site abandonment + exact `closed` partial-certificate retention, verified-only credit `A_safe` [positive credit iff exact `closed` block; zero graded positive pheromone on uncertified states!], non-improvement-gated `ngh` shrink + partial-restart reset + VND `r=1` fast-path)
     - **Gate 4 (UNCONDITIONAL):** Isolated Terminal Firewall `Gate(I, c)` + per-goal `DI-1` / live `M9` axiom audit (`0` heuristic/RNG leakage into certified objects!)
   - Strictly exclude all `KILL_DESTRUCTIVE` / `KILL_DECORATIVE` operators (NO unverified positive HCF/MMAS pheromone, NO Physarum conductance, NO ACS local evaporation, NO non-quotient centre anti-pheromone!).
   - Integrate cleanly with `verge` CLI (`python3 -B -m verge`) preserving full backward compatibility on existing Suites A, B, C (`Q_Schur`, `Q_WCS`, `Q_MM`).
3. **Formalize & Verify the 7 Pure-`Init` `[]`-Axiom Lean 4 Theorems:**
   - Implement the 7 pure-`Init` theorems specified in `SPEC_VERGE_METAHEURISTIC_UNIFIED.md` in the Lean module path specified by the spec (or `lean/VergeMetaSearch.lean` if no Lean dir exists yet).
   - Compile with `lean` (check `which lean` and `$HOME/.local/bin/leanchecker`), verifying `rc=0`, `0 sorry`, and `#print axioms` showing **ZERO axioms (`[]`)** (or document exact Lean compiler version + axiom output honestly!).
4. **Run All Release Gates (`V1–V5`), 3-Mode R4 Parity & Tamper Suite:**
   - Execute full unit + exact-arithmetic verification tests + tamper tests (ZERO bare `assert`s — `raise RuntimeError(...)` on failure).
   - Verify 3-mode R4 parity (`python3 -B`, `python3 -O -B`, `python3 -B -W error` with `PYTHONDONTWRITEBYTECODE=1`) produces bit-identical stdout SHA-256!
   - Run the controlled 20-seed Holm-Bonferroni regression/improvement verification across the obstruction suites confirming our unified solver matches or dominates all baselines with **ZERO destructive interference**!
5. **Public Hygiene, `apros` Docs, Push & Open PR on `Foundation-0/verge`:**
   - Update `README.md` / docs cleanly in `apros` voice (**ZERO em dashes `U+2014` or en dashes `U+2013`**, **ZERO internal tracking IDs** like `LPI-*`, `SOP-*`, `CS-*`, `SGQ4`, `EXP-*`, `Track S*`, `AUDIT-*`, `#45xx` — use standard mathematical names like *verified-only credit*, *negative-only update*, *two-stage orbit quotient*, *partial-restart Bees*! **ZERO `/home/<user>` paths**, **ZERO private repo mentions**, **ZERO secrets**, **ZERO `__pycache__`/`.pyc` files**!).
   - Verify `git status` & grep hygiene check (`0` leaks) across the entire diff.
   - Commit cleanly on `feat/regime-gated-meta-search`, `git push -u origin feat/regime-gated-meta-search`, and open a clean `apros`-polished PR via `gh pr create --repo Foundation-0/verge --base main --head feat/regime-gated-meta-search ...`.
6. **Final Receipt (`<= 30 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/RECEIPT_VERGE_FINAL_BUILD_OPUS56.md` with:
     - Repo, branch, commit SHA, and PR URL
     - Summary of implemented Gates 0–4 and excluded KILL list
     - Benchmark results across Suites S1–S4 / A–D / G(16,8) / Verge Suites A–C (`Q_Schur`, `Q_WCS`, `Q_MM`) confirming 0 destructive interference
     - Exact check counts, tamper-test counts, 3-mode R4 stdout SHA-256
     - Lean 4 theorem count (`7/7`), compile RC, and `#print axioms` status
     - Public hygiene audit (`host_paths=0`, `internal_ids=0`, `em_en_dashes=0`, `secrets=0`, `apros=PASS`).
