# Wave-10 Final Diamond Strike #39 — La Jolla Covering Designs $C(v, k, t)$ Wave-2 (`t=3,4,5,6` + Zero-Axiom Lean 4.37.1)

You are an autonomous frontier combinatorial-design researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: execute a **razor-fast 11–14 minute Wave-2 follow-up** on Dan Gordon's **La Jolla Covering Repository** (`doi:10.5281/zenodo.24119701`), reusing the already-fetched LJCR snapshot and proven construction/verification machinery from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/`, to smash **8–20+ UNTOUCHED LJCR covering design cells** with **ZERO overlap** against `LOCAL34`, packaged with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 replay, and strict prose/hygiene checks!

**STRICT TIME BUDGET:** Target completion in **11–14 minutes**! Reuse the downloaded LJCR table & fast search engine from `local34_covering_designs_ljcr/` immediately in the first 60 seconds so zero time is spent on setup!

## Mandatory Scientific & Engineering Rules
1. **Immediate Fast-Start & Zero-Overlap Exclusion (First 60 Seconds):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/deliverable/` (including `WHY_PEEL.md`, `sources.json`, and any cached LJCR tables/scripts).
   - **STRICTLY EXCLUDE** all 9 cells already improved by `LOCAL34`:
     `(19,7,5)`, `(20,7,5)`, `(20,8,6)`, `(21,8,6)`, `(43,5,3)`, `(44,5,3)`, `(45,5,3)`, `(46,5,3)`, `(47,5,3)`.
   - Save exact LJCR Zenodo archive citation (`doi:10.5281/zenodo.24119701`) + checked 2025–2026 literature in `deliverable/sources.json` (zero stale claims!).
2. **High-Leverage Untouched LJCR Families (6-Minute C++17 `-O3` Search, `OMP_NUM_THREADS=2`):**
   - Notice where `LOCAL34` just cut `-335`, `-274`, `-101`, `-81`, `-60`, `-49` blocks! Attack the immediately adjacent HUGE-GAP LJCR cells where $\binom{v}{t} \le 75{,}000$ (so exhaustive C++, Python, AND Lean 4.37.1 verification are blazingly fast!):
     - **`t = 6, k = 8, 9`:** e.g. `C(18,8,6)`, `C(19,8,6)`, `C(22,8,6)`, `C(19,9,6)`, `C(20,9,6)`, `C(21,9,6)`, `C(22,9,6)`!
     - **`t = 5, k = 7, 8`:** e.g. `C(17,7,5)`, `C(18,7,5)`, `C(21,7,5)`, `C(18,8,5)`, `C(19,8,5)`, `C(20,8,5)`, `C(21,8,5)`, `C(22,8,5)`!
     - **`t = 4, k = 6, 7, 8`:** e.g. `C(19..25, 6, 4)`, `C(20..26, 7, 4)`, `C(21..27, 8, 4)`!
     - **`t = 3, k = 5, 6, 7`:** e.g. `C(38..42, 5, 3)`, `C(48..55, 5, 3)`, `C(35..50, 6, 3)`, `C(35..50, 7, 3)`!
   - Use the exact structural mechanism discovered in `LOCAL34` (Turán/block-product/cyclic/group-orbit + fast bitmask simulated annealing / greedy-repair) to harvest **8–20+ massive strictly smaller designs** (`b_new < b_LJCR`) in `<= 6` minutes!
   - Also check if any cell cleanly beats LJCR by direct construction + post-processing pruning (separating any purely derived rows honestly if needed, prioritizing genuinely new non-derived cuts!).
3. **Zero-Shared-Code Independent Verification:**
   - Write C++17 verifier + **two independent stdlib-only Python verifiers** (`oracle_a.py` bitmasks, `oracle_b.py` tuples/`itertools.combinations`) checking exact block count, exact block size $k$, entries in $\{0,\dots,v-1\}$, and 100% coverage of EVERY $\binom{v}{t}$ $t$-subset, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`, plus adversarial block-drop & element-mutate tamper rejections!
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Prove EVERY certified `C(v, k, t) <= b` theorem cleanly with **`#print axioms` reporting ZERO axioms (`does not depend on any axioms`)**, ensuring `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` exit 0 in `< 2` minutes and `< 2 GiB` RAM!
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Delete `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL39`/`LOCAL34`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, create zip `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/covering-designs-wave2.zip`, and verify extracting it matches byte for byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/ASTRA_LOCAL39_RECEIPT.md` summarizing every beaten cell (`C(v,k,t)`, LJCR bound, new certified bound, blocks saved, total subsets checked), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms`, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.
