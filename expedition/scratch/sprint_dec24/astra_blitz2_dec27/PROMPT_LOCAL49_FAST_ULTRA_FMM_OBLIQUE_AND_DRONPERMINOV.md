# Task: Cross-Pollinate `heht24-cyber/fmm-oblique-records` + `dronperminov/fastmatrixmultiplication` with Our Bilinear MatMul & Lifting Obstructions (`LOCAL49_FAST_ULTRA`)

You are a frontier algebraic-complexity, C++17 search, and Lean 4.37.1 verification architect running on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!) in **FAST ULTRA** blitz mode.

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/`
- Clean shippable tree at `.../local49_fast_ultra_fmm_oblique_cross/deliverable/`
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **READ-ONLY on existing local studies:** You MAY inspect our already-verified MatMul study at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/deliverable/` and `CLOUD26_HIDDEN_ASSUMPTIONS_4WALLS_OUT.md` (NEVER modify them!).
- **Lean 4.37.1:** `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`.
- **External Writing (`apros`):** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` on ALL markdown files inside `deliverable/` (zero internal IDs like `LOCAL49`/`LOCAL44`/`CLOUD26`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes, zero lowercase internal workspace slugs!). Run `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings).

## Mission & Concrete Deliverables
1. **Full Portal Excavation (SOP-9 & SOP-10):**
   - Shallow-clone (into a temp subdir inside your workspace, then clean before sealing `deliverable/`) or inspect via `gh`/git:
     - `https://github.com/heht24-cyber/fmm-oblique-records` (all branches, open PRs, oblique-rank/bilinear records, verification format, author's other public repos)
     - `https://github.com/dronperminov/fastmatrixmultiplication` (all branches, open PRs, flip-graph / scheme formats, addition-reduction / rank records, author's other public repos)
   - Document exact schema, current best records across small rectangular/square/symmetric shapes over $\mathbb{Z}$, $\mathbb{F}_2$, $\mathbb{Z}[1/2]$, and $\mathbb{Q}$, and identify any subtle gaps, verification bugs, or beat-opportunities!
2. **Exact Cross-Pollination & Flip-Graph / Oblique-Rank Attack (C++17 `-O3 -Wall -Wextra -Werror`):**
   - Strip labels (Stage A -> B) to compare **oblique matrix multiplication / flip-graph / mod-2-to-$\mathbb{Z}$ lifting** against our verified circuits (`LOCAL44`: `3x3` 23/55, `4x4` $\mathbb{Z}$ 49/155, `4x4` $\mathbb{F}_2$ 47/177 & 47/166, symmetric `4x4` 32/152 & 32/121 & 30/186, `2x4x4` 26/81, `3x4x4` 38/122) and our exact mod-4 lifting obstruction (`CLOUD26`).
   - Run a high-speed C++17 flip-graph + CSE/addition-reduction + Hensel/Chinese-Remainder lift search over the **best starting schemes from BOTH peer repos AND our own circuits**:
     - Target **NEW exact verified record improvements**: lower multiplicative rank OR strictly fewer additions/XORs OR smaller coefficient height / integer lifts on square (`3x3`, `4x4`), rectangular (`2x3x3`, `2x3x4`, `2x4x4`, `3x3x4`, `3x4x4`, `3x4x5`, `4x4x5`, `4x4x4` symmetric/skew-symmetric), or oblique shapes!
     - Test whether **oblique schemes** from `fmm-oblique-records` evade the AlphaTensor mod-4 lifting obstruction (or prove an exact generalized obstruction theorem if they also fail!).
3. **Exact Independent Verification & Lean 4.37.1 Formalization (`import Init` Only):**
   - Verify EVERY discovered or improved circuit with zero-shared-code exact integer / $\mathbb{F}_2$ / rational checkers + negative tamper tests (corrupting any factor/addition/sign must fail!).
   - Formalize and verify in Lean 4.37.1 (`lake build --wfail` + `leanchecker --fresh`): exact bilinear tensor identity theorems for every top improved/discovered scheme AND any new lifting/oblique-rank obstruction theorem!
4. **Peer Contribution Readiness (`SOP-23`):**
   - If ANY scheme strictly beats a recorded entry in `heht24-cyber/fmm-oblique-records` or `dronperminov/fastmatrixmultiplication` (or fixes a bug/missing cert), package an exact format-matched candidate patch/entry inside `deliverable/peer_contributions/` (DO NOT open 3rd-party PRs yet — stage cleanly for PI approval!).

## Packaging & Receipt
- Self-contained `deliverable/` with `README.md`, `PORTAL_EXCAVATION.md`, `MATHEMATICS.md`, `src/`, `lean/`, `tests/`, `results/`, `peer_contributions/` (if any beats found), `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero temp clones/junk/`__pycache__`).
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/ASTRA_LOCAL49_FAST_ULTRA_RECEIPT.md`
  highlighting every peer finding, every exact verified beat/improvement (with before vs after numbers!), Lean theorem count + `--fresh` status, `SHA256SUMS` count + digest, and strict `apros` gate status.
