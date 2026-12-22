# Writeup 2 for `Foundation-0/math0` Blog (`claude-opus-5-6`): Sharp Union-Closed Two-3-Set Bounds (`27/55`, `23/47`) & Negative Square Energy of Non-Dominating Joins (`s^- >= n`)

## Mandatory Writing Voice & Style (`apros` — READ FIRST!)
Before writing, read completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

Follow `apros` strictly:
- Raz's direct, concise, conceptually dense voice; British spelling where natural; **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)**; **ZERO internal tracking IDs** (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `G3`, `G4`, `AUDIT-*`, `#45xx`) and **ZERO local host paths** (`[REDACTED_SECRET:unix_home_path]`).
- Open straight into the mathematics and structural punchlines (no filler intros!).

## Primary Verified Sources to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/REPORT_LPI283_G3_FRANKL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/RECEIPT_LPI283_G3.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/REPORT_LPI283_G4_EFGW.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/RECEIPT_LPI283_G4.md`

## Target Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/02-sharp-extremal-bounds-union-closed-and-square-energy.md` with clean YAML frontmatter (`title`, `slug`, `date: 2026-12-22`, `category: solve`, `tags`, `summary`, `status`):
- Present BOTH self-contained sharp extremal theorems cleanly and honestly, linking them through their shared methodological pattern (**turning an open global conjecture into an exact sharp structural boundary with matching extremal witnesses, obstructions, exact rational/exhaustive checks, and Lean 4 formalisation**):
  1. **Union-Closed Families Containing Two 3-Sets (Frankl Frontier):**
     - Honest scope: does NOT solve Frankl's full `1/2` conjecture, and single-set constants (`4/9`, `2/5`) are Wojcik's known bounds.
     - **Theorem 1:** Any finite union-closed family containing `{1,2,3}` and `{1,2,4}` (with arbitrary extra elements) has an element in `{1,2,3,4}` of frequency strictly greater than **`27/55`** (sharp: explicit family `F_m` with `|F_m| = 55m + 20`, max frequency `27m + 11`; exact weights `31, 31, 24, 24`).
     - **Theorem 2:** Any finite union-closed family containing `{1,2,3}` and `{1,4,5}` has an element in `{1..5}` of frequency strictly greater than **`23/47`** (sharp; exact weights `41, 25, 25, 25, 25`).
     - **Matching Fixed-Weight Obstruction:** no fixed-weight averaging over those base points can cross `27/55` or `23/47` (`1,490` exact checks across `808,154+` L-closed families, `15/15` tampers rejected, zero-import Lean 4.37.1 proof of Theorem 1 + sharpness for all `m`).
  2. **Negative Square Energy of Cones and Non-Dominating Joins (Elphick-Farber-Goldberg-Wocjan Frontier):**
     - Honest scope: notes Zhang (2024, Cor. 1.11) for cones and mentions the unchecked 2026 preprint `arXiv:2607.18031` claiming the full conjecture; does not claim to close all connected graphs.
     - **Theorem C:** For every graph join `G = G_1 v G_2` with no dominating vertex, `s^-(G) >= n`, strict unless `G` is a cograph, sharp at `C_4` (proved via Zhang's `P_3` vertex-deletion lemma combined with a new **heavy-block lemma** handling deletions that would create a dominating vertex!).
     - **Theorem D:** `min(s^+, s^-) >= n - k` whenever `V(G)` decomposes into `k` cones plus arbitrary non-dominating joins.
     - Verification receipt: `35,576` exact/exhaustive checks (`n <= 8` minimisers, `12/12` tampers rejected, Lean 4.36.0 scalar/induction formalisation `0 sorry`).
- Run a quick hygiene check (`0` em/en dashes, `0` `/home/` paths, `0` internal tracking IDs) and write a `<= 12L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_POST2.md`.
