# Pure Mathematics & Init-Only Lean 4.37.1 True-`N2` Frontier Attack

Attack a **GENUINELY OPEN (`N2` verified!)** pure-mathematics problem that has NOT already been solved in public math-conjecture repositories, aiming for an authentic, publishable mathematical breakthrough certified in `Init`-only Lean 4.37.1 (`[propext, Quot.sound]` only, zero Mathlib, zero `sorry`, zero `Classical.choice`, `leanchecker --fresh` RC=0).

## Step 0 — Mandatory Global GitHub `N0` Check (First 3 Minutes!)
Before investing deep proof effort in Target 1, run full-text `gh search code` / `gh search issues` across GitHub — specifically checking `Caleshu/math-conjectures`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`, `the-omega-institute/trureturing`, `1337isnot1337/solved-conjectures`, and `google-deepmind/formal-conjectures` — for:
- `arXiv:2612.15484` / `strong chromatic index` / `Ore-degree` / `theta(G)` / `formal-conjectures#12716` (`#12717`)
- `arXiv:2612.38967` / `rainbow independent` / `f_{D(k)}` / `formal-conjectures#12710` (`#12711`)

Record every hit honestly in `work/N0_check.md`.

## Target 1 (ONLY IF `N0` CONFIRMS GENUINELY UNSOLVED EVERYWHERE ON GITHUB!)
- **Bipartite Ore-Degree Strong Chromatic Index (`arXiv:2612.15484` Conjecture 1.1 · `formal-conjectures#12716/#12717`):**
  - Raw paper already on disk: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/raw/arxiv_2612.15484.txt` and PR `#12717` Lean diff in `raw/finalists_exact_diffs.txt`.
  - **Conjecture 1.1:** For every finite simple bipartite graph `G`, `χ'_s(G) ≤ floor(θ(G)^2 / 4)`, where `θ(G) = max_{uv ∈ E(G)} (d_G(u) + d_G(v))`.
  - Known in `arXiv:2612.15484`: proved for `θ ≤ 6`, fractional version, asymptotic version, and `S_{1,1,3}`-free bipartite graphs. **First open case: `θ(G) = 7` (`χ'_s(G) ≤ 12`), plus general `θ`!**
  - **Attack:**
    1. Read `raw/arxiv_2612.15484.txt` in full to understand the exact bottleneck that stopped the authors at `θ = 6` (their column-method / Kempe / discharging / reducible-configuration wall).
    2. First run a fast adversarial exact search (Python/SAT/backtracking) for a counterexample bipartite graph with `θ = 7` and `χ'_s(G) ≥ 13` (especially around asymmetric degree splits `(3,4)`, `(2,5)`, blown-up `C_6`/`K_{3,4}` minus edges, etc.).
    3. If no counterexample exists, aim to **PROVE `θ(G) = 7 => χ'_s(G) ≤ 12` unconditionally** (and test if the new reducible configuration / Kempe / Hall-list / discharging mechanism generalizes to `θ = 8` (`≤ 16`) or ALL `θ`!).
    4. Certify the theorem (either the explicit `θ = 7` counterexample OR the unconditional proof of `θ = 7` / general `θ`, plus the exact sharpness `K_{⌊θ/2⌋,⌈θ/2⌉}`) in `Init`-only Lean 4.37.1!

## Target 2 (AUTOMATIC PIVOT IF TARGET 1 IS ALREADY SOLVED ON GITHUB OR HITS AN INTRACTABLE WALL)
- **Exact Bilinear Tensor Rank Lower Bounds — Beating Bläser's 2003 World Record `R_{F_2}(⟨3,3,3⟩) ≥ 19` (Goal: `R_{F_2}(⟨3,3,3⟩) ≥ 20` or Sharp New Rank Obstruction for `⟨3,3,3⟩` / `⟨2,4,5⟩`!):**
  - **Context:** Over `F_2`, the 3×3 matrix multiplication tensor `⟨3,3,3⟩` has known upper bound `23` (Laderman / F2 schemes) and known unconditional lower bound `19` (Bläser 2003, `5n²/2 - 3n` / substitution method). Over `Q` / `C`, Landsberg (2006) proved `19` using border rank / Young flattenings. **Improving `R_{F_2}(⟨3,3,3⟩) ≥ 20` (or proving `R_{Z}(⟨2,4,5⟩) ≥ 33`, separating integer/ternary rank from `R_Q(⟨2,4,5⟩) = 32`!) is a genuine 20+ year open complexity-theory barrier!**
  - You already have proven exact machinery in our workspace (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/` and `fmm_rigidity_lean/`).
  - **Attack:**
    1. Analyze why Bläser's substitution + sandwiching method gets stuck at `19` for `⟨3,3,3⟩` over `F_2` (exact deficit: after fixing 5/6/7/8 rank-1 terms via Alder-Strassen / Bläser slice projection, what residual tensor remains?).
    2. Test via exact Python/GF(2)/SAT invariants whether a sharper slice-rank / 3-plane rank-deficit / mod-2 Koszul / quadratic-form / bilinear-pairing invariant pushes `R_{F_2}(⟨3,3,3⟩)` from `19` to **`20`** unconditionally (or yields a sharp new unconditional lower bound / classification theorem on `⟨3,3,3⟩` or `⟨2,4,5⟩`!).
    3. Never overclaim! Report exact proven theorems vs exact residual obstructions honestly, and formalize every unconditionally proved theorem in `Init`-only Lean 4.37.1!

## Strict Standards & Workspace Hygiene
- Working & output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/` (`work/` for scripts/checks, `deliverable/` for the clean `Init`-only Lean 4.37.1 package).
- **Lean 4.37.1 `Init`-only ONLY:** `"packages": []`, `leanprover/lean4:v4.37.1`, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `Classical.choice`.
- **Lean Pool Guard (IMPORTANT: INCLUDE `--exec` BEFORE `--pool lean`!):**
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 -- <cmd>`
  Run `lake build --wfail`, `lake env lean AxiomAudit.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` as separate synchronous commands (both on `deliverable/` and on a clean isolated copy `work/isolated_check/`, then remove `work/isolated_check/` and `deliverable/.lake/`).
- **Prose & Checksums:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `deliverable/README.md`; pass `verify_apros_gate.py --dupes --strict deliverable/README.md` with `0/0`; generate & verify `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100%).
- **Final Report:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/OPUS56_N2_FRONTIER_REPORT.md` (<= 55 lines) with honest `STATUS` (`COMPLETE` or `INCOMPLETE` + exact resume steps), full `N0` GitHub search log, exact mathematical breakthrough (or exact obstruction), Lean counts/axioms/`leanchecker --fresh` RC, and independent Python verification.
