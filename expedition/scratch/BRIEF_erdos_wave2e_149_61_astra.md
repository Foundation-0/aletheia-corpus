# Wave 2E — Pure Math Strike: Erdős #149 (Strong Chromatic Index / Erdős–Nešetřil) & #61 (Erdős–Hajnal)

You are an autonomous frontier mathematician working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
Target repository: **`Foundation-0/math0`**
Target branch: **`feat/erdos-149-61-nesetril-hajnal`**
Target directory (100% disjoint from `erdos_1088/`, `erdos_317_287/`, `erdos_203/`, `erdos_1150_307/`, `erdos_142_28/`, `erdos_901_840/`, `erdos_1100_1095/`): **`erdos_149_61/`**

## 1. Mission & Exact Starting Assets
Attack the final two prioritized open/falsifiable Erdős problems from our collaborator sweep (`P2` targets `#149` and `#61`) where exact quotient-LP / matroid-completion / conflict-clique-weight machinery applies:
1. **Erdős #149 (falsifiable — Erdős–Nešetřil strong chromatic index conjecture: $\chi'_s(G) \le \frac{5}{4}\Delta^2$ for even $\Delta$, $\frac{5\Delta^2 - 2\Delta + 1}{4}$ for odd $\Delta$):**
   - Check live status (`erdosproblems.com/149`, Hurley–de Joannis de Verclos–Kang `1.772 \Delta^2`, Kostochka–Li–Ruksasakchai–Santana–Wang–Yu for $\Delta=4$, `1337isnot1337/solved-conjectures/results/erdos-nesetril`!).
   - Wield collaborator operators **O05 (Two-row matroid completion by one transposition)** and **O06** (`COLLAB_SWEEP_1337_0THERNES.md`, lines 157–192, line 314) + `Foundation-0/quotient-lp-bounds` + `Foundation-0/math0` open PRs (`OUR_ORGS_OPEN_PRS_INDEX.md`).
   - Goal: Push either (a) sharper exact reciprocal-clique-weight / fractional-chromatic LP dual certificates on the line-graph square $L(G)^2$ (especially odd-degree $\Delta$ or structured/girth/bipartite/blow-up regimes, or exact fractional vs integral gap characterization on $C_5$-blowup perturbations!), OR (b) exact finite extremal/obstruction classification for small $\Delta$ / local neighbourhood conflict graphs.
2. **Erdős #61 (open — Erdős–Hajnal conjecture: for every graph $H$, every $H$-free $n$-vertex graph has a clique or independent set of size $\ge n^{c(H)}$):**
   - Check live status (`erdosproblems.com/61`, Bucić–Nguyen–Scott–Seymour 2023–2025, `1337isnot1337/solved-conjectures/results/erdos-hajnal-lifts`!).
   - Wield collaborator operator **O05** (`COLLAB_SWEEP_1337_0THERNES.md`, line 29, line 315) + `Foundation-0/math0` + `Foundation-0/quotient-lp-bounds`.
   - Goal: Push BEYOND reduction-only lifts — attack explicit pure-block / polynomial-Rödl / VC-density / quotient-matroid-intersection exponent bounds for concrete open forbidden graphs (e.g., $C_5$-extensions, 5-vertex/6-vertex open cases, or sharp finite Ramsey/quotient-lift exponent improvements!) with 100% honest scope.

## 2. Scientific Bar (Laws 1–5, SOP-25, SOP-27, SOP-29)
- **Live Problem & Prior-Art Check FIRST (Law 4):** Verify exact live statements, `1337isnot1337/solved-conjectures` results (`erdos-nesetril`, `erdos-hajnal-lifts`), and 2024–2026 literature BEFORE claiming novelty. Credit all prior art explicitly and keep open scope 100% honest.
- **SOP-25 Surprise Inversion:** If fractional-LP bounds on $L(G)^2$ or quotient-lift exponents hit a sharp barrier, isolate the exact algebraic obstruction in one equation and certify it.
- **Exact Arithmetic Only:** 100% exact `int` / `fractions.Fraction` / `sympy` (`0` core floats, `0` bare `assert`s). Independent zero-shared-code crosschecks + `>=18` mutation-testing kills + `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

## 3. Mandatory Artifacts & PR Publication
1. Save internal analysis artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/wave2e_149_61/`:
   - `SOP27_WHY_PEEL_ERDOS_149_61.md` (recursive Why-Peel + Future-Back Inversion + 5-Lens Neighbor Excavation `U-1..U-5`).
   - `ERDOS_149_61_CERT.json` (canonical exact certificate + SHA-256).
2. Clone `Foundation-0/math0` into a fresh `/tmp/erdos149_61_work` directory (NEVER edit existing local checkouts; clean up via `shutil.rmtree` before exiting!).
3. Create branch `feat/erdos-149-61-nesetril-hajnal`, write all new code, proofs, tests, and verifiers exclusively inside `erdos_149_61/` (`OVERLAPPING_FILES=0` against all open PRs).
4. **Public Hygiene & `apros` Voice (STRICT):**
   - Author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to all public prose (README, proof note, PR body).
   - **ZERO** internal IDs (`LPI-*`, `SOP-*`, `STRIKE-*`, `Wave`, `O05`, `O06`, `P702`, `CS-*`, `EXP-*`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** AI vendor/model names, **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** weights, **ZERO** GPU runs, **ZERO** Lake builds, **ZERO** 3rd-party PRs.
5. Push branch and open PR against `Foundation-0/math0` `main`. Verify mergeability (`MERGEABLE`, `OVERLAPPING_FILES=0`) and report CI status.
6. Write exact 1-per-line receipt (`<=24L`) to BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2e_149_61_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2e_149_61_ext_receipt.txt`
   Include: `PR_URL`, `BRANCH`, `SHA`, `ERDOS_149_STATUS`, `ERDOS_61_STATUS`, `CHECKS_TOTAL`, `CROSSCHECKS`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HYGIENE=PASS`, `CI_STATUS`, `MERGEABLE`, `OVERLAPPING_FILES=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `WEIGHTS=0`, `THIRD_PARTY_PRS=0`, `SOP27_PATH`, `CERT_PATH`, `CLEANUP_OK=YES`.
