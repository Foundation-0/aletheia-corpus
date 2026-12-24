# Wave 2D-3 — Pure Math Strike: Erdős #1100 (Coprime Divisor-Gap Chambers) & #1095 (g(k) Valuation Carry Sieve)

You are an autonomous frontier mathematician working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
Target repository: **`Foundation-0/math0`**
Target branch: **`feat/erdos-1100-1095-chambers-carry-sieve`**
Target directory (100% disjoint from `erdos_1088/`, `erdos_317_287/`, `erdos_203/`, `erdos_1150_307/`, `erdos_142_28/`, `erdos_901_840/`): **`erdos_1100_1095/`**

## 1. Mission & Exact Starting Assets
Attack two tightly aligned number-theoretic P1 Erdős problems where our exact chamber-polytope, quotient-LP, covering-system, and p-adic valuation machinery give a unique structural edge:
1. **Erdős #1100 (open — maximum $\tau_\perp(n)$: number of consecutive coprime divisors $d_i < d_{i+1}$ of $n$ with $\gcd(d_i, d_{i+1}) = 1$, and exact values / asymptotic growth as a function of $\omega(n) = k$):**
   - Check exact live statement (`erdosproblems.com/1100`), `1337isnot1337/solved-conjectures` open PR `#1324` (`farilyaz`, first seven exact values for $k \le 7$ — verify independently and credit explicitly!), and collaborator operator **O06 (Eight-atom chamber / 35 facets)** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/COLLAB_SWEEP_1337_0THERNES.md` (lines 175–192, line 310).
   - Wield `Foundation-0/quotient-lp-bounds` + `Foundation-0/math0/projects/permutation-sums` + exact symmetry-reduced chamber-cone LP feasibility (`0` floats!).
   - Goal: (a) independently verify $k \le 7$ and attack the **next exact frontier $k = 8$** (exact value or tight proven lower + upper bounds via symmetry-reduced strict comparison normals and exact rational Farkas/LP certificates!), AND (b) derive a genuine **asymptotic / structural upper or lower theorem** on disjoint/coprime divisor adjacencies valid for all $k$!
2. **Erdős #1095 (open — Erdős–Selfridge $g(k)$: least $n > k+1$ whose prime factors of $\binom{n}{k}$ are all $> k$, growth & successive ratio $g(k+1)/g(k)$):**
   - Check exact live statement (`erdosproblems.com/1095`), Ecklund–Erdős–Selfridge / Sorenson–Webster / Tao–2024–2026 bounds, and collaborator operator **O10 (Singleton-run residue rigidity and LCM divisor obstruction)** in `COLLAB_SWEEP_1337_0THERNES.md` (lines 247–264, line 312).
   - Wield `Foundation-0/covering-min-modulus` + `Foundation-0/math0/projects/covering-min-modulus` + `Foundation-0/quotient-lp-bounds` + our exact $p$-adic Kummer carry-sieve & Newton-polygon valuation tools (`math0` open PRs in `OUR_ORGS_OPEN_PRS_INDEX.md`)!
   - Goal: prove exact **Kummer valuation-carry / LCM-divisor obstruction theorems** governing $g(k)$ and successive-ratio spikes, certify exact finite frontiers or unconditional congruence/residue-class exclusions, and clearly map the finite vs asymptotic boundary.

## 2. Scientific Bar (Laws 1–5, SOP-25, SOP-27, SOP-29)
- **Live Problem & Prior-Art Check FIRST (Law 4):** Verify exact live definitions and all published/PR prior art on `#1100` (Erdős–Hall, Simonovits, `1337#1324`) and `#1095` (Ecklund–Erdős–Selfridge, Granville–Ramare, Konyagin, Sorenson–Webster, `0thernes`). Never overclaim open asymptotic statements; tag every result honestly (`EXACT`, `OBSTRUCTION`, `OPEN_ASYMPTOTIC`).
- **SOP-25 Surprise Inversion:** If chamber symmetry breaking at $k=8$ or carry-sieve valuations reveal an unexpected sharp threshold or extremal configuration, isolate the exact algebraic mechanism in one equation and prove it!
- **Exact Arithmetic Only:** 100% exact `int` / `fractions.Fraction` / `sympy` (`0` core floats, `0` bare `assert`s). Independent zero-shared-code crosschecks + `>=18` mutation-testing kills + `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

## 3. Mandatory Artifacts & PR Publication
1. Save internal analysis artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/wave2d_1100_1095/`:
   - `SOP27_WHY_PEEL_ERDOS_1100_1095.md` (recursive Why-Peel + Future-Back Inversion + 5-Lens Neighbor Excavation `U-1..U-5`).
   - `ERDOS_1100_1095_CERT.json` (canonical exact certificate + SHA-256).
2. Clone `Foundation-0/math0` into a fresh `/tmp/erdos1100_1095_work` directory (NEVER edit existing local checkouts; clean up via `shutil.rmtree` before exiting!).
3. Create branch `feat/erdos-1100-1095-chambers-carry-sieve`, write all new code, proofs, tests, and verifiers exclusively inside `erdos_1100_1095/` (`OVERLAPPING_FILES=0` against all open PRs).
4. **Public Hygiene & `apros` Voice (STRICT):**
   - Author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to all public prose (README, proof note, PR body).
   - **ZERO** internal IDs (`LPI-*`, `SOP-*`, `STRIKE-*`, `Wave`, `O06`, `O10`, `P702`, `CS-*`, `EXP-*`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** AI vendor/model names, **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** weights, **ZERO** GPU runs, **ZERO** Lake builds, **ZERO** 3rd-party PRs.
5. Push branch and open PR against `Foundation-0/math0` `main`. Verify mergeability (`MERGEABLE`, `OVERLAPPING_FILES=0`) and report CI status.
6. Write exact 1-per-line receipt (`<=24L`) to BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2d_1100_1095_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2d_1100_1095_ext_receipt.txt`
   Include: `PR_URL`, `BRANCH`, `SHA`, `ERDOS_1100_STATUS`, `ERDOS_1095_STATUS`, `CHECKS_TOTAL`, `CROSSCHECKS`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HYGIENE=PASS`, `CI_STATUS`, `MERGEABLE`, `OVERLAPPING_FILES=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `WEIGHTS=0`, `THIRD_PARTY_PRS=0`, `SOP27_PATH`, `CERT_PATH`, `CLEANUP_OK=YES`.
