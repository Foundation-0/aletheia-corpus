# Astra Build 3 (`DISCOVERY_FRAMEWORK`): Bayt al-Hikma PAL Physical-Line Fix, Hist0ria Scholarly Merge (#1/#3/#4) & First 3 Executable Dead-Branch-to-Silicon Benchmarks

VALUE_GATE_CATEGORY: DISCOVERY_FRAMEWORK
TANGIBLE_DELIVERABLE: One condensed PR on Foundation-0/bayt-al-hikma fixing the 1,413-record PAL physical-newline reader (10,591/10,591 clean), scholarly corrections + CI + clean merge of PRs #1/#3/#4 onto Foundation-0/hist0ria main, and one condensed PR on Foundation-0/hist0ria executing the first 3 Dead-Branch-to-Silicon benchmarks (D'Ocagne-Massau PGL(3) Nomography, Svoboda-Valach 8-bit RNS GEMM, and Jyestadeva Antya-samskara / Al-Farisi Optical Caustics) under strict win-or-obstruction kill-gates.
WHY_FRONTIER_ULTRA: Extracting exact mathematical mechanisms from forgotten historical lineages (projective nomography, carry-free residue arithmetic, Kerala remainder series, and medieval optical caustics) and pitting them head-to-head against modern numerical baselines on equal hardware/cache budgets — while honestly proving exact obstructions where historical methods lose — requires frontier mathematical synthesis and rigorous microarchitectural benchmarking.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero unverified historical romanticism; fixes a real 1,413-record dataset bug, lands 8-day-unmerged peer-audited historical work with exact scholarly corrections, and tests 3 dead-branch computational mechanisms against modern baselines with hard kill-gates.

## Context & Hard Resource / Hygiene Rules
- **Target Repos:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma` (`Foundation-0/bayt-al-hikma`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria` (`Foundation-0/hist0ria`)
  - Read-only local dataset reference (NEVER commit data files!): `[REDACTED_SECRET:unix_home_path]/hf-datasets/islamic-scientific-heritage-text/` (and `-meta/` if present).
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), RAM `< 1.5 GiB`, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`, zero `__pycache__`, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`), natural prose on PRs/READMEs/docs.
- **Reference Context:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_F9_RUT_BREAKOUT_HISTORIA_DEC12.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_SWARM_RUT_HISTORIA_DEC12.md` for exact scholarly citations, counts, and historical targets.

## Part 1 — `Foundation-0/bayt-al-hikma`: Cure the `1,413`-Record PAL Physical-Line Bug (ONE Condensed PR)
1. Create a clean branch directly off `origin/main` (e.g. `fix/pal-physical-line-reader` — do NOT base on `feat/horology-exact-operators`!).
2. Locate the PAL record reader/parser and fix line splitting to use physical `\n` (not Python `str.splitlines()`, which splits on Unicode `U+2028`/`U+2029`/`\x85` inside Arabic/historical text and caused `1,413` false parse failures).
3. Verify against the local read-only PAL dataset that **all `10,591 / 10,591` records** parse cleanly with `0` false failures (and compare before vs after count directly!).
4. Add fast, self-contained synthetic regression tests (covering `U+2028`, `U+2029`, `\x85`, `\r\n`, and genuinely malformed records so GitHub Actions CI passes with zero external dataset files). Run 3-mode isolated tests (`-I -B`, `-I -O -B`, `-I -B -W error`), verify `audit-check --safety-scan PASS`, push, and open **ONE condensed PR** on `Foundation-0/bayt-al-hikma`.

## Part 2 — `Foundation-0/hist0ria`: Scholarly Corrections, CI & Merge `#1 -> #3 -> #4` onto `main`
1. Inspect `Foundation-0/hist0ria` open PRs `#1`, `#3`, `#4` (remote branches `origin/excavation/jing-fang-table`, `origin/excavation/other-houses-and-transformed-fits`, `origin/excavation/polygon-wall`) and verify why `main` currently holds only the initial commit.
2. Replay all 4 historical certificates byte-for-byte and fold in the exact scholarly & mathematical corrections discovered in direct verification:
   - **Jing Fang / *Hou Hanshu*:** Cite the printed commentary (image 113) that already proposes both headline Jing Fang repairs; document Step 44 challenging two agreeing columns; verify and document the exact **4-way minimum-cost reconstruction tie** (do NOT claim a unique reconstruction!).
   - **Aryabhata Sine Table:** Correct the continuous-divisor miss count (**`11`** misses vs reported `14`) and include **Hayashi's (1997)** exact rounded-difference + single-adjustment reconstruction reproducing **`24/24`** entries, explicitly marking historical authorship as **unresolved**.
3. Add a clean GitHub Actions CI workflow (check `gh api repos/Foundation-0/hist0ria/code-scanning/default-setup --jq .state 2>/dev/null` first so we never duplicate a configured CodeQL setup!).
4. Land these corrections cleanly and merge PRs `#1 -> #3 -> #4` onto `Foundation-0/hist0ria` `main` (we have `ahrazzle` org-owner auth; if branch rules require a PR for the consolidation/CI patch, open and cleanly merge after CI passes so `main` actually contains the verified historical corpus!).

## Part 3 — `Foundation-0/hist0ria`: First 3 Executable "Dead-Branch-to-Silicon" Benchmarks (ONE Condensed PR)
Strict scientific discipline: **keep/promote a historical mechanism ONLY for a matched modern win OR an exact proven obstruction — zero numerology, zero hand-waving!** Every benchmark must use exact-$\mathbb{Q}$/exact-int reference oracles, equal hardware/memory budgets, 3-mode isolated CPU execution (`-I -B`, `-I -O -B`, `-I -B -W error`), and `< 60s` total runtime:
1. **Benchmark 1 — D'Ocagne–Massau `PGL(3)` Projective Nomography (1899):**
   - Compare exact rank-3 Soreau/Massau determinant projective nomograms (`det [f_1(u), g_1(u), h_1(u); f_2(v), g_2(v), h_2(v); f_3(w), g_3(w), h_3(w)] = 0`) against modern 2D LUT + bilinear/bicubic splines at **equal L1-cache byte budget** (e.g. `4 KiB` / `16 KiB` / `32 KiB`) on canonical 3-variable nonlinear laws (including a genuine rank-3 nomographic law AND a non-nomographic rank-`>3` control exposing the exact Gronwall/Massau obstruction!).
   - Kill-gate: **`>= 5x` lower max-abs error at matched bytes OR `>= 2x` CPU throughput at matched error** on rank-3 laws, PLUS exact rank obstruction witness on non-nomographic control.
2. **Benchmark 2 — Svoboda–Valach Carry-Free 8-Bit Residue Number System (1955 Prague SAPO):**
   - Implement exact-integer matrix multiplication / inner products over pairwise-coprime 8-bit moduli (using NumPy vectorized `uint8`/`uint16`/`uint32` or clean C11 with `-O3` if portable) with exact Mixed-Radix / CRT reconstruction and exact dynamic-range overflow certificates, benchmarked head-to-head against exact Python `int` / `fractions.Fraction` / multi-limb exact `int64` reference oracles.
   - Kill-gate: **`0`-ULP exact agreement** AND **`>= 4x` exact-integer throughput** at large bit-widths (e.g. `64-128+` bit exact dot products/GEMM), OR honestly measure and characterize the exact CRT reconstruction crossover/bottleneck!
3. **Benchmark 3 — Jyestadeva *Antya-samskara* Remainder Acceleration (1530) & Al-Farisi Optical Caustics (1309):**
   - **3a (Kerala *Antya-samskara*):** Compare `K=3` Gregory-Leibniz / Madhava series + exact rational 3rd-order *antya-samskara* remainder correction against `K=6` (and higher) raw truncated series and matched-FLOP Padé/Chebyshev baselines in exact-$\mathbb{Q}$ and float64 (`atan` / `pi` / arctan-kernel evaluation).
   - **3b (Al-Farisi 1309 Optical Caustics):** Compare a caustic-envelope adaptive angular parameterization (derived from Al-Farisi's dual internal-reflection turning-point geometry) against uniform angular quadrature under `±5%` refractive-index / ray perturbation jitter (kill-gate: **`>= 15%` MSE reduction** at equal sample budget, or exact failure diagnosis!).

## Shipping & Deliverable
- Ensure:
  1. `Foundation-0/bayt-al-hikma` has ONE clean PR fixing the PAL physical-line parser (`10,591/10,591` verified).
  2. `Foundation-0/hist0ria` `main` cleanly integrates PRs `#1 -> #3 -> #4` + scholarly corrections + CI.
  3. `Foundation-0/hist0ria` has ONE clean PR containing the 3 executable Dead-Branch-to-Silicon benchmarks, exact oracles, tests, and an honest win-vs-obstruction summary table.
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on both repos (`PASS`).
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B3_HISTORIA_BAYT_SILICON_DEC12.md` with: all PR/merge URLs & SHAs, PAL `10,591/10,591` before/after counts, `hist0ria` scholarly verification receipt, and exact benchmark numbers + WIN/OBSTRUCTION verdict for all 3 Dead-Branch-to-Silicon benchmarks.
