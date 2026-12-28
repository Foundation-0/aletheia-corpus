# Wave-9 Local Frontier Strike #31 — Fast Structured & Rectangular MatMul Additive-Complexity & Rank Records (Wave-2) + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Smash Additional Published Bilinear Circuit Additive-Complexity / Rank Records Outside `local6`, `local13`, & `local24`!

Three prior strikes ALREADY certified bilinear circuit records:
- `local6`: 4-point XOR convolution exact division-free minimum `8 products / 19 additions` over $\mathbb{Z}$ and $\mathbb{F}_2$.
- `local13`: $4 \times 4$ skew-symmetric integer matrix multiplication in **`22 products / 54 additions / 140 ternary nonzeros`** (beating Khoruzhii–Gelß–Pokutta `>=65` and Arab `>=59`).
- `local24`: full $3 \times 3$ symmetric matrix multiplication over $\mathbb{F}_3$ in **`14 products / 47 additions / 119 nonzeros`** (saving 4 additions over Khoruzhii–Gelß–Pokutta `51-52` and Reed `51`, with exhaustive optimality across 234 basis transforms!).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/ASTRA_LOCAL24_RECEIPT.md` and `local13_fast_matmul_records/ASTRA_LOCAL13_RECEIPT.md` first so you have **ZERO overlap**!

Your mission: Fetch the latest live published tables (`Khoruzhii–Gelß–Pokutta arXiv:2511.10786`, `Reed zenodo.25469924`, `Moosbauer–Poole`, `Kauers–Moosbauer`, `Fawzi et al. AlphaTensor`, `Novikov et al. AlphaEvolve`, `Smirnov`, `Sedoglavic` fast-matmul catalogue `https://github.com/sedoglavic/fastMatMul` or `https://fmm.univ-lille.fr/`) and discover **one or more NEW exact-certified circuit records** (strictly beating BOTH rank OR additive complexity at best known rank!) across high-yield targets:
1. **Structured $n \times n$ matrix multiplication over $\mathbb{Z}$, $\mathbb{F}_2$, or $\mathbb{F}_3$:**
   - Full $3 \times 3$ **symmetric** matmul over $\mathbb{Z}$ or $\mathbb{F}_2$ (beat best published rank/additions!),
   - $4 \times 4$ **skew-symmetric** matmul over $\mathbb{F}_2$ or $\mathbb{F}_3$ (check if fewer products `<22` or far fewer additions `<54` exist!),
   - $5 \times 5$ **skew-symmetric** matmul (beat best known rank or additive count!),
   - $3 \times 3$ or $4 \times 4$ **upper-triangular** / **symmetric-by-general** / **Lie commutator $[A, B] = AB - BA$** / **Jordan product $AB + BA$** over $\mathbb{Z}$, $\mathbb{F}_2$, or $\mathbb{F}_3$!
2. **Classic rectangular / square MatMul additive-complexity records (at known minimum rank!):**
   - $\langle 3, 3, 3 \rangle$ (rank 23 over $\mathbb{Z}$ or $\mathbb{F}_2$: beat best known additive count in Sedoglavic / Mårtensson–Wagner / `arXiv:2511.10786` via CSE + basis-change optimization in C++17!),
   - $\langle 2, 3, 3 \rangle$ (rank 15), $\langle 2, 3, 4 \rangle$ (rank 20), $\langle 2, 4, 4 \rangle$ (rank 26), $\langle 3, 3, 4 \rangle$ (rank 29), $\langle 3, 4, 4 \rangle$ (rank 38) — check exact live additive-count records in Sedoglavic's catalogue and Mårtensson–Wagner / Reed / Khoruzhii–Gelß–Pokutta!

**Honesty & Priority Rule (Law 4):**
- Verify EVERY candidate against ALL published catalogues (`fmm.univ-lille.fr`, `arXiv:2511.10786`, `zenodo.25469924`, `Mårtensson–Wagner`, `Kauers–Moosbauer`, `Moosbauer–Poole`, `AlphaTensor`, `AlphaEvolve`) fetched fresh on `2026-12-27`. Document exact citations and comparison numbers in `deliverable/sources.json`. State scope honestly.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove the exact bilinear identity (every tensor coordinate matches!), exact product count, exact addition count, and exact nonzero count in `Init`-only Lean 4.37.1 (target ZERO axioms or standard axioms only; print `#print axioms`).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) exact tensor-coordinate & straight-line-program (SLP) verifier + 2 independent Python verifiers across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with exhaustive/symbolic verification + comprehensive coefficient/gate tamper rejection tests!
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2`.
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (algebraic basis-change / CSE mechanism explaining why the additive count collapsed).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/ASTRA_LOCAL31_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, baselines, Lean theorem count & axioms, oracle/tamper checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
