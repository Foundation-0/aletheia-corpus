# Wave-6 Local Frontier Strike #24: Structured & General Fast Matrix Multiplication Exact Rank / Additive-Complexity World Records (Symmetric, Commutator, Jordan, or Small Rectangular Tensors over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{Z}$) + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` for high-speed C++17 flip-graph / SAT / modular-lifting / CSE circuit optimization + exhaustive exact tensor verification.
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only standard Lean axioms or empty `[]`).

## Mission (Building Directly on Our `4x4` Skew-Symmetric `22p / 54a` & `4-Point XOR Conv 8p / 19a` Breakthroughs!)
We ALREADY sealed and shipped:
- `4-point XOR convolution`: exact division-free minimum `8 products / 19 additions` over $\mathbb{Z}$ and $\mathbb{F}_2$.
- `4x4 skew-symmetric integer matrix multiplication`: `22 products / 54 additions` (`140` ternary nonzeros, beating Khoruzhii-Gelß-Pokutta `>= 65` and Arab Appendix F `>= 59`).

**Now target a BRAND-NEW exact rank OR additive-complexity world record over $\mathbb{Z}$, $\mathbb{F}_2$, or $\mathbb{F}_3$ (check Sedoglavic's `https://fmm.univ-lille.fr/`, Khoruzhii-Gelß-Pokutta `arXiv:2511.10786`, Kauers-Moosbauer, Arab, and AlphaTensor/AlphaEvolve live literature first!):**
1. **Structured Bilinear Matrix Operators (Very High Probability of Exact Rank Drop OR Sharp Additive Record!):**
   - **`5x5` skew-symmetric matrix multiplication** over $\mathbb{F}_2$ / $\mathbb{Z}$ (beat published rank or additive complexity!), OR
   - **`3x3` or `4x4` symmetric matrix multiplication** ($A^T=A, B^T=B$, computing full product $AB$ or symmetric part $AB + BA$!), OR
   - **Matrix commutator `[A, B] = AB - BA`** (`3x3` or `4x4` over $\mathbb{Z}$ / $\mathbb{F}_2$!), OR
   - **Upper-triangular / Toeplitz / Hankel / `2x2` or `3x3` complex or quaternion matrix multiplication** (exact rank or optimal-rank division-free integer additive complexity!), OR
2. **Small General Rectangular/Square Tensors (`<3,3,3>`, `<2,3,3>`, `<3,3,4>`, `<2,4,4>`, `<3,4,4>`, `<4,4,4>` over $\mathbb{F}_2$, $\mathbb{F}_3$, or $\mathbb{Z}$):**
   - Strict rank drop (e.g., `<3,3,4>` `< 29`, `<3,4,4>` `< 38`, `<3,3,5>` `< 36`, `<2,4,5>` `< 33`) OR strict verified additive-complexity / nonzero-count record at optimal rank (e.g., Laderman `<3,3,3>` rank-23 over $\mathbb{Z}$ with strictly fewer total additions/nonzeros than the best published division-free ternary circuit, with honest comparison table!).

## Verification & Deliverable Standards
- Verify ALL bilinear tensor coordinates exhaustively over the exact ring ($\mathbb{Z}$, $\mathbb{F}_2$, or $\mathbb{F}_3$ — ZERO floating-point approximation!) plus `10,000` random integer/field pairs and single-entry tamper rejection.
- Dual independent zero-shared-code stdlib-only Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero float literals).
- `Init`-only Lean 4.37.1 formalization proving exact well-formedness, product count, addition count, coefficient height/support, and full bilinear tensor identity (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>` exit 0, standard axioms only!).
- Package cleanly inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/deliverable/`
  with `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, Python oracles, C++ engine, circuit/factor files, and `SHA256SUMS` (remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` BEFORE running `sha256sum`, verify `sha256sum -c SHA256SUMS`).
- Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/ASTRA_LOCAL24_RECEIPT.md`.
