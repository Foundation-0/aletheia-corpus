# Blitz Wave-2 Local Astra #13: Fast Matrix Multiplication & Structured Bilinear Rank World Records (Flip-Graph C++ + Axiom-Free Lean 4.37.1)

You are an elite algebraic complexity and fast matrix multiplication researcher executing a high-impact **LOCAL** breakthrough strike. Deliver a PR-ready, independently verified, axiom-free Lean 4.37.1 + compiled C++ (`-O3`) exact breakthrough package on disk.

## Target Directory
Write all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/` with a clean, self-contained PR deliverable under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/deliverable/`
(Target org PR repo/path: `Foundation-0/math0`, `studies/fast-matmul-flip-graph-records/`).

## CRITICAL HOST SAFETY (READ FIRST — MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch GPU or launch PyTorch.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay consumes 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>`
  and ONLY after `lake build --wfail` succeeds on an `import Init`-only package (ZERO Mathlib!).
- Do NOT leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files inside `deliverable/`! Run `lake build` and `leanchecker` in a temporary copy (e.g. `/tmp/local13_lean_check/`) or remove `.lake/` cleanly BEFORE computing `SHA256SUMS`.

## Target Frontiers (Pick the Highest-Yield Exact World Record!)
We already hold a verified 34-product / 90-addition ternary integer $\langle 4, 4, 4 \rangle$-like / rectangular or $\langle 3, 4, 4 \rangle$ scheme in sibling work; now push strictly past known published tables (Sedoglavic's table, Kauers–Moosbauer, Moosbauer–Poole 2025–2026, AlphaEvolve 2025, Fawzi et al. AlphaTensor) on ONE OR MORE of:
1. **Frontier A — Exact Bilinear Rank Record (Characteristic 0 over $\mathbb{Z}$, $\mathbb{Z}[\frac{1}{2}]$, $\mathbb{Z}[i]$, or $\mathbb{F}_2$ / $\mathbb{F}_3$):**
   - Build a fast bit-packed compiled C++17 (`g++ -O3 -march=native`) **flip-graph + plus-transition + reduction + Hensel/exact-integer lifting engine** (following Kauers–Moosbauer / Arai–Ichikawa–Hukushima / Moosbauer–Poole) searching compact high-value rectangular or square matrix-multiplication tensors:
     * Candidates where live tables still have gaps or integer/dyadic lift gaps: $\langle 2, 4, 5 \rangle$ (best known $\mathbb{Z}$ vs $\mathbb{F}_2$), $\langle 3, 3, 4 \rangle$ (rank 29), $\langle 3, 3, 5 \rangle$ (rank 36), $\langle 3, 4, 4 \rangle$ (rank 38), $\langle 3, 4, 5 \rangle$ (rank 47), $\langle 4, 4, 4 \rangle$ (rank 47 over $\mathbb{F}_2$, 48 over $\mathbb{Z}[i]$, 49 over $\mathbb{Z}$), $\langle 4, 4, 5 \rangle$ (rank 60/61), $\langle 3, 5, 5 \rangle$ (rank 58), $\langle 2, 5, 6 \rangle$, $\langle 3, 3, 6 \rangle$ (rank 40–42), **complex $\langle 3,3,3 \rangle_\mathbb{C}$ / $\langle 4,4,4 \rangle_\mathbb{C}$**, **symmetric $n \times n$ matrix multiplication**, **skew-symmetric / Lie-bracket multiplication**, or **exact structured bilinear tensors** (e.g. quaternion/octonion multiplication, $2\times 2$ / $3\times 3$ complex matmul).
   - Check live published bounds carefully (Honest Law-4 accounting: never claim a record without verifying against the best published bound in Sedoglavic / Kauers–Moosbauer / AlphaEvolve / Moosbauer–Poole; if matching best rank, beat **additive complexity** or **coefficient height / ternary / division-free integer ring** strictly!).
2. **Frontier B — Exact Additive Complexity Record (Zero-Division CSE + Common Subexpression Elimination on Minimum-Rank Schemes):**
   - Starting from minimum-rank schemes over $\mathbb{Z}$ or $\mathbb{Z}[\frac{1}{2}]$ (e.g., $\langle 3,3,3 \rangle$ rank 23, $\langle 2,3,4 \rangle$ rank 20, $\langle 3,3,4 \rangle$ rank 29, $\langle 2,4,4 \rangle$ rank 26, $\langle 4,4,4 \rangle$ rank 48/49, or any new rank record found in Frontier A), apply flip-graph sparsity search + exact greedy/branch-and-bound CSE (or exact straight-line program synthesis) to strictly beat the best published total addition count (`U + V + W` additions) and naive operation count!
   - Also test **exact base-change / $GL$-conjugation sparsity** ($A \mapsto G A H^{-1}$) to minimize nonzeros and additions simultaneously!

## Mandatory Verification & Deliverable Standards
1. **Compiled C++ (`-O3`) Search + Exact Verification Engine:** Reproducible seed, deterministic output, checks ALL basis tensor coordinates AND 10,000+ random exact integer matrices.
2. **Dual Zero-Shared-Code Exact Python Oracles (`oracle_a.py`, `oracle_b.py`):**
   - Stdlib-only (`int`, `fractions.Fraction`), ZERO float literals, ZERO bare `assert`s.
   - Verify EVERY tensor coordinate $\sum_{r=1}^R U_{r,ij} V_{r,kl} W_{r,pq} = \delta_{jk}\delta_{il'}\dots$ (exact bilinear identity) AND exact straight-line addition count + tamper-rejection test (flipping 1 coefficient breaks the tensor identity!).
   - Both must pass all 3 Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout!
3. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lakefile.toml` / `lakefile.lean`, `lean-toolchain` = `leanprover/lean4:v4.37.1`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Prove the exact bilinear tensor identity (and exact rank/coefficient/addition bounds!) in Lean 4.37.1; verify `#print axioms` lists ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` or `[]`).
   - Verify `lake build --wfail` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exit `0`!
4. **SOP-27 Recursive Why-Peel (`WHY_PEEL.md` outside `deliverable/`):** Explain the exact algebraic symmetry / flip-graph invariant / bilinear obstruction behind the record, plus concrete compute-multiplier implications.
5. **PR-Ready `deliverable/` (`README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, `oracle_a.py`, `oracle_b.py`, C++ source, data, `verify.sh`, `SHA256SUMS`):**
   - Zero `/home/` host paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL13`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes, zero `.lake/` / `__pycache__/` / `.o` / `.html`.
   - Pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` failures, `0` warnings) on `README.md`, `FINDINGS.md`, and `REPORT.md`!
   - Compute `SHA256SUMS` LAST inside `deliverable/` and verify `sha256sum -c SHA256SUMS` is 100% OK!
6. **Final Receipt:** Write a concise summary (exact record numbers, prior-art comparison, Lean theorem count & `leanchecker` RC, 3-mode oracle SHAs, `apros` gate result, `SHA256SUMS` count) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/ASTRA_LOCAL13_RECEIPT.md`.
