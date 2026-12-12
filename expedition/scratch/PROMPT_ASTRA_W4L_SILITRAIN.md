# Wave 4L — `Moissanite-Labs/silitrain` Exact-Q + C11 AVX-512 Orthogonal-Hadamard Zero-Backprop ES & Prefix-Hoisting Certifier

You are an autonomous frontier optimization, numerical linear algebra & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/silitrain` (read-only first), then create a clean local git clone at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4l-silitrain` on a new branch `astra63/exact-orthogonal-es-cert`.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`).
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Inspect the actual zero-backprop ES, prefix-hoisting, functor-adapted valve, and calibration modules inside `Moissanite-Labs/silitrain`. Then build a rigorous, orthogonal package extension (`exact_es_cert/` + `csrc/orthogonal_es_avx512.c` + `tests/`) that proves and accelerates the core mathematical foundations of zero-backprop ES:

1. **Exact-$\mathbb{Q}$ Orthogonal/Hadamard vs i.i.d. Antithetic ES Variance-Reduction Certifier:**
   - For quadratic objectives $f(\theta) = \frac{1}{2}\theta^\top H \theta + g^\top \theta$ and smooth nonlinear test landscapes with dimension $d = 2^k$ (plus non-power-of-2 Sylvester/Paley-padded dimensions), derive and verify in **exact rational arithmetic (`fractions.Fraction` / `int`)**:
     - The exact second-moment / gradient-estimator covariance of antithetic Gaussian ES vs antithetic Rademacher ES vs **exact Hadamard-orthogonal (`O(d log d)` FWHT) block ES**.
     - Certify the exact **zero-variance finite-difference collapse** when $P = d$ orthogonal Hadamard/Sylvester directions are evaluated antithetically on any quadratic (exact gradient recovery $\hat{g} = g$ with **0** rational residual!), AND compute exact rational variance-reduction ratios for subsampled $P < d$ orthogonal blocks vs i.i.d. perturbations across isotropic, spiked, and power-law spectra (like real LLM Hessians!).
     - Test adversarial failure modes (e.g. axis-aligned sparse Hessians vs randomized Hadamard `HD` diagonal-sign preconditioning — prove via exact-$\mathbb{Q}$ why a single unrandomized Hadamard basis can alias structured perturbations and why `H D` Rademacher-diagonalized Hadamard eliminates aliasing!).
2. **Exact-$\mathbb{Q}$ Prefix-Hoisting Equivalence & Functor-Adapted Valve Contraction Certifier:**
   - Certify bit-exact algebraic invariance between hoisted shared-prefix KV/state evaluation and naive full-sequence re-evaluation across perturbation batches (zero drift on exact integer/rational toy transformer blocks + bounded ULP audit in float32/float64).
   - Certify exact rational contraction / Lyapunov stability of `silitrain`'s functor-adapted valve step sizes under noisy ES gradient estimates (finding exact rational stability threshold $\eta_{\max}$ and constructive divergence counterexamples at $\eta = \eta_{\max} + \epsilon$).
3. **Standalone Zero-Dependency C11 (`__int128` + AVX-512 FWHT / Orthogonal ES Engine):**
   - Implement a zero-dependency C11 (`-O3 -Wall -Wextra -Werror`) exact-integer `__int128` Hadamard-ES & quadratic-gradient certifier PLUS an **AVX-512** (with clean scalar fallback if unsupported; verify host CPU flags) in-place Fast Walsh–Hadamard Transform (`FWHT`) + antithetic perturbation-accumulation kernel for zero-backprop ES parameter updates.
   - Verify exact `0-ULP` / exact integer parity against the independent Python exact-$\mathbb{Q}$ oracle (zero shared code!), compile & pass under `-O3` and `-fsanitize=address,undefined`, and benchmark real end-to-end ES update throughput (`GFLOP/s` / `µs` per `d=4096..65536` update, orthogonal `HD` vs naive dense Gaussian RNG perturbation).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY `0-byte` backprop ES pays an $O(d)$ variance tax, WHY antithetic pairing cancels odd-order Taylor terms while orthogonal Hadamard blocks cancel cross-coordinate linear interference, and where the irreducible information-theoretic query-complexity bedrock sits (Nesterov–Spokoiny / Duchi–Jordan–Wainwright–Wibisono oracle lower bounds). State honest novelty accounting (`N0` classical orthogonal-ES/FWHT bounds vs `N1` exact-$\mathbb{Q}$ certifier + aliasing refutation + zero-dep AVX-512 C11 engine).

## Mandatory Verification Gates
- Clean Python tests passing under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- Real mutation test suite killing **100%** of `>=80` distinct mutants (sign flips in antithetic pairs, missing `D` sign randomization, FWHT butterfly sign errors, valve step-size overflow, prefix-hoist mismatch, C11 overflow guards).
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `astra63/exact-orthogonal-es-cert`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4L_SILITRAIN_DEC11.md` containing:
- Local repo path, branch, commit SHA, manifest SHA-256
- Exact verified orthogonal-ES variance ratios, exact $P=d$ zero-residual gradient certs, `HD` aliasing counterexample, and valve $\eta_{\max}$ certs
- C11 `-O3` + AVX-512 + `ASan/UBSan` parity & benchmark speedups
- Mutant kill count, 3x replay parity, peak RSS, and honest novelty tags (`N0`/`N1`).
