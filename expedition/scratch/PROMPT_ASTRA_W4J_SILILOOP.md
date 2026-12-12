# Wave 4J — `Moissanite-Labs/sililoop` Exact-Q + C11 `__int128` / AVX-512 Riccati Contraction & Ultrametric MoE-Cache Certifier

You are an autonomous frontier mathematical-systems & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/sililoop` (read-only first), then create a clean local git clone/worktree at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4j-sililoop` on a new branch `astra63/exact-riccati-ultrametric-cert`.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`).
- Zero bare `assert`s in Python (`raise AssertionError(...)` or explicit checks), zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Inspect the actual code, open issues/branches, and mathematical operators already inside `Moissanite-Labs/sililoop` (Double-GS QR Riccati contraction, `LoopCD-Hidden` outlier-guarded trajectory stabilization, and Ultrametric MoE-Cache). Then engineer a rigorous, orthogonal module (`exact_cert/` + `csrc/sililoop_exact_cert.c` + `tests/`) that upgrades `sililoop` with:

1. **Exact-$\mathbb{Q}$ Discrete-Time Riccati & Schur-Complement Contraction Certifier:**
   - Replace floating-point spectral-radius / contraction heuristics with an exact-$\mathbb{Q}$ (`fractions.Fraction` / arbitrary-precision integer) Schur-complement & discrete-time Lyapunov / Stein inequality certifier: given rational loop operator $A \in \mathbb{Q}^{d \times d}$ and Lyapunov metric $P \succ 0$, certify $P - A^\top P A \succeq \delta P$ ($\delta \in \mathbb{Q}_{>0}$) via exact $LDL^\top$ rational pivot signs (zero floating-point eigensolvers!).
   - Certify exact Double-GS QR orthogonality defect bounds and exact contraction step certificates for the Riccati iteration $P_{k+1} = Q + A^\top P_k A - A^\top P_k B (R + B^\top P_k B)^{-1} B^\top P_k A$ in exact arithmetic, plus minimal counterexample extraction when a loop trajectory violates contraction (e.g. non-normal transient growth where $\rho(A) < 1$ yet $\|A\|_2 > 1$!).
2. **Exact-$\mathbb{Q}$ Ultrametric (Baire / Tree-Metric) MoE-Cache Optimality & Belady Bound Certifier:**
   - Formalize and verify exact ultrametric triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$ on hierarchical MoE expert routing trees, exact rational competitive-ratio / Belady offline-OPT lower bounds for hierarchical LRU/LFU/ultrametric eviction policies, and exact counterexample sequences separating naive flat LRU from ultrametric-aware eviction.
3. **Standalone Zero-Dependency C11 (`__int128` + AVX-512) Verifier & Fast Path:**
   - Implement a zero-dependency C11 (`-O3 -Wall -Wextra -Werror`) exact-integer (`__int128` overflow-checked) Sylvester/LDL contraction & ultrametric tree certifier + an AVX-512 (with clean portable scalar fallback if a CPU lacks a flag; verify host flags via `/proc/cpuinfo`) fast inner loop for `LoopCD-Hidden` outlier-guarded contraction projection.
   - Verify exact parity between independent Python exact-$\mathbb{Q}$ oracle and C11 verifier (zero shared code!), compile & pass under both `-O3` and `-fsanitize=address,undefined`, and benchmark real wall-clock throughput & speedup (`median ms` / `GB/s`).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel the exact mathematical reason why non-normal loop dynamics exhibit transient explosion despite $\rho(A)<1$ and why ultrametric tree geometry changes cache competitive ratios, down to spectral/combinatorial bedrock (Kreiss matrix theorem / numerical abscissa, strong triangle inequality / tree-HST embedding, Landauer/information-theoretic lower bounds). State honest novelty scope (`N0` classical foundations vs `N1`/`N2` constructive exact certifiers/counterexamples).

## Mandatory Verification Gates
- Run Python tests cleanly under all three parity flags: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- Run a real mutation test suite killing **100%** of `>=80` distinct source/certificate/audit mutants (sign flips, pivot skips, off-by-one ultrametric violations, overflow-guard removals, non-normal boundary relaxations).
- Run 3 isolated byte-identical replays, generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.
- Commit cleanly on `astra63/exact-riccati-ultrametric-cert` (clean `git status`, zero untracked junk, zero build artifacts committed).

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4J_SILILOOP_DEC11.md` containing:
- Local repo path, branch, commit SHA, manifest SHA-256
- Exact headline theorems/certifications & counterexamples (verbatim equations & numbers)
- C11 `-O3` + `ASan/UBSan` parity & benchmark speedups
- Exact mutant kill counts, 3x replay parity, peak RSS, and honest novelty accounting (`N0`/`N1`).
