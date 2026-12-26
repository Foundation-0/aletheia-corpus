# Wave 4P — `Moissanite-Labs/silisense` Exact-Q + C11 `__int128` Anti-Goodhart EDP Pareto-Dominance & Precursor Rail-Envelope Certifier

You are an autonomous frontier silicon-metrology, control-theory & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/silisense` (read-only first), including all branches/tags/files. Create a clean local git clone at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4p-silisense` on a new branch `feat/exact-edp-rail-cert` directly off `main`.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO sensor opens, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Inspect the actual pure-Python metrology, precursor rail governor, anti-Goodhart EDP autotuner, and two-mode privacy airlock inside `Moissanite-Labs/silisense`. Add an orthogonal, zero-overlap module (`exact_metrology/` + `csrc/silisense_exact_cert.c` + `tests/`) that upgrades `silisense` with:

1. **Exact-$\mathbb{Q}$ Anti-Goodhart Energy-Delay-Product (`EDP` / `ED^k P`) & Rank-Invariant Pareto Dominance Certifier:**
   - Replace floating-point Pareto/EDP autotuner comparisons with exact rational (`fractions.Fraction` / `int`) dominance certificates over `(energy_j, latency_s, accuracy_loss, tail_p99_s)` tuples.
   - Certify exact **Goodhart / Simpson-Paradox traps** (e.g. a kernel that improves arithmetic-mean throughput while strictly worsening harmonic-mean `EDP` or violating a hard tail-latency/thermal ceiling!) and exact **Pareto frontier convexity vs non-convex supported-point gaps** (where scalarized linear weighting $w_1 E + w_2 T$ misses a true Pareto-optimal kernel, certified by exact rational supporting-hyperplane duals!).
2. **Exact-$\mathbb{Q}$ Precursor Thermal/Power Rail-Envelope Discrete Lyapunov & Safe-Action Barrier Certifier:**
   - Model discrete-time coupled power/thermal RC state transitions $x_{k+1} = A x_k + B u_k + d_k$ in exact rational arithmetic; certify **Control Barrier Function (CBF) forward invariance** ($h(x_{k+1}) \ge (1-\alpha) h(x_k)$ across worst-case bounded disturbances $d_k \in \mathcal{D}$) and exact precursor throttling margins before thermal/power trips!
   - Construct exact rational **near-boundary failure witnesses** where floating-point rounding or naive single-step greedy throttling allows an overshoot past the safe envelope while the exact rational CBF certifier triggers throttling 1 step earlier.
3. **Exact Deterministic Privacy-Airlock & Monotone-Transform Invariance Audit:**
   - Certify exact order-preservation / Kendall-$\tau$ / Spearman rank invariance of `silisense`'s monotone-invariant operators under arbitrary strictly increasing rational rescalings, plus zero-leak deterministic airlock allowlist/denylist state-machine transitions.
4. **Standalone Zero-Dependency C11 (`__int128` Overflow-Checked) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/silisense_exact_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY EDP Pareto/Goodhart certificate, non-convex Pareto-gap witness, discrete CBF thermal-rail invariance certificate, and monotone-rank certificate!
   - `WHY_ANALYSIS.md`: peel WHY scalarized telemetry metrics inevitably suffer Goodhart/non-convex Pareto blind spots and why discrete RC thermal rails require multi-step invariant sets rather than instantaneous thresholds, stopping cleanly at formal bedrock (Minkowski/Farkas separating hyperplane theorem, discrete viability/invariance kernel, thermodynamic RC dissipation). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Preserve all existing `silisense` tests green; run full test suite cleanly under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- Real mutation testing killing **100%** of `>=120` distinct source & certificate mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `feat/exact-edp-rail-cert`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4P_SILISENSE_DEC11.md` with repo path, branch, commit SHA, manifest SHA-256, exact certified EDP/Goodhart/CBF/monotone results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
