# Local ULTRA Door 33 — Dimension 22–23 Spherical Code World Records (Higman–Sims & 77-Point Design Families Clearing Henry Cohn's Live Table)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door33_spherical_codes_dim22_23`
**Target report:** `DOOR33_SPHERICAL_CODES_DIM22_23_REPORT.md`
**Strict constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO bare asserts in verification scripts (R4 3/3 compliant: `-I -B`, `-I -O -B`, `-I -B -W error`). ZERO Claude mentions/calls. Honest `N0`/`N1`/`N2` prior-art check against live public spherical code tables (Henry Cohn's MIT table, Sloane's spherical codes table, Ballinger–Blekherman–Cohn–Giansiracusa–Kelly–Schürmann, and 2024–2026 arXiv papers).

## Context & Objective
Spherical codes in dimensions 21–24 sit right next to the Leech lattice $\Lambda_{24}$, the Higman–Sims graph ($100$ vertices, strongly regular $(100, 22, 0, 6)$ in $\mathbb{R}^{22}$ / $\mathbb{R}^{23}$), and the $M_{22}$ $77$-point block design ($S(3,6,22)$). Even tiny exact improvements in maximal inner product $t = \max_{i \ne j} \langle x_i, x_j \rangle$ (equivalently minimal angular separation $\theta = \arccos t$) beat decades-old benchmarks in coding theory, sphere packing, and quantized neural sphere maps (`SphereMap`!).

## Required Deliverables
1. **Live Prior-Art Table Pin:**
   - Fetch and pin Henry Cohn's live spherical code table (and Sloane's / arXiv 2024–2026 tables if relevant) for dimensions $d \in \{21, 22, 23, 24\}$, recording exact URLs, fetch timestamp, SHA-256 of fetched HTML/data, and the exact 12-place benchmark inner products $t_{\text{Cohn}}(d, N)$ for every candidate $(d, N)$.
2. **Exact Rational Constructions (ZERO floating-point cheating!):**
   - Construct exact spherical codes over $\mathbb{Q}$ (or exact quadratic/cyclotomic algebraic coordinates verified by exact squared inner products $\langle x_i, x_j \rangle^2 / (\|x_i\|^2 \|x_j\|^2) \in \mathbb{Q}$!) in dimensions **22 and 23** (and 21/24 if any beat live records!), specifically exploring:
     - **Dimension 22:** $77$-point $M_{22}$ strongly regular graph eigen-embedding + $78$-, $79$-, $80$-point and sub-code / antipodal / polar-cap extensions (e.g., $N = 79$ in $\mathbb{R}^{22}$ and nearby sizes!),
     - **Dimension 23:** Higman–Sims $100$-vertex graph / $276$-equiangular-lines / $\Lambda_{23}$ shells / polar-cap + spherical-cap deletions & exact rational two-shell / three-shell optimizations across sizes $N$ in $\mathbb{R}^{23}$ (targeting **15–25+ sizes clearing Cohn's 12-place live table**!).
   - Also check whether ANY of our new exact rational constructions improve **Delsarte LP / SDP upper bounds** or match our `Foundation-0/quotient-lp-bounds` / `SphereMap` quantization codebooks!
3. **Zero-Shared-Code Exact Rational Verifier (`verify_door33_spherical_codes.py`):**
   - Uses ONLY Python exact `int` and `fractions.Fraction` (NO `float` in any bound comparison; floating-point display strictly derived at the end for human table comparison with exact rigorous interval bounds!).
   - Checks EVERY SINGLE PAIR $(i, j)$ with $1 \le i < j \le N$ for EVERY claimed $(d, N)$ code (all tens of thousands of pairs!):
     - Exact dimension $d$, exact non-zero rational norms $\|x_i\|^2 \in \mathbb{Q}_{>0}$ (or equal-norm exact integer vectors on a sphere $R^2 \in \mathbb{Z}_{>0}$!),
     - Exact max inner product $t_{\text{exact}} = \max_{i < j} \langle x_i, x_j \rangle / \sqrt{\|x_i\|^2 \|x_j\|^2}$ verified strictly below Cohn's published table value using exact integer inequality $p^2 \cdot q_{\text{Cohn}}^2 < p_{\text{Cohn}}^2 \cdot q^2$ (with sign check!).
   - Includes `>= 10` adversarial corruption tests (perturb 1 coordinate by $1/10^6$, duplicate 1 point, drop 1 dimension, claim tighter inner product by $10^{-12}$, break sphere norm) that MUST ALL fail.
   - Runs R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts) with byte-identical outputs!
4. **Save All Exact Code Coordinates** in clean machine-readable JSON/CSV under `./codes/` with `SHA256SUMS`, ready for PR to `Foundation-0/quotient-lp-bounds` (and optional public contribution to Cohn's table after PI review).
5. **Write `DOOR33_SPHERICAL_CODES_DIM22_23_REPORT.md`** with complete comparison table vs Cohn's live table, exact rational formulas, algebraic symmetries, prior-art `N0`/`N1`/`N2` accounting, and R4 3/3 verification receipt.
