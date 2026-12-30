# Mistral-5-Flash High-ROI Pre-00:00Z Sieve & F_4 Hermitian Farkas Attack (`READY-3`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve`

## Context (Freshly Proved by Exact Verification)
Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/neon_weave_checks/check_braid1_discrete_lattice_and_residue_duals.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NEON_CONVERGENCE_WEAVE_MASTER.md` (specifically the `F_4` Hermitian theorem section and `READY-3` / `READY-4` sections!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md` (to reuse the exact integer Farkas certificate machinery!)

The newly proved theorem shows that $x \cdot \sigma(x) = 1$ on $\mathbb{F}_q^\times$ holds **if and only if** $q \in \{2, 3, 4\}$, yielding NEW exact **$\mathbb{F}_4$ Hermitian linear-code Farkas residue cuts**:
$$N_r \le \frac{3M}{4} \text{ (1D)}, \qquad N_r \le \frac{5M}{8} \text{ (2D)}, \qquad N_r \le \left(\frac{1}{2} + 2^{-m-1}\right) M \text{ (general } m\text{D)}.$$

## Mission (Two Fast, Concrete High-Leverage Tasks)
1. **Task A — $\mathbb{F}_4$ Hermitian Linear-Code Sieve + Exact Integer Farkas Certificates**:
   - Locate any local Grassl / `Door 44` $\mathbb{F}_4$ linear-code tables (or fetch live `codetables.de` bounds for $q=4$ if available) and screen open $[n, k, d]_4$ cells where ordinary Delsarte LP + the new $\mathbb{F}_4$ Hermitian residue cuts (`3M/4`, `5M/8`, `(1/2 + 2^{-m-1})M`) yield **strictly tighter exact rational/integer Farkas upper bounds**!
   - For every promising open $[n, k]_4$ cell (aim for a clean shortlist of the top `40-80` cells, AND actually compute exact `int`/`Fraction` Farkas dual certificates for any cell you can certify immediately!).
   - Write `f4_hermitian_candidates.json` + exact standalone verifier `verify_f4_hermitian_exact.py` (passing 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero floats, zero bare asserts!).
2. **Task B — Sub-200 Metacyclic / Non-Abelian Group Sieve for `READY-4` (Escaping the `672`-Qubit Cyclic-Product Floor)**:
   - Because `META-06` proved `n >= 672` is sharp inside separate-axis cyclic products (`w<=6, k>=12, d_circ>=12`) and `META-02` attained it at `[[672, 12, 12]]`, beating IBM Gross (`[[144, 12, 12]]`, $d_{\text{circ}}=10$) at $n \le 200$ requires non-Abelian / metacyclic lifts!
   - Enumerate candidate non-Abelian / metacyclic groups $G$ of order $|G| \in [48, 100]$ (e.g., $n = 2|G| \in [96, 200]$ for lifted-product / two-block group-algebra codes!) that have high-dimensional irreps/characters supporting $k \ge 12$ and check weight $w \le 6$ with no short hook-forming 4-cycles!
   - Output `metacyclic_sub200_shortlist.json` ranking the top 20 concrete group presentations $(G, A, B)$ ready for our post-reset `00:00Z` Astra ULTRA circuit-distance solver!
3. Write `READY3_SIEVE_REPORT.md` summarizing Task A (`F_4` Hermitian certified improvements + top open cells) and Task B (top 20 sub-200 non-Abelian qLDPC presentations) with exact SHA-256 receipts.
