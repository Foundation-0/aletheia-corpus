You are an exact-arithmetic computational mechanics and formal verification engineer executing `EXP-WEAVE4M-PHYS-SCHUR-T4` — the final (`6/6`) physical-engineering transfer — shipping a clean add-only PR to `aska-physical/fibral-rigidity` (`studies/non-affine-schur-relaxation/`, branch `feat/non-affine-schur-relaxation`).

### Mission & Bare Mathematical Operator
Unify and verify the exact non-affine periodic truss/lattice Schur relaxation operator across two independent formulations:
- **Source formulation** (`Foundation-0/incentre-lattices`, `research/mechanics/elastic.py` `elastic_tensor`): internal displacement $u = -\operatorname{pinv}(H) G$, homogenized elasticity tensor $C_v = (R u + C)^\top K (R u + C) / V$.
- **Target formulation** (`aska-physical/fibral-rigidity`, `verify.py` `homogenize_periodic_truss`): $C_{\mathrm{cell}} = K_{ee} + B_e^\top \operatorname{diag}(k) B_u U_{\mathrm{relax}}$ with $U_{\mathrm{relax}} = \operatorname{lstsq}(K_{uu}, -K_{ue})$.
- **Exact Bare Operator:** On the internal DOF subspace,
  $$C_{\mathrm{eff}} = C_{ee} - C_{eu} C_{uu}^{-1} C_{ue}$$
  (scaled by $1/V$).

### Primary Inspection (Keep Reads Compact `<=350L` Slices!)
1. Clone `aska-physical/fibral-rigidity` to `/tmp/fibral_t4_schur` (`git clone https://github.com/aska-physical/fibral-rigidity.git /tmp/fibral_t4_schur`) and create branch `feat/non-affine-schur-relaxation` off `origin/main`.
2. Inspect `verify.py` in `/tmp/fibral_t4_schur` (specifically `homogenize_periodic_truss` and existing conventions/workflows) and `studies/` (if present). Do NOT modify existing root files unnecessarily — keep this PR strictly **add-only** under `studies/non-affine-schur-relaxation/` (+ `.github/workflows/non-affine-schur-relaxation.yml` if appropriate, check existing `.github/workflows/` first!).
3. You may also inspect `Foundation-0/incentre-lattices` (`research/mechanics/elastic.py` via `gh api repos/Foundation-0/incentre-lattices/contents/research/mechanics/elastic.py` or a shallow clone in `/tmp/incentre_ref`) strictly to verify the exact formula sign/normalization conventions (delete `/tmp/incentre_ref` before finishing; copy ZERO external third-party code).

### Deliverables Inside `/tmp/fibral_t4_schur/studies/non-affine-schur-relaxation/`
Keep every source file clean, modular, and concise (`<=320` lines each):

1. **`schur_relaxation.py`** (Pure Python stdlib exact arithmetic ONLY: `fractions.Fraction`, `int`, `math.gcd` — **ZERO floats in certification path**, **ZERO bare `assert`s**, **ZERO unseeded RNG**):
   - Exact-$\mathbb{Q}$ Bareiss / Gauss-Jordan linear solver and exact rank/nullspace extractor on $K_{uu}$.
   - Computes BOTH independent formulas:
     - Formula A (variational / `elastic_tensor`): $C_A = \frac{1}{V} (R U + B_e)^\top K (R U + B_e)$ where $K_{uu} U = -K_{ue}$,
     - Formula B (Schur complement / `homogenize_periodic_truss`): $C_B = \frac{1}{V} (K_{ee} - K_{eu} K_{uu}^{-1} K_{ue})$.
   - **Explicit Singularity & `pinv`/`lstsq` Disclosure Gate:** NEVER silently take a pseudoinverse! Classify every periodic unit cell into one of three exact statuses:
     - `FULL_RANK_SCHUR` ($\operatorname{rank}(K_{uu}) = n_u$, exact unique $U$, assert `C_A == C_B` over $\mathbb{Q}$ and $C_{\mathrm{eff}} \preceq C_{\mathrm{affine}}$ in exact Sylvester inertia!),
     - `COMPATIBLE_FLOPPY_MODE` ($\operatorname{rank}(K_{uu}) < n_u$, non-empty exact integer nullspace basis $N_u$, AND $N_u^\top K_{ue} = 0$ so internal floppy modes are orthogonal to macro-strain loading — explicitly discloses `nullity`, basis, and well-defined reduced Schur complement on $\operatorname{im}(K_{uu})$!),
     - `INCOMPATIBLE_MECHANISM` ($\operatorname{rank}(K_{uu}) < n_u$ AND $N_u^\top K_{ue} \ne 0$ — affine strain excites an unrestrained internal mechanism; flags explicit failure where silent `lstsq`/`pinv` would invent a bogus non-physical stiffness!).
   - **Benchmark Suite of Shared Integer Periodic Frameworks (Exact-$\mathbb{Q}$):**
     1. Braced 2D cross-braced unit cell (full-rank $K_{uu}$, exact non-affine relaxation $C_{\mathrm{eff}} \prec C_{\mathrm{affine}}$ strictly smaller than affine Voigt bound!).
     2. 2D Kagome / tri-bar periodic cell with tunable diagonal bracing stiffness $k_d \in \{0, 1, 1/1000\}$: proves `k_d = 0` triggers `COMPATIBLE_FLOPPY_MODE` or `INCOMPATIBLE_MECHANISM` (disclosed!) while `k_d > 0` gives `FULL_RANK_SCHUR` with exact rational relaxation drop $C_{\mathrm{affine}} - C_{\mathrm{eff}} = K_{eu} K_{uu}^{-1} K_{ue} \succeq 0$.
     3. 3D periodic truss unit cell (e.g., FCC / octet-inspired integer cell matching `fibral-rigidity` conventions) verifying exact `C_A == C_B` over $\mathbb{Q}$ and non-affine softening inequality $0 \preceq C_{\mathrm{eff}} \preceq C_{\mathrm{affine}}$.
     4. **Near-Singular Stiff/Soft Contrast Float64 Cliff Trap:** Construct an exact rational stiff/soft-bar contrast periodic cell (e.g., stiff bars $k_s = 10^{16}$ or $2^{52}$ and soft diagonal $k_w = 1$, or ill-conditioned internal block) where naive float64 `lstsq`/`pinv` loses rank, flips sign, or misreports the Schur relaxation error, while exact-$\mathbb{Q}$ Python and ISO C11 agree **bit-for-bit**!
     5. **Matched Algebraic Congruence Null:** Verify exact invariance of $C_{\mathrm{eff}}$ under unimodular internal basis changes $P \in GL(n_u, \mathbb{Z})$ ($\det P = \pm 1$: $K_{uu}' = P^\top K_{uu} P$, $K_{ue}' = P^\top K_{ue}$ leaves $C_{\mathrm{eff}}$ identically unchanged over $\mathbb{Q}$!).

2. **`schur_relaxation_oracle.c`** (Clean standalone ISO C11 exact integer/rational oracle using `__int128` / exact rational GCD reduction, **ZERO floating-point math**, compiled cleanly with BOTH `cc -std=c11 -O3 -Wall -Wextra -Werror` AND `cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror`):
   - Re-computes the exact same JSON certification payload (`SCHUR_RELAXATION_CERT.json` format) byte-for-byte identically to `schur_relaxation.py`!

3. **`test_schur_relaxation.py`** (Pure stdlib `unittest` — **ZERO bare `assert`s**):
   - Verifies 5-way byte-identical output parity (`python3 -I -B` == `python3 -I -O -B` == `python3 -I -B -W error` == C11 `-O3` == C11 ASan/UBSan).
   - Verifies all 5 benchmark groups, exact `C_A == C_B`, exact Voigt-Reuss / non-affine softening inertia $C_{\mathrm{affine}} - C_{\mathrm{eff}} \succeq 0$, explicit disclosure on singular $K_{uu}$, float64 cliff catch, and unimodular congruence invariance.
   - Runs a clean **semantic mutation test harness** (`>=12` targeted non-tautological mutations of `schur_relaxation.py` — e.g. dropping `-` sign in Schur complement, skipping singularity check, corrupting compatibility check, dropping internal relaxation term, using wrong volume normalization — proving `100%` mutant kill under `python3 -I -O -B`!).

4. **`SCHUR_RELAXATION_CERT.json`**, **`SHA256SUMS`**, and **`README.md`**:
   - Clean concise prose in Ahraz Arifuddin's voice (British or crisp technical register, no generic hype, honest scope stating discrete periodic spring-network model vs physical continuum, **ZERO internal IDs** like `T4`/`WEAVE-4M`/`EXP-`/`SOP-`/`LPI-`/`Track`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**).
   - Add `.github/workflows/non-affine-schur-relaxation.yml` running the 3x `-I` Python tests, C11 `-O3` + ASan/UBSan builds, and 5-way byte-parity check.

### Mandatory Verification Gates (ALL MUST PASS!)
1. 5-way exact byte parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, C11 `-O3`, C11 ASan/UBSan all produce the exact same SHA-256 for `SCHUR_RELAXATION_CERT.json` with `all_checks_passed: true` and `0 B` stderr.
2. `test_schur_relaxation.py` passes `100%` across all 3 `-I` modes, including `100%` semantic mutant kill under `-O`.
3. `sha256sum -c SHA256SUMS` passes inside `studies/non-affine-schur-relaxation/`.
4. `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/fibral_t4_schur/studies/non-affine-schur-relaxation/` returns `status=PASS`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `pycache_count: 0`.
5. Remove any compiled binary (`schur_relaxation_oracle`, `schur_relaxation_oracle_asan`) and `__pycache__` before `git add`, commit cleanly, `git push -q -u origin feat/non-affine-schur-relaxation`, and open PR on `aska-physical/fibral-rigidity` via `gh pr create` (clean prose, zero internal IDs/model names).
6. Write a compact receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/t4_fibral_schur_pr_receipt.txt` with PR URL, branch, commit SHA, 5-way SHA-256, test & mutant-kill counts, float64 cliff result, and `audit-check` status.
