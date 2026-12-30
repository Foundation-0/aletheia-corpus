# ASTRA-7: Push the Infinite 2D Kagome Spin-1/2 Heisenberg Antiferromagnet Exact Lower Bound Past `-0.446080` (All-Time Exact & Floating-Point Frontier)

## Mission & Hardware Guard (`K-06`)
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446`
- Primary T⁰ starting engine (READ-ONLY — do not modify files there):
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos`
  Read `OPUS11_KAGOME_HEISENBERG_REPORT.md`, `verify_opus11_exact.py`, and `search/` FIRST to inherit the exact verified weak-monotonicity + `SU(2)` block-diagonal formulation that already achieved **$e_0 \ge -447865601/10^9 = -0.447865601$** (exact arithmetic, 14-site cluster, beating the prior strongest exact-integer bound `-0.449032` by `+0.001166`)!
- **STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`).** Do NOT touch GPU or Lean (`lake`/`leanchecker`). Keep peak RAM strictly `< 10 GiB` (monitor carefully on 15-18-site clusters; exploit full `SU(2)` + spatial/point-group symmetry so every SDP block stays small and fast!).
- Model/speed: Codex `gpt-6.3-astra --thinking xhigh` (NORMAL SPEED ONLY).

## Exact Scientific Goal
Beat **BOTH** our 14-site exact bound (`-0.447865601`) AND the strongest known unreviewed floating-point bound (`open-math-agents PR #382474`: **`-0.446080`**) on the infinite 2D Kagome spin-1/2 Heisenberg antiferromagnet:
$$H = \sum_{\langle i, j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j \quad (\text{2 bonds per site, } e_0 = \lim_{N \to \infty} E_0(N) / N)$$
with a **100% exact-arithmetic (integers + `Fraction` ONLY, zero floating-point trust in the verifier!) machine-checkable certificate** proving:
$$e_0 \ge e_{\text{cert}} > -0.446080$$
(Aim as high as mathematically achievable within budget: `-0.445`, `-0.444`, or better — while never sacrificing exactness or honest Law-4 scope!)

## Recommended Strategy (Build on `OPUS-11`'s Verified Weak-Monotonicity + `SU(2)` Engine)
1. **Audit `OPUS-11`'s Formulation & `open-math-agents PR #382474` Strategy:**
   - Read `OPUS11_KAGOME_HEISENBERG_REPORT.md` (especially Sections 2 & 3!) and `opus11_kagome_heisenberg_sos/search/` to see exact `SU(2)` irrep block sizes, how weak monotonicity (`S(AB) + S(BC) - S(B) - S(ABC) >= 0` -> operator inequality via dual/log-det/entropy reduction) enters the SDP, and why the 14-site cluster jumped from `-0.451639` (12 sites) to `-0.447865601` (14 sites).
   - Check how much tighter you can push with:
     (a) **Better 14-site & 15/16/18-site cluster geometries** (e.g., 12-site star + 2 symmetric outer triangles = 16 sites with $C_2$/mirror symmetry, 15-site asymmetric/symmetric bow-tie/star extensions, or multiple overlapping weak-monotonicity / strong-subadditivity cuts on the same 14-16-site cluster!);
     (b) **Exploiting BOTH `SU(2)` total-spin irreps AND spatial point-group symmetry** of the cluster (reflection / $C_2$ / $C_3$ / $D_6$!) to cut block dimensions in half or better, making 15-16-site (or even 18-site!) SDPs solve cleanly within `< 10 GiB` RAM;
     (c) **Multi-cut / multi-cluster coupled translation-invariant RDMs:** coupling 2+ distinct overlapping clusters or multiple weak-monotonicity triples $(A, B, C)$ within a 14-16-site cluster (every valid RDM constraint tightens the dual without exploding Hilbert space dimension!);
     (d) **Tighter rational rounding & exact integer `LDLᵀ` polishing:** Use high-precision floating-point SDP (`Clarabel`/`SCS`/`CVXPY`/custom C++20/OpenMP primal-dual or ADMM/Newton polish) + exact rational projection & strict interior margin so the exact-arithmetic certificate loses `< 5e-5` (or `< 1e-5`) to rounding!
   - Also check whether you can simultaneously tighten the **pure-`Init` Lean-ready** cluster SOS bound (`> -0.4781`, e.g., 9-site or 12-site symmetry-reduced SOS certificate) as an optional bonus handoff JSON (`lean_handoff_kagome.json`) ONLY if the main exact-arithmetic bound already clears `-0.446080`! (Main priority is beating `-0.446080` with an exact-arithmetic certificate!)

## Exact Verification, Adversarial Controls & `3× R4` Parity
1. **Zero-Float Independent Python Verifier (`verify_kagome_exact.py`):**
   - Pure Python standard library ONLY (`int`, `fractions.Fraction`, `gzip`, `json`, `hashlib`, `math.isqrt` — ZERO `float` literals, ZERO `float()`, ZERO `numpy`/`scipy`, ZERO bare `assert`s; all failures raise `RuntimeError` and exit with code 1!).
   - Verifies from first principles:
     * Exact Kagome lattice cluster topology, translation-invariant bond weights summing to `2` bonds per site (exact `Fraction`);
     * Exact `SU(2)` spin-1/2 (and spatial symmetry, if used) representation matrices and exact projector/Hamiltonian reconstruction;
     * Exact rational `LDLᵀ` (or exact integer Bareiss/Cholesky) positive-definiteness of EVERY dual matrix block (reporting exact count of strictly positive pivots);
     * Exact accounting of every weak-monotonicity / entropy-inequality term and exact upper bound on any rational-exponent/log approximation charge (verified purely in integer/`Fraction` arithmetic, e.g. via rigorous rational bounds on $\ln(1+x)$ / $\exp(x)$ with explicit error margin deducted from the certified bound!).
   - Ensure the independent verifier runs in reasonable wall time (`<= 10 min` per R4 pass, or support `--fast` + full exact run — all 3 R4 passes MUST run the FULL exact certificate with RC=0, 0-byte stderr, byte-identical stdout SHA-256!).
   - **Adversarial Mutation Suite (`>= 12` mutations):**
     * Tightening the claimed bound by `+1` unit in the numerator -> REJECTED (rc=1);
     * Perturbing a single dual/certificate entry -> REJECTED;
     * Breaking bond-weight conservation / translation invariance -> REJECTED;
     * Introducing a float literal / wrong cluster topology / missing symmetry block -> REJECTED;
     * Confirm 100% (`>= 12/12`) mutations rejected!
2. **Upper-Bound Sanity Cross-Check:**
   - Verify the certified lower bound sits strictly below known rigorous variational upper bounds (e.g. finite-cluster exact diagonalization / VMC / DMRG `-0.4386(5)`, exact finite-cluster ground state upper bound `< -0.43`).
3. **3× R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - Run all three modes on the FULL exact certificate verifier, confirm RC=0, 0-byte stderr, and byte-identical stdout SHA-256 across all 3 runs! Save `R4.txt`.
4. **Honest Law-4 Scope & Final Report:**
   - Do NOT commit or push to GitHub yet — leave clean staging-ready files and `SHA256SUMS` (excluding large temporary solver caches/logs).
   - Write comprehensive report to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/ASTRA07_KAGOME_BEAT_446_REPORT.md`
     covering exact rational bound, exact comparison table (`-0.449032`, `-0.447865601`, `-0.446080`, DMRG `-0.4386(5)`), exact mathematical derivation of every inequality used (explicitly stating which theorem from literature bridges the finite-cluster matrix inequality to $e_0$), 3× R4 hashes, mutation suite counts, runtime/RAM telemetry, Law-4 boundaries, and exact `SHA256SUMS` manifest ready for `Foundation-0/physics0`.
