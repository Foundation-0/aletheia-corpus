ALETHEIA-SCOPE: pure-lean

# Pure Condensed-Matter Physics Frontier: Exact-Rational Operator-Algebraic Lower Bounds for the Infinite 2D Cuprate $t$-$t'$-$U$ Hubbard Hamiltonian ($t=1, t' \in \{-1/5, -1/4\}, U=8, n=7/8$)

Work strictly CPU-only, pure mathematical condensed-matter physics, and exact Python arithmetic. DO NOT run `lake build` or `leanchecker` in this session (keep the Lean build lock completely clear for other tasks; emit ready-to-compile pure-`Init` Lean 4.37.1 proof modules and certify the exact rational certificates via `3x R4` exact Python first!).

## Existing Verified Baseline Engine (Read Directly, Pure Condensed-Matter Physics)
Inspect our already-verified exact CAR sum-of-squares solver and pure-`Init` Lean 4.37.1 proof skeleton in:
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/search/`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/verify_hubbard_doped_beat_han.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/OPUS09_HUBBARD_BEAT_HAN_REPORT.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/lean/`

(At $t'=0, U=8, n=7/8$, this exact CAR SOS + dyadic rational `LDL^T` engine already proved $e(t'=0, U=8, n=7/8) \ge -4178090731359259806605745 / 2^{82} = -0.864008912616969980\ldots > -0.867$ directly from CAR anticommutation relations!)

## Scientific Objective (High-Impact Cuprate Superconductivity Frontier)
The infinite 2D square-lattice $t$-$t'$-$U$ Hubbard Hamiltonian with nearest-neighbor hopping $t=1$, next-nearest-neighbor diagonal hopping $t'$, on-site repulsion $U=8$, and hole-doped electron filling $n = 7/8$ ($\delta = 1/8$ doping):
$$H = -t \sum_{\langle i,j\rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) - t' \sum_{\langle\langle i,j\rangle\rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) + U \sum_i n_{i\uparrow} n_{i\downarrow}$$
is the canonical benchmark of high-$T_c$ cuprate superconductivity (Simons Collaboration *PRX* 2020 / *Science* 2024: negative $t' = -0.2$ suppresses vertical stripe order and stabilizes $d$-wave superconductivity; $t' = -0.25$ is the classic cuprate hole-doped point).
Notice that diagonal hopping $-t' \sum_{\langle\langle i,j\rangle\rangle,\sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.})$ **preserves exact $C_{4v}$ square-lattice point-group symmetry, translation invariance, $SU(2)$ spin rotation, and $U(1)$ charge conservation**, while explicitly breaking bipartite particle-hole symmetry (so $t' = -1/5$ and $t' = +1/5$ have strictly different ground-state energies at $n = 7/8$!).

Prior rigorous SDP lower bounds (Han et al. 2020, `arXiv:2006.06002`) only treated $t'=0$ in floating point. Here we seek the **first-ever exact-rational, zero-float-trust operator-algebraic CAR lower bounds** for the infinite 2D $t$-$t'$-$U$ Hubbard Hamiltonian at $U=8, n=7/8$!

## Strict Execution Steps

### 1. Exact Symmetry & Convention Pinning (Zero Sign Ambiguity!)
- State and double-check the exact hopping sign convention:
  * Nearest-neighbor term: $-t \sum_{\langle i,j\rangle,\sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.})$ with $t = +1$
  * Next-nearest-neighbor diagonal term: $-t' \sum_{\langle\langle i,j\rangle\rangle,\sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.})$ with **$t' = -1/5$** (Simons Collaboration hole-doped cuprate point, where diagonal hopping term is $+\frac{1}{5}(c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.})$!) and **$t' = -1/4$** (plus cross-check electron-doped **$t' = +1/5$** to explicitly verify particle-hole asymmetry $e(t'=-1/5) \ne e(t'=+1/5)$!).
  * Cross-check the non-interacting $U=0$ dispersion $\epsilon(\mathbf{k}) = -2t(\cos k_x + \cos k_y) - 4 t' \cos k_x \cos k_y$ against exact numerical integration / small-cluster exact diagonalization (`2x2`, `2x4`, `sqrt(8) x sqrt(8)`, `4x4` periodic clusters or Lanczos) so a sign flip on $t'$ is mathematically impossible!

### 2. Construct & Certify Exact-Rational CAR Sum-of-Squares Lower Bounds (RAM `< 6 GiB`!)
- Extend the verified CAR SOS + exact dyadic/rational `LDL^T` certificate pipeline from `opus09_hubbard_beat_han_867/search/` to include diagonal $\langle\langle i,j \rangle\rangle$ hopping terms (exploiting full $C_{4v} \times SU(2) \times U(1)$ symmetry reduction; stay strictly under `6 GiB` RSS!).
- Target exact-rational lower bounds $e_{\infty}(t=1, t', U=8, n=7/8) \ge p/q$ for:
  1. **$t' = -1/5$** (primary Simons Collaboration cuprate benchmark; compare honestly against published AFQMC/DMRG/VMC ground-state estimates around $\approx -0.78$ to $-0.79$ per site and check how tight the rigorous exact lower bound gets!)
  2. **$t' = -1/4$** (secondary cuprate benchmark from our `U-5` queue!)
  3. **$t' = +1/5$** (electron-doped partner — certify the exact particle-hole asymmetry shift!)
  4. Sanity check $t' = 0$: confirm exact recovery of at least `-0.864008912617`!
- Keep certificate sizes compact (compressed JSON `<= 500 KB` each, clean dyadic or exact integer `LDL^T` pivots strictly `> 0`, exact operator-algebraic identity verified symbolically via CAR anticommutation relations in zero-float exact Python `int`/`fractions.Fraction`!).

### 3. Rigorous Upper-Bound Sandwich & Independent Exact Verification (`3x R4`)
- Compute exact small-cluster / translational-invariant variational upper bounds (or exact diagonalization on periodic `2x4` / `sqrt(8)xsqrt(8)` / Hartree-Fock / Gutzwiller exact-checkable variational states) confirming our certified lower bounds sit strictly below every variational upper bound (no sign or normalization bug!).
- Write a standalone, stdlib-only, zero-float exact verifier `verify_cuprate_ttprime_hubbard.py` that:
  * Re-verifies every CAR operator-algebraic SOS identity and exact rational `LDL^T` positivity certificate from scratch using `int` and `fractions.Fraction` ONLY (zero floats in the certificate verification!)
  * Rejects `>= 18` planted adversarial mutations (flipped $t'$ sign, shifted bound by `+1/2^30`, dropped diagonal bond, broken CAR sign, corrupted pivot, swapped $n=7/8$ Ward constraint, etc.)
  * Passes `3x R4` exact parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s, 0-byte stderr, byte-identical stdout).

### 4. Pure-`Init` Lean 4.37.1 Formalization Skeleton (Write Source Files ONLY — NO `lake build`!)
- Mirror the verified `opus09_hubbard_beat_han_867/lean/` pure-`Init` Lean 4.37.1 CAR architecture cleanly into `./lean/` for the $t'=-1/5$ (and $t'=-1/4$) certificate(s) so a follow-on Lean build worker can compile and run `leanchecker --fresh` in one pass! Do NOT invoke `lake` or `leanchecker` in this run.

### 5. Deliverables
Write a crisp report `./OPUS15_CUPRATE_TTPRIME_HUBBARD_REPORT.md` containing:
- Exact rational bounds $p/q$ and 12-digit decimals for $t' = -1/5, -1/4, +1/5$ (and $t'=0$ cross-check), comparison with published Simons Collaboration benchmarks and exact variational upper bounds, and explicit honest scope (thermodynamic limit via translation-invariant CAR positivity, finite cluster degree $K$, not a claim of $d$-wave order)
- Complete `3x R4` verification receipts, mutation count, `SHA256SUMS`, and status of `./lean/` ready-to-build modules.
