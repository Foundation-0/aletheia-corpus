ALETHEIA-SCOPE: pure-lean

# Half-Filled 2D Square-Lattice Hubbard Hamiltonian ($U = 8, n = 1, t' = 0$): Exact Rational CAR Sum-of-Squares Lower Bound & Pure-`Init` Lean 4.37.1 Formalization

## Pure Condensed-Matter Physics & Exact Algebraic Objective
Establish a rigorous, computer-verified, **exact rational** ground-state energy-per-site lower bound $e_0(U=8, n=1, t'=0) \ge e_{\text{cert}}$ for the infinite thermodynamic limit of the two-dimensional square-lattice repulsive Hubbard Hamiltonian at half filling ($n = 1$, particle-hole symmetric point $\mu = U/2 = 4$, nearest-neighbor hopping $t = 1$, next-nearest-neighbor hopping $t' = 0$, on-site repulsion $U = 8$):
$$h = -t \sum_{\langle i, j \rangle, \sigma \in \{\uparrow, \downarrow\}} (c_{i\sigma}^\dagger c_{j\sigma} + c_{j\sigma}^\dagger c_{i\sigma}) + U \sum_i n_{i\uparrow} n_{i\downarrow}$$
(with standard energy convention $e_0 = \langle H \rangle / N$ where $U \sum_i n_{i\uparrow} n_{i\downarrow} = U \sum_i (n_{i\uparrow} - 1/2)(n_{i\downarrow} - 1/2) + U N - \frac{U}{4} N$ at $n = 1$; verify the exact convention and report BOTH the standard $\sum n_{i\uparrow} n_{i\downarrow}$ convention AND the shifted particle-hole convention $\sum (n_{i\uparrow} - 1/2)(n_{i\downarrow} - 1/2)$ unambiguously so there is zero offset confusion!).

**Scientific Target:**
- In the standard convention $h_{\text{std}} = -t \sum_{\langle i,j \rangle,\sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) + U \sum_i n_{i\uparrow} n_{i\downarrow}$ at $U = 8, n = 1$:
  * Published AFQMC ground-state energy estimate (LeBlanc et al., PRX 2015): $e_0 \approx -0.5247$.
  * Published numerical many-body bootstrap lower bound (Han, Phys. Rev. X 2020): $e_0 \ge -0.565$.
  * **Primary Goal:** Beat Han's numerical bootstrap `-0.565` (push as high toward `-0.55` / `-0.54` as exact rational CAR sum-of-squares allows!) with a **100% exact rational algebraic certificate** (zero floating-point trust in verification) valid for **every periodic $L \times L$ torus above the support diameter AND the infinite thermodynamic limit**!
  * **Bonus Stretch Goal (if time remains after sealing $U = 8, n = 1$):** Also certify $U = 4, n = 1$ (where AFQMC $\approx -0.8603$) or $U = 12, n = 1$ (AFQMC $\approx -0.3693$) using the same exact CAR SOS engine to map the half-filled Mott-transition curve!

## Read-Only Reference Engine
A read-only reference implementation of a previously certified 2D square-lattice CAR sum-of-squares engine (for doped $n = 7/8$) is available at:
`$HOME/.cache/aletheia-snaps/hubbard_u8_n1_ref/`
(contains `verify_cuprate_ttprime_hubbard.py` and `search/{ops.py,prob.py,fam.py,final.py,finish.py,mkver.py,mklean.py,mklean2.py}`).
Study how it builds translation-invariant $D_4$-invariant CAR operator bases, solves the floating-point SDP (`scipy`/`clarabel`/`scs`/`cvxpy` via the local Python scientific environment), rounds strictly interior dual/primal variables to exact integer/rational $L D L^\top$ / Gram sum-of-squares identities, and generates pure-`Init` Lean 4.37.1 certificates.

## Key Mathematical Exploitation at Half Filling ($n = 1, t' = 0$)
Unlike the doped $n = 7/8$ problem, half filling on a bipartite square lattice has **exact extra symmetries**:
1. **Bipartite Particle-Hole Symmetry:** $c_{i\sigma} \mapsto (-1)^{x_i + y_i} c_{i\sigma}^\dagger$ leaves $h_{\text{PH}} = -t \sum_{\langle i,j \rangle,\sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) + U \sum_i (n_{i\uparrow} - 1/2)(n_{i\downarrow} - 1/2)$ invariant, fixes $\langle n_{i\sigma} \rangle = 1/2$ automatically (so $\mu = U/2$ is exact with zero chemical-potential search!), and kills all odd-particle-hole-parity expectation values!
2. **Exact $SO(4) \cong (SU(2)_{\text{spin}} \times SU(2)_{\text{charge}})/\mathbb{Z}_2$ Symmetry:** Spin-flip ($\uparrow \leftrightarrow \downarrow$), $SU(2)$ spin rotation, and $\eta$-pairing pseudospin symmetry decompose the operator basis into much smaller block-diagonal sectors — allowing significantly deeper/wider local CAR operator bases (e.g., $2\times 2$ + $3\times 2$ / $3\times 3$ / 3-body cubic fermionic operators $c^\dagger c^\dagger c$, $n_i c_j^\dagger c_k$, double-occupancy-dressed hopping, and higher-order commutators) at the same SDP cost!
3. **Exact Convention Check (Mandatory First Step):** Before running any large SDP, verify on an exact small periodic cluster (e.g., $2 \times 2$ exact diagonalization at $N_\uparrow = N_\downarrow = 2$) that:
   - Your operator-algebra convention matches $h_{\text{std}}$ and $h_{\text{PH}} = h_{\text{std}} - \frac{U}{2} N + \frac{U}{4} N = h_{\text{std}} - \frac{U}{4} N$ at $n = 1$ (check the exact shift $-U/4 = -2$ vs $-U/2$ carefully by exact diagonalization of $2\times 2$!).
   - Every algebraic identity in your SOS certificate holds identically as an element of the translation-invariant CAR algebra (independent of lattice size $L$ above the support diameter), AND verify $e_{\text{cert}} \le E_{\text{ED}}(2\times 2)/4$ (and exact cluster energies) as a non-vacuity sanity bound!

## Strict Execution & Verification Cadence (Incremental — Never Hold Disk Writes Until the End!)
1. **Minute 0–5:** Check exact conventions via $2\times 2$ ED (`ed_sanity.py`), confirm exact energy shift between $h_{\text{std}}$ and $h_{\text{PH}}$, and inspect `$HOME/.cache/aletheia-snaps/hubbard_u8_n1_ref/search/`.
2. **Minute 5–20:** Build and solve the symmetry-reduced CAR SOS SDP ladder (baseline basis → expanded $D_4 \times \text{PH}$ basis → 3-body / larger-patch basis) in `search/`, logging each achieved bound to `PROGRESS.md`. Stop scaling once you decisively beat `-0.565` (e.g. `-0.558` or higher, pushing as high as safely fits in `<= 4 GiB` RAM and clean exact rational rounding!).
3. **Minute 20–30:** Round the winning interior SDP certificate to exact integer/rational $L D L^\top$ (strictly positive rational pivots, zero floating-point arithmetic in verification), write a standalone zero-float stdlib Python verifier `verify_halffilled_hubbard.py` (`0` bare `assert`s, `0` float literals, stdlib-only imports), include an adversarial mutation suite (`>= 12` distinct mutations: sign flip, pivot corruption, CAR anticommutation break, bound tightening by $10^{-6}$, convention shift, etc. — ALL rejected!), and run `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) recording byte-identical SHA-256 and `0` stderr bytes in `R4.txt`.
4. **Minute 30–38:** Generate a pure-`Init` Lean 4.37.1 formalization (`lean/HalfFilledHubbardU8.lean` + `lean/Audit.lean`, `import Init` ONLY, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`) proving the exact rational identity and final bound inequality, plus negative/flip controls. Compile and verify serially under:
   `flock "$HOME/.cache/aletheia-pools/lean.lock" systemd-run --user --scope -p MemoryMax=8G bash -c 'lake build && "$HOME/.local/bin/leanchecker" --fresh HalfFilledHubbardU8'`
   (NEVER run `leanchecker --help` or `--version`!). Save full receipt in `lean_receipt.txt`.
5. **Minute 38–40:** Write `SHA256SUMS` and final report `HUBBARD_HALFFILLED_U8_N1_REPORT.md` containing:
   - Exact rational lower bound in BOTH conventions ($h_{\text{std}}$ and $h_{\text{PH}}$), decimal expansion, margin over Han's `-0.565`, and distance to AFQMC `-0.5247`
   - Complete basis/orbit/block summary, exact non-vacuity check vs $2\times 2$ ED, and why particle-hole + $SO(4)$ symmetry unlocked the leap
   - Full `3x R4` SHA-256 + mutation rejection count + Lean 4.37.1 `lake build` & `leanchecker --fresh` receipt + axiom audit
   - Exact thermodynamic-limit proof of validity for all periodic $L \times L$ tori ($L \ge L_{\min}$) and $L \to \infty$.
