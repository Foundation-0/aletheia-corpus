# Independent Blinded Audit: Infinite 2D Half-Filled Hubbard Model ($U = 8, n = 1, t' = 0$) Exact Rational SOS Certificates & Formal Statement Audit

## Role & Blinded Protocol
You are an independent adversarial mathematical-physics auditor. Your job is to **TRY TO FALSIFY** two candidate exact rational lower bounds on the ground-state energy per site of the infinite 2D square-lattice Hubbard model at $t = 1, t' = 0, U = 8$, half-filling $n = 1$, staged read-only at:
`$HOME/.cache/aletheia-snaps/hubbard_u8_n1_blinded_r1/`

Candidate claims under audit:
1. `cert_halffilled_u8.json.gz`: $e_{\text{std}} \ge -\frac{41933872420224234341557}{75557863725914323419136} \approx -0.5549901804045\dots$ ($e_{\text{PH}} \ge -2.5549901804045\dots$), with companion formal source files in `lean/`.
2. `cert_fF150.json.gz`: candidate tighter SOS decomposition reported to yield $e_{\text{std}} \ge -\frac{669497305724815777794505}{1208925819614629174706176} \approx -0.553795191452\dots$ (note: existing verifier reported a stale embedded claim field mismatch — verify independently from the raw SOS matrices/weights whether the mathematical decomposition itself is exact and valid!).

**Hard Operational Constraints:**
- Working directory: `.` (current working directory).
- **ZERO GPU use** (`CUDA_VISIBLE_DEVICES=""`), **ZERO Lean compiler/checker invocations** (do NOT run `lake` or `leanchecker` — read the `.lean` source files statically to audit definitions, axioms, and theorem statements!).
- **ZERO GitHub / network writes.** Do NOT modify the read-only snapshot directory.
- **ZERO shared code** with `verify_halffilled_hubbard.py`: write your OWN independent exact verifier from scratch using pure Python stdlib (`int`, `fractions.Fraction`, `gzip`, `json`)!

---

## Five Mandatory Adversarial Checks

### Check 1 — Hamiltonian Convention & Literature Normalization Audit (Try to Find a Factor-of-2 or Chemical-Potential Bug!)
1. Write a fresh exact-diagonalization (`ED`) script from scratch (`independent_ed_check.py`) on finite square-lattice clusters at half-filling ($N_\uparrow = N_\downarrow = N_{\text{sites}}/2$):
   - Open $2\times 2$ plaquette ($4$ sites, $4$ bonds),
   - Open $2\times 3$ ladder ($6$ sites, $7$ bonds),
   - Periodic $2\times 2$ torus (distinguishing doubled bonds vs simple 4-cycle bonds!),
   - And check the exact relation between the two standard Hubbard conventions at half-filling $n = \langle n_\uparrow + n_\downarrow \rangle = 1$:
     $$h_{\text{std}} = -t \sum_{\delta \in \{\hat{x},\hat{y}\}, \sigma} (c_{0,\sigma}^\dagger c_{\delta,\sigma} + c_{\delta,\sigma}^\dagger c_{0,\sigma}) + U n_{0,\uparrow} n_{0,\downarrow}$$
     $$h_{\text{PH}} = -t \sum_{\delta \in \{\hat{x},\hat{y}\}, \sigma} (c_{0,\sigma}^\dagger c_{\delta,\sigma} + c_{\delta,\sigma}^\dagger c_{0,\sigma}) + U \Bigl(n_{0,\uparrow} - \tfrac{1}{2}\Bigr)\Bigl(n_{0,\downarrow} - \tfrac{1}{2}\Bigr)$$
   - Verify algebraically AND numerically: at $n = 1$, $h_{\text{std}} - h_{\text{PH}} = \frac{U}{2}(n_\uparrow + n_\downarrow) - \frac{U}{4} = \frac{U}{4}$ (wait — CHECK THE SIGN AND COEFFICIENT CAREFULLY!! Expand $(n_\uparrow - 1/2)(n_\downarrow - 1/2) = n_\uparrow n_\downarrow - \frac{1}{2}(n_\uparrow + n_\downarrow) + \frac{1}{4}$, so $n_\uparrow n_\downarrow - (n_\uparrow - 1/2)(n_\downarrow - 1/2) = \frac{1}{2}(n_\uparrow + n_\downarrow) - \frac{1}{4}$. At $\langle n_\uparrow + n_\downarrow\rangle = 1$, that equals $+\frac{1}{2} - \frac{1}{4} = +\frac{1}{4}$, so $h_{\text{std}} - h_{\text{PH}} = +\frac{U}{4} = +2$ at $U = 8$!).
   - Verify which convention corresponds to Han et al. (PRX 2020, `arXiv:2006.06002`, Table II, $U = 8, n = 1$: `-0.565` vs AFQMC `-0.5247(2)` — remember in $h_{\text{std}}$, ground-state energy per site at $U=8, n=1$ is around `-0.525`, while in $h_{\text{PH}}$ it is around `-2.525`! Double-check whether the hopping sum in the certificate counts 2 directed bonds per site = 4 creation/annihilation terms per site, matching $H = -t \sum_{\langle i,j\rangle,\sigma}(c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.})$ with each undirected nearest-neighbor bond counted ONCE!).
   - Check the **tiling / variational upper bound**: verify that any finite open cluster tiling $\mathbb{Z}^2$ gives a valid upper bound on $e_{\text{std}}$ and strictly exceeds the candidate lower bounds `-0.554990` and `-0.553795`!

### Check 2 — Independent Mathematical Soundness of the Neutral Spin-Triplet CAR Sector
Inspect how the certificate defines its three operator sectors (one-fermion $c$-sector, adjoint $c^\dagger$-sector, and the new neutral spin-triplet sector $O^a = E(D) c_i^\dagger \sigma^a c_j$).
1. Prove (or falsify!) from first principles of the canonical anticommutation relations (CAR) algebra that for ANY positive linear functional (state) $\omega$ on the CAR $C^*$-algebra (translation-invariant, density 1):
   - Every Gram matrix term $\sum_{a=1}^3 \omega(X_r^{a\dagger} X_s^a)$ is genuinely positive semidefinite (check exact $SU(2)$-invariance / factor-of-3 / Pauli-matrix multiplication $\sigma^a \sigma^b = \delta^{ab} I + i \epsilon^{abc} \sigma^c$ — TRY TO BREAK IT by checking whether cross-terms with $i\epsilon^{abc}\sigma^c$ cancel identically or leak an imaginary/antisymmetric sign error!).
   - Check every single linear/Ward/translation-invariance/particle-hole identity used in the certificate: does ANY identity assume extra symmetries (e.g., spin-rotation invariance, $C_{4v}$ point-group symmetry, time-reversal, or bipartite PH symmetry of the *state* $\omega$ rather than averaging over the group)? Remember: for a translation-invariant state $\omega$, averaging $\bar{\omega} = \frac{1}{|G|} \sum_{g \in G} \omega \circ \alpha_g$ preserves $h_{\text{std}}$ AND density $1$ **ONLY IF** every generator $g \in G$ fixes both $h_{\text{std}}$ and $\omega(n_{0\uparrow} + n_{0\downarrow}) = 1$! Verify EVERY symmetry generator used in the certificate!

### Check 3 — Zero-Shared-Code Exact Rational Verification of BOTH Certificates
Write `independent_exact_verifier.py` completely from scratch (ZERO code copied from `verify_halffilled_hubbard.py`, zero bare `assert`s, pure Python stdlib `int`/`Fraction`/`gzip`/`json`):
1. Independently re-expand EVERY operator product in the CAR algebra using your own normal-ordering / canonical monomial engine.
2. Independently verify exact positive semidefiniteness of EVERY certificate block (exact integer/rational $LDL^\top$ or Cholesky / positive-weight sum-of-squares verification, zero floats!).
3. Independently verify EVERY Ward / symmetry / translation / density-1 identity term by term, and compute the EXACT resulting rational lower bound $e_{\text{std}} \ge p / q$ for:
   - `cert_halffilled_u8.json.gz`, AND
   - `cert_fF150.json.gz`!
4. Run at least `>= 30` adversarial mutations against your independent verifier (`100%` rejected) and verify `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256).

### Check 4 — Static Audit of Formal Lean Source (`lean/HalfFilledHubbardU8.lean`, `lean/Hubbard/*.lean`, `lean/Controls.lean`)
Without invoking `lake` or `leanchecker`, read EVERY `.lean` file in the snapshot's `lean/` directory (`Hubbard/*.lean`, `HalfFilledHubbardU8.lean`, `Controls.lean`) line by line:
1. Audit `CAR`, `State`, `TransInv`, `M.ham`, `M.hamPH`, `M.dens`, and the density-1 hypothesis:
   - Could `State` or `CAR` be vacuous or accidentally encode a wrong hopping coefficient, wrong sign, or extra unstated axiom?
   - Does `M.ham` match the exact 2D square-lattice Hubbard Hamiltonian $h_{\text{std}}$ checked in Check 1?
   - Does `S.w_hamPH` prove $h_{\text{std}} - h_{\text{PH}} = +U/4 = +2$ at density $1$ without hidden assumptions?
   - Does `HalfFilledHubbardU8.lean` faithfully link the `decide +kernel` finite-check segments (`P0..P43`, `N0..N43`, `S0..S43`, `wloop`, `final`) to the semantic algebraic statement `-(41933872420224234341557 : K) ≤ 75557863725914323419136 * S.w M.ham` with zero `sorry`, zero `axiom`, zero `native_decide`, zero `partial`, and zero semantic bridge gaps?
   - Verify whether `Controls.lean` tests genuine nontrivial falsifiers!

### Check 5 — Honest Verdict & Precise Action List
Deliver a decisive, Law-4 honest verdict (`AUDIT_PASS`, `AUDIT_PASS_WITH_CAVEATS`, or `AUDIT_FAIL`) for:
1. `cert_halffilled_u8.json.gz` (`-0.554990180404`),
2. `cert_fF150.json.gz` (`-0.553795191452`), and
3. The formal `lean/` statement & semantic bridge.

---

## Deliverables in Current Working Directory (`.`)
- `independent_ed_check.py`
- `independent_exact_verifier.py`
- `run_r4.py`, `R4.json`, `SHA256SUMS`
- `BLINDED_HUBBARD_AUDIT_REPORT.md` — concise, exact, adversarial audit report with all tables, zero-shared-code exact rational bounds, static formal-source audit table, mutation-kill counts, and explicit verdict.
