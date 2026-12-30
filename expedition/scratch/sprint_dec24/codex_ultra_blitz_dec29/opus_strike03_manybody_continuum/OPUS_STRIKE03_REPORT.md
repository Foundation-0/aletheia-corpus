# Reflection-cone energy bounds, a sixth-order entropy budget, and charged area with several fields

**Strike 3 · 29 December 2026 · extends Door 80 and META-05**

## 1. Results

### 1.1 Thermodynamic-limit lower bounds (energy per site)

| Model | Door 80 lower bound | New exact lower bound | Gain | Ceiling of this torus (float) | Tag |
|---|---:|---:|---:|---:|:--|
| J₁–J₂, J₂/J₁ = 1/2 | −0.53273969 | **−10451/20000 = −0.52255** | 0.01018969 | ≈ −0.522525 | N0 |
| Hubbard U = 8, n = 1 | −0.76892250 | **−517073/800000 = −0.64634125** | 0.12258125 | ≈ −0.6463408 | N0 |
| Square Heisenberg | −0.68968807476 | **−4307/6250 = −0.68912** | 0.00056807476 | ≈ −0.689112 | N0 |
| Kagome | −0.46647072 | not attempted | — | — | — |
| Hubbard U = 8, n = 7/8 | −1.0724884625 | **not improved** (this method gives −1.14634125) | — | — | — |

Three of the flagship rows are strictly improved. Two of them (J₁–J₂ and square) are on the priority list. Each new number is
backed by integer matrices whose positivity is checked with strictly positive rational pivots and no floating point.

**Where these stand against the literature quoted in Door 80.** All three are N0.

* Square: weaker than the preprint value −0.678874405 (6×6 torus). The gain over Door 80 is small.
* Hubbard n = 1: weaker than Han's numerical bootstrap value −0.565.
* J₁–J₂: the 10×10 SDP value −0.510813 is numerically higher. It is a floating-point result on a finite torus.
* No priority is claimed for the cone certificate. The ingredients (Lieb's spin-reflection positivity, Kennedy–Lieb–Shastry matrix
  ordering, the flux-phase theorem, Collatz–Wielandt bounds) are classical. A short search did not settle whether this exact
  packaging has appeared, so novelty of the method is **undetermined**.

### 1.2 Entropy and area

| Statement | META-05 | Here | Tag |
|---|---|---|:--|
| Entropy budget | e²/2 + e⁴/36 ≤ D_T | **e²/2 + e⁴/36 + e⁶/270 + e⁸/2500 ≤ D_T** | N0 |
| Sixth-order constant | — | 1/270 is best possible, already on 3 atoms in 1 step; 1/30 fails there | N0 |
| Charged area | one Maxwell field, λ ≥ 0 | N fields, all λ ≥ s − 1 (includes Λ > 0), equality attained | N0 |

The constants 1/270 and the stronger eighth-order 221/340200 are due to Topsøe (2001). What is added here is a short sum-of-squares
proof with a smaller eighth-order term, the transfer to the reverse-corrected multi-step budget, and exact atom counts.

## 2. How the lower bounds work

Door 80 subtracts translated local kernels. Its own obstruction table shows that retuning those supports cannot help much
(at J₂/J₁ = 1/2 the 12-site support is within 0.0042 of its ceiling). The bounds here use a different route in three steps.

**Step 1 — from a finite torus to the bulk.** Take an even number m ≥ 4 of columns. Between adjacent columns the coupling is
(J_h − 2g) S_y·S'_y + g (S_y+S_{y+1})·(S'_y+S'_{y+1}), with nonnegative coefficients when J_h ≥ 2g ≥ 0. Rotate every second column by π about
the y-axis. Expanding the thermal trace in crossing terms gives Z_m = Tr (𝒲𝒲†)^{m/2}, where 𝒲 is the one-column kernel. For a
nonnegative spectrum Tr Kᵏ ≤ (Tr K)ᵏ, so Z_{km} ≤ Z_mᵏ and the energy per site of the bulk is at least that of the m-column torus. Repeat in the
other direction, which needs J_v ≥ 2g. This is the transfer argument already quoted in Door 80 (Patel; Zhang–Paul).

**Step 2 — the torus ground state as a positive matrix.** Cut the torus into mirror halves. A state becomes a matrix W on one half and
the Hamiltonian becomes
𝓗(W) = hW + Wh − Σ J_{ii'} Σ_a S^a_i W S^a_{i'}.
The matrix J_{ii'} is positive semidefinite, so the last map is completely positive and a ground state X ⪰ 0 exists.

> **Cone bound.** If W ≻ 0 and 𝓗(W) − lW ⪰ 0, then the ground energy is at least l.
> *Proof.* E·Tr(XW) = Tr(X 𝓗(W)) ≥ l·Tr(XW), and Tr(XW) > 0. ∎

This is a Collatz–Wielandt bound on the cone of positive matrices. It needs no sign rule, so it covers the frustrated point g = 1/2. A
24-site problem becomes exact positivity of matrices of size at most 924.

**Step 3 — an exactly checkable certificate.** The search solves (𝓗 − l)W = I in floating point and rounds W to integers. The checker verifies
in integers that every row of 𝓗(W) − lW − I has absolute sum below 1, so the residual is positive definite. It then builds integers L with
4^b W = L Lᵀ + E, where every pivot L_jj² is strictly positive and E is diagonally dominant. In LDLᵀ form D_j = L_jj²/4^b > 0.

### Square lattice: anisotropy as a free parameter

Let e(a) be the bulk energy with couplings 1+a and 1−a along the two axes. It is concave, and even by a quarter turn, so e(0) ≥ e(a). The
4×6 torus is not symmetric between its axes, so its best a is nonzero. At a = 9/200 the certified value is −0.68912. At a = 0 the same torus gives
Door 80's −0.689688. At g = 1/2 this freedom is absent, because J_h, J_v ≥ 2g forces a = 0.

### Hubbard model at half filling

Use the symmetric form with U(n↑−½)(n↓−½).

1. The column argument with fermion parity gives 𝒲_t† = ±𝒲_{−t}: reflection flips the vertical hopping. Hölder's inequality then bounds the
   zero-flux partition function by that of the torus with flux π in every plaquette, antiperiodic for side 0 mod 4. The bulk energy is
   therefore at least the energy per site of the 4×4 flux torus.
2. That torus is the 4-cube with every 4-cycle of flux π, so its hopping matrix satisfies t² = 4I. The checker verifies the gauge equivalence.
3. A particle–hole map on down spins turns the state into a matrix over one-species configurations, with
   𝓗(W) = TW + WT − U Σ_x n̂_x W n̂_x. The cone bound applies. Spin symmetry reduces everything to eight particles, dimension 12870.
4. The 16 translations act linearly at even filling. Five of their characters represent all of them, giving blocks of size at most 870.

The bound covers all particle numbers of the symmetric Hamiltonian, so it also gives e(n) ≥ −0.64634125 − 4(1−n). At n = 7/8 this
is worse than Door 80. The flux costs energy here, and a sharper half-filling bound would need a zero-flux cluster.

### What is and is not machine-checked

* Checked exactly in Python: couplings and mirror symmetry, the residual, all pivots, gauge equivalence, group action, character completeness.
* Proved in Lean: LDLᵀ tile bound, self-duality pairing, the cone bound, Tr Kᵏ ≤ (Tr K)ᵏ on a finite nonnegative spectrum, and e(0) ≥ e(a).
* **Written argument only:** the reflection expansion in Step 1 and its fermionic version. This is the same gap the Door 80 critique flagged for
  its square bound, and all three new rows depend on it. The fermionic sign computation deserves an independent reading first.

## 3. Sixth-order entropy budget

Grouping reduces to a binary pair with reference z. With h = 2z−1, e the one-norm error and u = h+et, D ≥ e²∫(1−t)/(1−u²) dt. Keep
1+u²+u⁴+u⁶ and put v = h + e/3. The integral equals

1/2 + e²/36 + e⁴/270 + e⁶/2500 + ½(v+2e³/135)² + ½v⁴ + v²e²/6 + ½v⁶ + (5/12)v²e²(v+4e/45)² + (127/2430)e⁴(v+60e/889)² + κe⁶,

with κ = 87347/7560945000 > 0. The remainder is a sum of squares for all real v, e. Together with the exact telescope D_T = D₀ + Σ(m_t − b_t):

**e_T²/2 + e_T⁴/36 + e_T⁶/270 + e_T⁸/2500 ≤ D₀ + Σ_{t<T}(m_t − b_t).**

* **Sharpness.** On z = (1−e/3)/2, for e = 1/2, 1/4, …, 1/32, exact log enclosures give D ≤ e²/2 + e⁴/36 + e⁶/270 + e⁸/1000. For any C > 1/270 the bound with C
  therefore fails once e² < 1000(C − 1/270), e ≤ 1/2. The upper estimate holds for every e ≤ 1/2, since |u| ≤ 2e/3 there and (31/40824)·9/8 < 1/1000.
* **Three atoms realise the whole sharp curve.** Swap atoms 1 and 2, use cells {0,1},{2} and masses (½ − 2e/3, ½ + e/3, e/3). One step from matched coarse data gives exactly
  this pair for every rational 0 < e ≤ 3/4. META-05 needed source blocks that grow as e → 0.
* **Minimal counterexample to the naive constant.** At uniform reference the series coefficient is 1/30. Masses (0, ¾, ¼) in the same system give true law (1/4, 3/4),
  prediction (5/8, 3/8), e = 3/4 and D = ¾ log 2 + ¼ log(2/5) ≈ 0.29079. The 1/30 version needs 0.29597. Two atoms never produce a marginal error and zero
  steps give none, so three atoms and one step are both minimal.
* **A larger violation.** The three-cycle 0→1→2→0 started at atom 0 gives after two steps the law (0,1) against (3/4,1/4): e = 3/2, D = log 4 ≈ 1.3863, against 1.6453.

## 4. Charged area with several fields

For N abelian fields with charges (Q_eI, Q_mI), set s = Σ_I (Q_eI² + Q_mI²)/R² and include every field in J. The test function 1 + c²x² works for all fields at once, since each
contributes 2(1−c²)s_I plus its own nonnegative loss. Hence

**(8πJ/A)² ≤ (1+λ−s)(1+λ/3+s)**, with deficit at least 2Y·(sum of losses) in the variables of META-05.

* **Equality on maximal data (K = 0).** With b = c² = X/Y, the fields u_I = q_I(x−ic)/(1−icx) and the META-05 section solve the scalar constraint exactly. Regularity
  only needs λ ≥ −1, and X ≥ 0 already forces λ ≥ s−1. Equality therefore persists for positive cosmological constant. The checker verifies 22 rational families,
  including λ = −1/2 and −1/4.
* **Obstruction 1: charges add in quadrature.** For λ = 0 and charges (2/5, 4/5), equality data have j = 6/5. Replacing s by (Σ|q_I|)² makes the right side negative.
* **Obstruction 2: rigidity.** Equality forces every U_I' to be constant. A neutral extra field a(1−x²) costs exactly a²(8/3 + 8c²/5) > 0.
* **Obstruction 3: field-dependent couplings.** With gauge coupling k, s becomes k s_e + s_m/k ≥ 2√(s_e s_m). For bare s_e = 4 and k = 1/8 regular data exist although 1 + λ − s_e < 0.
  The Maxwell form therefore fails for dilaton-type couplings, where only the product of electric and magnetic charge is bounded.

These are statements about initial data. Whether an evolution reaches equality is open.

## 5. Verification

| Check | Result |
|---|---|
| Python, three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) | byte-identical, empty stderr, see `R4.txt` |
| Exact factorisations | 24 blocks, 9253 strictly positive pivots, largest block 924 |
| — J₁–J₂ / square / Hubbard | 2510 / 2510 / 4070 pivots |
| Largest residual row sum (must be < 1) | 0.000053 / 0.0285 / 0.0084 |
| Entropy trajectories | 936 exact, 534 with nonzero error, budget telescope checked as an identity in logarithms of primes |
| Adversarial mutations | **138 rejected, 0 accepted** |
| Lean 4.37.1, `import Init` only | **29 theorems**, no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` |
| Guarded `lake build` and `leanchecker --fresh` | rc = 0, see `lean_receipt.txt` |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` |

**How to read the mutation count.**

* A claim shifted by ±10⁻⁹ is rejected because the claim must equal the certified rational. It is not rejected as false: each certificate leaves a small
  true margin below the torus energy.
* Raising the energy above the true torus energy is rejected by the arithmetic itself. This is tested on all three headline certificates (+10⁻⁴ per site) and on the 4×4 one.
* The 82 single-entry changes run on the 4×4 calibration certificate, which uses the same code path. The large certificates were not mutated entry by entry.
* Doubling the stored scale leaves a valid certificate by homogeneity, so it is not counted as a mutation.

**Test of the unformalised fermionic step** (floating point, `search/test_fermion_reflection.txt`). On M×2 Hubbard tori with U = 0.5, 4, 8 and M = 2, 4, the canonical flux gave
the lowest energy among all column flux patterns with both boundary signs, and E(4) ≥ 2E(2) held each time. At U = 8, M = 6 the canonical flux again lay below both uniform-hopping cases, and E(6) ≥ 3E(2) held. This supports the argument but does not replace a proof.

The search code and the checker share no code. The checker reads only the integer matrices.

## 6. Attempted and not finished

* **6×6 torus.** The same method with an 18-site half should give about −0.50381 (J₁–J₂) and −0.67887 (square), using published 6×6 energies. The solver ran, but it needed about 15–20 s
  per iteration on the shared CPU and was stopped to stay within the session limit. **No 6×6 bound is certified here.** This is the clear next step.
* The GPU was disabled by the launcher for this session and was not used.
* Kagome has no reflection-positive cut of this type, so it needs a larger local support as Door 80 suggests.

## 7. Files

`verify_opus_strike03_exact.py` (checker), `run_r4.py`, `R4.txt`, `cert_*.json` (integer certificates; `calibration_4x4` serves the mutation tests), `ManyBodyContinuumBounds.lean`,
`lakefile.toml`, `lean-toolchain`, `lean_receipt.txt`, `search/` (floating-point search code, not trusted), `SHA256SUMS`.

Sources for the constants: [Topsøe 2001](https://emis.univie.ac.at/journals/JIPAM/images/044_00_JIPAM/044_00.pdf), [Fedotov–Harremoës–Topsøe 2003](https://dblp.dagstuhl.de/rec/journals/tit/FedotovHT03.html).
Hubbard bootstrap: [Han 2020](https://arxiv.org/abs/2006.06002). Other literature values are quoted from the Door 80 source tables and were not rechecked.
