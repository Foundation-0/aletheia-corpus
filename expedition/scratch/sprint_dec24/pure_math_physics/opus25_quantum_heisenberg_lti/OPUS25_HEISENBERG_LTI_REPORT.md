# Exact-rational thermodynamic-limit bounds for 2D spin-1/2 Heisenberg antiferromagnets

**Convention.** S = σ/2, H = Σ J_ij S_i·S_j, J₁ = 1. A singlet bond has energy −3/4, a triplet +1/4.
In the σ·σ convention every energy is four times larger. All energies are per site, and e₀ denotes the
ground-state energy per site in the thermodynamic limit.

## 1. Results

Every number in the "bound" columns is proved by a JSON certificate that `verify_heisenberg_lti.py`
checks with integers and fractions only. Decimals in this section are exact unless marked ≈.

### 1.1 Lower bounds

"Orbits" is the number of lattice orbits of spin-product monomials whose sum rule is checked. "Blocks"
counts symmetry blocks in the middle S^z space.

| System | Certificate | e₀ ≥ | Decimal | Sites | Orbits | Blocks | Max dim | Tag |
|---|---|---|---|---|---|---|---|---|
| square J₂=0 | `square_J2_0p0_b16` | −3471839/5000000 | −0.6943678 | 16 | 324 | 8 | 1709 | N0 |
| square J₂=1/4 | `square_J2_0p25_b16` | −184563/312500 | −0.5906016 | 16 | 324 | 8 | 1709 | N1 |
| **square J₂=1/2** | `square_J2_0p5_b16` | **−159417/312500** | **−0.5101344** | 16 | 324 | 8 | 1709 | N1 |
| square J₂=11/20 | `square_J2_0p55_b16` | −1009067/2000000 | −0.5045335 | 16 | 324 | 8 | 1709 | N1 |
| square J₂=3/5 | `square_J2_0p6_b16` | −2521953/5000000 | −0.5043906 | 16 | 324 | 8 | 1709 | N1 |
| square J₂=1 | `square_J2_1p0_r44` | −7698361/10000000 | −0.7698361 | 16 | 7 | 10 | 1632 | N1 (weak) |
| kagome | `kagome_k14` | −915439/2000000 | −0.4577195 | 14 | 251 | 4 | 868 | N0 |
| triangular | `triangular_t14` | −58359/100000 | −0.58359 | 14 | 143 | 8 | 460 | N0 |
| chain J₂=0 | `chain_J2_0p0_13site` | −279623/625000 | −0.4473968 | 13 | 281 | 2 | 868 | N0 |
| chain J₂=1/2 | `chain_J2_0p5_majumdar_ghosh_3site` | −3/8 | −0.375 | 3 | 2 | 2 | 2 | N0 (sharp) |

Weaker auxiliary certificates, kept as independent tests and for the mutation suite:

| System | Certificate | e₀ ≥ | Decimal | Sites | Orbits | Blocks | Max dim |
|---|---|---|---|---|---|---|---|
| square J₂=1 | `square_J2_1p0_b16` | −7705733/10000000 | −0.7705733 | 16 | 8 | 8 | 1709 |
| square J₂=1/2 | `square_J2_0p5_aux_diamond13_6spin` | −5175551/10000000 | −0.5175551 | 13 | 275 | 5 | 424 |
| kagome | `kagome_aux_star12` | −2322261/5000000 | −0.4644522 | 12 | 6 | 8 | 131 |
| chain J₂=0 | `chain_J2_0p0_aux_8site` | −4563867/10000000 | −0.4563867 | 8 | 5 | 4 | 23 |

The J₂=1 certificates use 2-spin gauge terms only. The other `b16`, `k14`, `t14` and 13-site chain
certificates also use 4-spin terms, and the diamond uses 4- and 6-spin terms.

### 1.2 Two-sided exact brackets for the square-lattice J₁–J₂ model

| J₂ | e_LB | e_UB | Upper fraction | Width |
|---|---|---|---|---|
| 0 | −0.6943678 | −0.5743254 | −2871627/5000000 | 0.1200424 |
| 1/4 | −0.5906016 | −0.5187188 | −1296797/2500000 | 0.0718828 |
| 1/2 | −0.5101344 | −0.4690973 | −4690973/10000000 | 0.0410371 |
| 11/20 | −0.5045335 | −0.4603138 | −2301569/5000000 | 0.0442197 |
| 3/5 | −0.5043906 | −0.4520883 | −4520883/10000000 | 0.0523023 |
| 1 | −0.7698361 | −0.5014150 | −100283/200000 | 0.2684211 |

The upper ends are simple product states of 4×4 tiles. They are far from the best variational energies
and serve only to close the bracket with exact arithmetic. For the other lattices the verifier uses the
elementary upper bound −3/8 (a product of nearest-neighbour singlets).

### 1.3 Comparison with other work

"Floating-point SDP" values are for the 10×10 torus and are not exact certificates. Estimates are not
bounds. Sources and caveats are in `PRIOR_ART_HEISENBERG_LTI.md`.

| System | This work | Elementary cluster bound | Sharpest other lower bound found | Difference | Variational / estimate | Gap to it |
|---|---|---|---|---|---|---|
| square 0 | −0.6943678 | −0.75 (Anderson star) | −0.6735290 (TL, posted) | 0.0208388 weaker | ≈ −0.6694419 (QMC, TL) | ≈ 0.02493 |
| square 1/4 | −0.5906016 | −0.875 | none found | – | none collected | – |
| square 1/2 | −0.5101344 | −0.75 | −0.510813 (SDP, 10×10) | 0.0006786 tighter | −0.497629(1) (10×10); ≈ −0.4968 (TL) | ≈ 0.0125; 0.0133 |
| square 11/20 | −0.5045335 | −0.825 | −0.504854 (SDP, 10×10) | 0.0003205 tighter | ≈ −0.4863 (TL) | ≈ 0.0182 |
| square 3/5 | −0.5043906 | −0.9 | −0.505984 (SDP, 10×10) | 0.0015934 tighter | −0.47604 (10×10) | ≈ 0.0284 |
| square 1 | −0.7698361 | −1.5 | −0.717637 (SDP, 10×10) | 0.0521991 weaker | −0.69636 (10×10) | ≈ 0.0735 |
| kagome | −0.4577195 | −0.5 (triangle) | −0.446080 (TL, posted) | 0.0116395 weaker | ≈ −0.4386(5) (TL) | ≈ 0.0191 |
| triangular | −0.58359 | −0.75 (triangle) | −0.568440 (TL, posted) | 0.015150 weaker | ≈ −0.5513 (TL) | ≈ 0.0323 |
| chain 0 | −0.4473968 | – | exact 1/4 − ln 2 ≈ −0.4431472 | ≈ 0.00425 weaker | same | ≈ 0.00425 |

No number could be taken from Barthel–Hübener 2012 for this table: the paper shows its 2D bounds only
graphically.

**What is and is not claimed.**

* The J₂ > 0 square-lattice bounds are tagged N1: no rigorous thermodynamic-limit number was found for
  them. At J₂ = 0.5, 0.55 and 0.6 they are also slightly tighter than the best floating-point SDP values
  found for the 10×10 torus, where they hold too (Theorem 1).
* At J₂ = 0 and for kagome, triangular and chain, stronger bounds exist. Those certificates are N0.
* The J₂ = 1 bound is weak, because only 2-spin gauge terms were optimised there.
* The cluster method itself is not new.

## 2. The decomposition theorem

**Setting.** Λ is the chain, square, triangular or kagome lattice, embedded in Z or Z²; P is its translation
group and c the number of sites per unit cell (c = 3 for kagome, otherwise 1). G₀ is the point group used
(order 2 for the chain, 8 for square, 12 for triangular and kagome). A *monomial* is a finite set
m = {{i₁,j₁},…,{i_r,j_r}} of pairwise disjoint site pairs, standing for the operator
Π_k S_{i_k}·S_{j_k}; its factors commute. The space group acts on monomials. For an orbit O let ν_O be the
number of members of O per unit cell. Let J_O = J₁ or J₂ if O is the corresponding bond orbit, else 0.

**Theorem 1.** Let C ⊂ Λ be a finite cluster and W = Σ_m w_m m a real combination of non-empty monomials
supported on C such that

  (★) Σ_{m∈O} w_m = ν_O J_O for every orbit O.

If W ≥ c·e on (C²)^{⊗C}, then for every periodic lattice Λ_N = Λ/P′, with P′ ⊂ P a finite-index subgroup
such that every image gC (g ∈ G₀) maps injectively into Λ_N,

  H_N ≥ N e,  that is  E₀(N)/N ≥ e.

*Proof.* Fix a monomial m′ of an orbit O and a member m ∈ O. The number of pairs (g,t) ∈ G₀ × P with
τ_t g m = m′ does not depend on m or m′; it is the order s_O of the stabiliser of m′ in the space group,
which is finite because m′ is a finite set. Counting orbit members per unit cell gives ν_O = |G₀|/s_O
(orbit–stabiliser). So in the formal sum Σ_g Σ_t τ_t g(W) the coefficient of m′ is
s_O Σ_{m∈O} w_m = s_O ν_O J_O = |G₀| J_O. Hence, as an identity between formal sums over the infinite lattice,

  (1/|G₀|) Σ_{g∈G₀} Σ_{t∈P} τ_t g(W) = Σ_O J_O Σ_{m∈O} m = H.

Now reduce modulo P′. By injectivity each gC becomes |C| distinct sites of Λ_N, so gW becomes an operator
unitarily equivalent to W, tensored with the identity on the other sites. The sum over t becomes a sum over
P/P′, which has N/c elements, and the right-hand side becomes the periodic Hamiltonian H_N. Therefore

  H_N = (1/|G₀|) Σ_{g∈G₀} Σ_{t∈P/P′} τ_t g(W) ≥ (1/|G₀|)·|G₀|·(N/c)·c e = N e.  ∎

Periodic rectangles need no rotation symmetry: only gC, not Λ_N, is rotated. The 16-site cluster `b16`
(rows of 4, 4, 4, 2, 2 sites) embeds in every L×L torus with L ≥ 5, and the 4×4 square in every one with
L ≥ 4.

**Scope of "all finite N".** The bound holds for every periodic lattice into which the cluster embeds. It is
not claimed for smaller tori, where the reduced operator is undefined, nor for open boundaries, whose energy
per site carries an O(boundary/N) correction. Neither restriction affects the limit.

**Corollary 1 (thermodynamic limit).** e₀ = lim E₀(N)/N exists along periodic L×L lattices and e₀ ≥ e.

*Proof.* Cut a large box into ℓ×ℓ boxes. Removing the bonds between boxes changes the energy by at most
(number of removed bonds)·max|J|·3/4, which is O(1/ℓ) per site; the same holds for wrap-around bonds. So the
energies per site are Cauchy and the open and periodic limits agree. For large L the cluster embeds and
Theorem 1 applies. ∎

**Corollary 2 (all J₂ between certified points).** If W_a, W_b on the same cluster satisfy Theorem 1 at couplings
a, b with constants e_a, e_b, then (1−λ)W_a + λW_b satisfies it at (1−λ)a + λb with (1−λ)e_a + λe_b.
So the piecewise-linear interpolation of the lower bounds in 1.1 is a rigorous lower bound for **every**
J₂ ∈ [0,1]. (For different clusters use concavity of e₀ in J₂, a limit of minima of functions affine in J₂.)
For example e₀(2/5) ≥ (2/5)(−0.5906016) + (3/5)(−0.5101344) = −0.54232128.

**Applying it to each lattice.**

| Lattice | Coordinates and sites | c | Bonds per unit cell (ν_O) |
|---|---|---|---|
| chain | Z | 1 | J₁: 1, J₂: 1 |
| square | Z² | 1 | J₁: 2, J₂ (diagonals): 2 |
| triangular | Z², neighbours ±(1,0), ±(0,1), ±(1,−1) | 1 | 3 |
| kagome | the same Z² without points having both coordinates even; P = (2Z)² | 3 | 6 |

The verifier computes ν_O itself from the stabiliser count; it does not read it from the certificate.

**How (★) is checked.** Certificates store W through swaps P_ij = 2 S_i·S_j + 1/2 of disjoint pairs:
W = (1/D)(c_I + Σ_k c_k Π_{(i,j)∈π_k} P_ij) with integers c_k, c_I. The verifier expands every product into
monomials with rational coefficients, reduces each monomial to a canonical representative under the space
group, and compares every orbit sum with ν_O J_O. The identity coefficient must be 0. Matching coefficients
suffices; linear independence of the monomials is not needed.

As a separate check, `--torus-check` sums all translated and rotated copies of W on a concrete torus, applies
the sum to explicit basis states, and compares the result with H built from the bond list. It does no orbit counting.

**Elementary plaquette bound used in 1.3.** On the square lattice H = Σ_plaquettes (½ Σ_edges + J₂ Σ_diagonals)
S·S, with one plaquette per site. Let S₁₃, S₂₄ be the spins of the two diagonals. If both are 1, the
minimum is −1 + J₂/2; if one is 0, it is −J₂/2; if both are 0, it is −3J₂/2. For J₂ ≥ 0 this gives
e₀ ≥ min(−1 + J₂/2, −3J₂/2).

## 3. Reducing positivity to small blocks

**Lemma 2 (middle S^z space suffices).** Let W commute with total spin, let n = |C|, and let m₀ = 0 for n even,
1/2 for n odd. If W ≥ e on the space S^z = m₀, then W ≥ e everywhere.

*Proof.* From [S⁺,S⁻] = 2S^z one has S⁺S⁻ = S² − (S^z)² + S^z, and S² = S⁻S⁺ + (S^z)² + S^z ≥ m² + m on the
space S^z = m. So for a unit vector ψ with S^z ψ = mψ, ‖S⁻ψ‖² = ⟨S²⟩ − m² + m ≥ 2m. If m > 0 and Wψ = λψ, then
S⁻ψ ≠ 0 is an eigenvector with the same λ and S^z = m−1. Repeating, λ occurs at m₀. (For n odd, m runs over
half-integers and the descent stops at 1/2.) Negative m follows by the global spin flip, which commutes
with W. ∎

W is a combination of permutations of tensor factors, so it commutes with total spin by construction. The
verifier additionally evaluates [S⁺,S⁻] = 2S^z on all basis states of 1 to 6 spins, and [W,S⁻] = 0 on all basis
states (n ≤ 8) or on four explicit states (n > 8).

**Spatial symmetry.** Let G be the listed group of cluster permutations. The verifier checks that each one is
the restriction of a lattice symmetry and that G is closed. Orbit representatives are expanded over G, so W is
G-invariant by construction. For an elementary abelian subgroup K ⊂ G and each real character χ of K
(combined with the ± eigenvalue of the spin flip when n is even), the vectors
v_a = Σ_{g} χ(g) g|s_a⟩, one for each compatible orbit of basis states, span the χ-sector.
Vectors from different orbits have disjoint supports, so the block of W in this basis is an integer matrix
up to one common factor.

When G has order 8 (the dihedral group of the square), the four real one-dimensional characters of G are used,
together with one character χ of a four-element subgroup that is not invariant under conjugation. The conjugate character gives a unitarily
equivalent block, so this block is checked once and counted twice.

Completeness is checked, not assumed:

1. every χ is tested to be multiplicative;
2. any two sectors are orthogonal because some common group element has different characters on them;
3. the dimensions, with multiplicity, add up to that of the S^z = m₀ space.

So W ≥ c·e on the whole space follows from positivity of all blocks. For 16 sites the middle space has
dimension 12870 and the largest block 1709.

## 4. Exact positivity

Let e = c·e_LB and D·e = p/q in lowest terms. The verifier forms the integer matrix of
q(Σ c_k π_k + c_I) − p on each sector, i.e. qD(W − e) in the orbit basis, then rescales each basis vector by a positive integer
so that the vector lengths are nearly equal. This is a congruence and preserves the signs of the eigenvalues.

**Blocks of dimension ≤ 24: rational LDLᵀ.** Exact elimination over fractions gives A = LDLᵀ with L unit lower
triangular. The verifier requires every D_jj ≥ 0 (and a zero column when D_jj = 0), then multiplies LDLᵀ back
and compares it with A entry by entry.

**Larger blocks: integer Cholesky with a dominated remainder.** Scale A by a positive integer so that its
diagonal lies below 2⁶⁰, and let σ = n·2²⁹ for block size n.

**Lemma 3.** Let U be an integer upper-triangular matrix with positive diagonal and A − σI = UᵀU + R exactly,
with R_jj ≥ 0 and Σ_{i≠j}|R_ij| ≤ σ for every j. Then A ≥ 0.

*Proof.* A = UᵀU + (σI + R). The matrix σI + R is symmetric with diagonal entries at least σ ≥ Σ_{i≠j}|R_ij|,
so it is diagonally dominant and positive semidefinite. ∎

U is built row by row. With exact residuals d_j (diagonal) and x (off-diagonal), take
u_j = ⌊√d_j⌋ by integer square root, requiring d_j > 0, and U_ji the nearest integer to x/u_j by floor division.
Then R_jj = d_j − u_j² ≥ 0 and |R_ji| ≤ ⌊(u_j+1)/2⌋. The verifier sums these bounds for each row and
compares them with σ. Equivalently UᵀU = LD′Lᵀ with D′ = diag(U)² > 0.

*Machine words.* Rows are packed into one large integer with 64-bit slots, so residuals are computed modulo 2⁶⁴
per slot. Afterwards the verifier checks Σ_k U_ki² < 2⁶² for every column. By Cauchy–Schwarz every partial sum
of U_ki U_kj is then below 2⁶² in absolute value; with |A_ij| < 2⁶¹ and σ small, the true residuals lie
inside (−2⁶³, 2⁶³) and equal the computed ones.

The Cholesky blocks prove A ≥ 0, which is all Theorem 1 needs. No strict inequality e₀ > e_LB is claimed.

### 4.1 Rounding of the numerical solutions, and the repaired margin

The gauge coefficients came from a floating-point optimisation that plays no role in the proof. They are
rounded to integers over D = 12·2²⁴ (or 60·2²², so that 11/20 and 3/5 are representable). One
coefficient of each lattice orbit is then solved exactly from (★), and e_LB is lowered by a small margin.

Three earlier 16-site files were rejected with "block not positive". Their margin had been computed for an
earlier verifier version with a smaller shift σ. The shift costs about (n/2³¹)·(largest diagonal entry
of W − e), and the integer length rescaling can cost a further factor of up to 9/8. The margin now uses 1.2 times the shift
cost plus 2·10⁻⁸, about 10⁻⁶ in total. The verifier was not relaxed. The rejected files were replaced.

## 5. Exact variational upper bounds

**Theorem 4.** Let ψ be a real vector on a 4×4 tile with S^z = 0, invariant under the global spin flip, and let
H_tile contain the J₁ and J₂ bonds inside the tile. Then
e₀(J₂) ≤ ⟨ψ|H_tile|ψ⟩ / (16⟨ψ|ψ⟩).

*Proof.* Tile an L×L torus, L a multiple of 4 and L ≥ 8, with copies of ψ. Flip invariance gives ⟨S_i^z⟩ = 0,
and S^z ψ = 0 gives ⟨S_i^±⟩ = 0. For a bond between different tiles ⟨S_i·S_j⟩ = ⟨S_i⟩·⟨S_j⟩ = 0. So the energy is
(L²/16) times the tile energy, and E₀(N)/N is at most the stated value. Let L → ∞. ∎

The certificates list integer amplitudes on orbits of basis states under the spin flip, the two reflections and
the transposition. The verifier expands the orbits, evaluates the quotient as a fraction, and compares it with
the claimed value.

The bound −3/8 for the other lattices is the same argument with singlets on a nearest-neighbour dimer covering.

## 6. Verification

Requires Python 3 with the standard library only. From the directory containing the files:

```
sha256sum -c SHA256SUMS
python3 -I -B verify_heisenberg_lti.py               # all certificates
python3 -I -B verify_heisenberg_lti.py --torus-check # independent bookkeeping check
python3 -I -B -W error mutate_heisenberg_lti.py      # source audit and mutation suite
```

`--jobs=1` runs without worker processes. The exit code is 0 only if every file is accepted.

### 6.1 Parity of three interpreter modes

| Command | Exit | stderr | Wall time |
|---|---|---|---|
| `python3 -I -B verify_heisenberg_lti.py` | 0 | empty | 53.0 s |
| `python3 -I -O -B verify_heisenberg_lti.py` | 0 | empty | 46.2 s |
| `python3 -I -B -W error verify_heisenberg_lti.py` | 0 | empty | 58.1 s |

Standard output was byte-identical in all three runs and is saved as `verification.txt`:

SHA-256 `6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52`

The three runs were made one after another, each with 8 worker processes, on a shared 16-thread CPU that was also
running other work, so the times are indicative. The largest single process used 191 MB of
resident memory; that is per process, not the total of all workers. Result: 20 of 20 files verified (14 lower, 6 upper bounds).

The torus check accepted all 14 lower-bound certificates.

### 6.2 Mutation audit

`mutation_audit.txt` holds the full output.

* **Source audit:** no float literal, true division, `assert` statement, or import beyond
  `hashlib, json, os, sys, fractions, math` in the verifier; the mutation script is clean as well.
* **Controls:** all 20 unmutated certificates are accepted, so a verifier that rejects everything would fail.
* **Mutants:** 242 distinct mutants touching all 20 files; 242 rejected, 0 survivors.

Each lower-bound file is attacked by raising e_LB by 2·10⁻⁵, by changing or deleting single coefficients,
by changing the identity term or J₁, by moving a site, and, where possible, by a zero-sum gauge move that
keeps (★) and so tests positivity alone. Further mutants damage the verifier at run time: dropped or
doubled symmetry sectors, a wrong character, broken spin symmetry, altered matrix entries, a removed shift.
One of these (corrupted group law) is stopped by a lookup error rather than an explicit check; the verifier
reports such errors as FAIL.

## 7. Limitations

1. The bounds are limited by cluster size. The remaining gap to numerical estimates is about 0.013 at
   J₂ = 1/2 and larger elsewhere.
2. The gauge coefficients are not fully optimised. The optimiser's own (uncertified) model values suggest that
   the same cluster with 4-spin terms could gain at most about 5·10⁻⁵ at J₂ = 1/2, but up to about
   8·10⁻⁴ at J₂ = 0.55 and 5·10⁻⁴ at J₂ = 0.6. At J₂ = 1 no 4-spin solution was completed.
3. The verifier is a Python program and has not itself been formally verified. Trust rests on its source, the Python
   integer implementation, and the arguments above.
4. The comparison with prior work covers what a search on 2026-12-30 found. Third-party certificates were not re-run.
