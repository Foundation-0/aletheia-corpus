# Registry specification sheet: exact lower bounds for the half-filled 2D Hubbard model (t = 1, U = 8, n = 1)

## 1. Claim statement

For the Hubbard model on the infinite square lattice with nearest-neighbour
hopping t = 1, no diagonal hopping, on-site repulsion U = 8 and density
n = 1, every translation-invariant state has energy per site

- e_std >= -41933872420224234341557/75557863725914323419136
  = -0.554990180404505525... (witness A, kernel-proved), and

- e_std >= -669497305724815777794505/1208925819614629174706176
  = -0.553795191452054757... (witness B, independently verified).

With the particle-hole symmetric interaction U (n_up - 1/2)(n_down - 1/2)
the same certificates give e_PH >= -2.554990180404505525... (A) and
e_PH >= -2.553795191452054757... (B). The two forms differ by exactly 2 per
site at n = 1.

## 2. Model

H = -t sum over nearest-neighbour bonds and spins of (c+_is c_js + h.c.)
+ U sum_i n_iup n_idn, on the infinite square lattice, one electron per
site. Neither particle-hole symmetry nor spin rotation symmetry of the
state is assumed. All identities fit in a window of side 9, so the bounds
hold on every periodic L x L torus with L >= 9 and on the infinite lattice.

## 3. Certified values

| quantity | witness A | witness B |
|---|---|---|
| numerator (std) | -41933872420224234341557 | -669497305724815777794505 |
| denominator | 75557863725914323419136 = 2^76 | 1208925819614629174706176 = 2^80 |
| decimal (std) | -0.554990180404505525... | -0.553795191452054757... |
| numerator (PH) | -193049599872052881179829 | -3087348944954074127206857 |
| orbits (fermion + triplet) | 130 + 37 | 150 + 39 |
| gain over Han 2020, K = 7 (-0.565) | +0.010009819595 | +0.011204808548 |
| verification | Lean kernel + two independent exact verifiers | independent exact verifier only |

Literature comparison: Xizhi Han, "Quantum Many-body Bootstrap",
arXiv:2006.06002 (2020), Table 2, K = 7 value -0.565 at U = 8, n = 1;
AFQMC -0.5247(2) (LeBlanc et al., Phys. Rev. X 5, 041041).

## 4. Certificate structure

Sum of squares over orbits of charged operators O = E(D) c_r and
spin-triplet operators T_ab = c+_{i a} E(D) c_{j b} (first pair marked
(i,j), remaining pairs form D, sandwiched dressing), with integer
lower-triangular factors L with positive pivots in the three sectors
O+ O, O O+, T+ T, split into the five D4 irreps.

Multipliers of linear (Pauli) identities, a scale and a density multiplier
complete the certificate. The remainder is bounded rigorously via
|<E(D)>| <= 2^p.

## 5. Verification recipe

Kernel check (Lean 4.37.1, imports Init only), from the study directory:

```
cd lean && lake build
lake env leanchecker --fresh HalfFilledHubbardU8
lake env lean -o .lake/build/lib/lean/Controls.olean Controls.lean
lake env leanchecker --fresh Controls
```

Exact rational checks, from the study directory:

```
python3 -I -B verify_halffilled_hubbard.py
python3 -I -B independent_audit/run_r4.py
sha256sum -c SHA256SUMS
```

Expected results: primary verifier PASS with 80 of 80 mutations rejected;
independent runner byte-identical across the three execution modes with
102 of 102 mutations rejected (51 per certificate); kernel checks exit 0
with axioms limited to propext, Classical.choice and Quot.sound.

## 6. Status labels

- Witness A: proved (kernel) and independently verified. Not yet reviewed
  by a person.

- Witness B: independently verified, no kernel proof yet.

- Both bounds lie below the AFQMC estimate -0.5247(2), as rigorous lower
  bounds must.
