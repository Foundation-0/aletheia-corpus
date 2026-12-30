# Registry Specification Sheet: Exact Lower Bound for the Doped 2D Hubbard Model (t = 1, U = 8, n = 7/8)

## 1. Claim statement

For the Hubbard model on the infinite square lattice with nearest-neighbour hopping t = 1,
on-site repulsion U = 8 and density n = 7/8, every translation-invariant state has energy per
site e >= -4178090731359259806605745 / 4835703278458516698824704 = -0.864008912616969980...

The denominator is 2^82. The bound is an exact rational, proved inside a proof-assistant kernel
and re-verified by an independent exact-arithmetic program.

## 2. Model

H = -t sum over nearest-neighbour bonds and spins of (c^dagger_is c_js + h.c.) + U sum_i
n_i(up) n_i(down), on the infinite square lattice, with the density fixed at 7/8 per site.

## 3. Certified value

| quantity | value |
|---|---|
| numerator | -4178090731359259806605745 |
| denominator | 4835703278458516698824704 = 2^82 |
| decimal expansion | -0.864008912616969980... |
| gain over Han 2020, K = 7 (-0.867) | +0.002991087383 |
| gain over the previous certified bound (-5521/6250 = -0.88336) | +0.019351087383 |

## 4. Verification recipe

Kernel check (Lean 4.37.1, imports Init only), run from the study directory:

```
cd lean && lake build Hubbard
lake env leanchecker --fresh Hubbard
lake env lean dev/Neg.lean
```

Independent check (Python 3, standard library only, exact rational arithmetic):

```
python3 -I -B verify_hubbard_doped_beat_han.py
```

Expected final line: `PASS: energy per site of the 2D Hubbard model, t = 1, U = 8, n = 7/8:
e >= -4178090731359259806605745/4835703278458516698824704 > -0.86401 > -0.867`

File integrity: `sha256sum -c SHA256SUMS` (60 files).

## 5. Axioms and theorems

All six headline theorems depend only on the standard axioms propext, Classical.choice and
Quot.sound. There is no sorryAx, no native_decide and no Lean.ofReduceBool anywhere.

| theorem | content |
|---|---|
| energy_exact | the exact rational bound of section 3 |
| energy_ge_exact | the bound as an inequality on the state |
| energy_ge_decimal | the bound at 12 decimal places |
| energy_ge | the bound at 5 decimal places |
| energy_gt_han | strict improvement over -0.867 |
| Cert.run_sound | any accepted certificate implies its bound |

## 6. Negative controls

- Kernel: 6 of 6 deliberately corrupted statements evaluate to false, including a claim
  improved by one unit of the numerator, a segment with a wrong start or end state, and the
  Ward identities omitted.

- Independent verifier: 63 of 63 mutations rejected; 4 corrupted certificate files rejected
  with exit code 1 and empty stderr.

- Three verifier runs under different interpreter flags produce byte-identical stdout with
  sha256 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654.

## 7. Comparison with prior bounds

| bound on e at U = 8, n = 7/8 | value | status |
|---|---|---|
| this certificate | -0.864008912616969980... | exact rational, kernel plus independent verifier |
| Han 2020, K = 7 | -0.867 | infinite lattice, numerical SDP |
| previous certified bound (physics0, pull request 31) | -5521/6250 = -0.88336 | exact rational |

## 8. Scope and limits

- The bound applies to translation-invariant states. Identifying the thermodynamic-limit
  ground-state energy with the infimum over such states is the standard averaging argument
  and is not part of the kernel proof.

- Existence of the algebra and state is textbook; the theorems are universally quantified.

- The kernel replay tool shares the same kernel, so the independent guarantee comes from the
  separate Python verifier, not from the replay.

- No world-record claim is made. Bounds from exact diagonalisation of larger clusters were not
  exhaustively audited. The K = infinity value -0.77(3) in Han 2020 is an extrapolation and
  DMET -0.749(7) is a numerical estimate, so neither counts as a bound.

- Numerical estimates place the true energy near -0.75; the certified bound remains about 0.11
  per site below it.

## 9. References

- Certificate, Lean proofs, verifier and receipts: https://github.com/Foundation-0/physics0/pull/33

- Han 2020, K = 7 bound: https://arxiv.org/abs/2006.06002
