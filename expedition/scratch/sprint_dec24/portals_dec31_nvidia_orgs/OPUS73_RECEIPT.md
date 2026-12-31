# OPUS73 receipt: Spin(3) irreps, chirality invariants, F2 homology

Written after the final `run_r4.py --write --jobs 2`. This file is not covered by `SHA256SUMS.txt`.

## SHA256SUMS.txt (verbatim)

```
c5d889d15e622d38df8de371ddb48c684c35d08f88cff8251a2efe0b58cda220  MANUSCRIPT.md
9a44d3a2b92946e5c357152e4aec583b6adc46a33e3c4e3afbca6328eb8baf96  R4_RECEIPT.json
e5b44249db2fb7b0c1cc4fab56067fb09e53957da09f60b17bf2fe8035243d48  STUDY_REPORT.md
e6b5eb58f7b5b5a047a57ca1121c1980370487108e96ca857866c7870ad3df95  mutate_spin3_homology.py
4a703e2a92c1d9c0a50d262b2e270eb2750dcb36b069165b53cb28bd398b05fa  run_r4.py
5c1cadd12878de9585870989258e895d654496e420ab916068daa2025b9a79d4  spin3_chirality_homology_certificates.json
402b2de0ff469bf7e6411e61087221e7acc4549f76e09e1c24ac3e7aa4eb8663  verify_spin3_homology.py
```

`sha256sum -c SHA256SUMS.txt`: 7 of 7 OK. `PYCACHE=0`.

## run_r4.py --check --jobs 2 (verbatim, exit 0)

```
verifier: 38 checks, 52489 cases, 126 facts, 3 modes identical
perturbations: 137, tally {"BAD_ANCHOR": 0, "EXCEPTION": 0, "MISATTRIBUTED": 0, "REJECTED": 137, "SURVIVED": 0}
PYCACHE=0
receipt identical: True
checksums identical: True
R4 CHECK PASS
```

Command: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`

## Theorems

| No. | Statement | Tag |
|---|---|---|
| 1 | Integral polynomial form of D^l on R^4, degree 2l, degree sharp on S^3 | N0 |
| 2 | For every l, a rational basis in which D^l(q)^T D^l(q) = \|q\|^(4l) I with entries in Q[w,x,y,z]; no square roots | N1_prov |
| 3 | Frame identity; sum of squared partials = 4l(2l+1) \|q\|^(4l-2) I | N1_prov |
| 4 | Angle derivative has a pole of exact order one at R = I; rational series, Pade and Cayley replacements | N0 |
| 5 | Coupling equivariance on R^4 with factor \|q\|^(2(l1+l2-L)), 65 triples, Racah cross-check | N0 |
| 5(c) | Norm of the coupling modulo squares is an invariant; 12 of 65 triples are rational isometries | N1_prov |
| 6 | Parity rule; O(3) averages annihilate pseudoscalars | N0 |
| 7 | Repeated degrees vanish on one channel or one shell; (2,3,4) first distinct odd triple | N0 / shell form N1_prov |
| 8 | Ladder (1,1,1), (1,2,2), (2,2,3), (2,3,4), (3,4,6) with closed forms | N1_prov |
| 9 | Disphenoid: order 3 needs degree 4, order 4 needs degree 3 | N1_prov |
| 10 | Least degree of a permutation invariant pseudoscalar: 7, or 9 if translation invariant; attained for n = 4 | N1_prov |
| 11 | No finite band limit detects all chiral clouds | N1_prov |
| 12 | Homological equivalence with two-sided certificates, d = 3, 5, 7 surface and colour codes, and a k = 2 toric control | N0 |
| 13 | Colour code restriction is a chain map and an isomorphism on H_1 | N0 (map) / N1_prov (triangular with boundary) |
| 14 | Exact sequences coupling two or three restricted codes | N1_prov |
| 15 | Restriction does not preserve distance: weight-1 nontrivial cycle for d = 3, 5, 7 | N1_prov |

N2_prov: none claimed.

## Where the brief needed correction

* "Nonzero derivatives at the identity for l = 0..4": false for l = 0 (trivial representation).
* "C (D x D) = D C": true on S^3; on R^4 it needs the power of |q|^2 above.
* "Removable singularity at R = I": true for composites such as D^l(R), false for the angle and the axis. D^l is already polynomial in the entries of R, so the lift to S^3 is not what makes it smooth.
* Contractions (1,1,1), (1,2,2), (2,2,3) vanish identically on a single radial channel. They separate enantiomers only with two or more channels.
* "Higher degrees strictly necessary": true for contractions of three multipoles, false at order four.
* Pairing test AND stabiliser test: for equal syndromes each one alone is equivalent to homology.

## Limits

* Theorems 1 to 3 are proved for all l; explicit matrices and symbolic checks cover l <= 4. For the uniform Jacobian identity and for most couplings the machine check is at rational points; the general statement rests on the written proof.
* For d = 7 and the toric control, chain pairs were sampled, not enumerated; the equivalence there is certified by exact ranks. The surface code d = 7 distance comes from the shortest-path computation only.
* Theorem 11 is a written proof using published existence of spherical designs; the machine check covers only the explicit case B = 2.
* The value (d+1)/2 for the least cocycle weight is computed for d = 3, 5, 7, not proved in general.
* The proofs are not formalised in a proof assistant and have not been refereed. The literature search was brief, so provisional tags may change.
* Perturbations skip checks that cannot execute or read the changed item. A one-time run of all 47 source perturbations against every check gave identical verdicts. That comparison is not part of the bundle.
* No upstream software was run, and nothing was sent to any external repository.
