# OPUS56 V23: pure-math frontier report (referee, escape, Lean)

Deliverable: `deliverable/` (README passes `verify_apros_gate.py --dupes --strict` with 0 failures, 0 warnings).
`SHA256SUMS` (18 files, `sha256sum -c` all OK) has SHA-256 `2287880e7a009cd1254ffcde07dcebcb0875005271541b4c9b18112adb995317`.

## 1. Referee verdict on CLOUD17_OPEN_ERDOS_OUT.md

| Claim | Verdict | Evidence |
|---|---|---|
| Upper bound m_d <= 8d+14 (prior work) and 38-point seed | Verified | Lean `Cloud17.seed_certificate` (kernel `decide`), `construction_count` |
| m_d = (8+o(1))d lower bound | **Not proved; one gap in Sec. 2.4, unrepaired; no counterexample** | see A1 |
| Sec. 2.5 exceptional-column bookkeeping | Flagged by the author; not re-derived here | open |
| n > d^(7/6)/128 | Arithmetic chain verified in Lean; structural lemmas inherited | see A2 |
| Sharper exponent than 7/6 | Not obtained | open |
| Exact finite obstruction in R^3 | Not obtained | open |

**A1 (gap).** Sec. 2.4 says a monochromatic good triangle i<j<k forces A_j^*A_j = 0. Matching (s,t)<->(s',t')
on edge (i,j) gives g_{i,s'}g_{i,s}^{-1} = g_{j,t'}g_{j,t}^{-1}; combining the three edges gives
g_{j,t'}g_{j,t}^{-1} = g_{j,s'}g_{j,s}^{-1}. These are right quotients (terms of A_j A_j^*, not A_j^*A_j in the
non-abelian affine group), and the induced map (t,t') -> (s,s') is never shown to be a fixed-point-free involution
on ordered pairs of A_j. So parity of A_j^*A_j does not follow as written. Lemma 5 is then applied to columns that
may not satisfy its hypothesis. Exhaustive exact search (`a1_ramsey_probe.py`, Fraction arithmetic): 210 sets
(slopes +-1, translations 0..4, size 4): no counterexample (4 s). The 1820-set pool (`--full`, slopes +-1,+-2) also
printed "none" in the first pass of this sprint (139 s); not re-run in this pass because of the 120 s cap.
Status: Theorem A remains a candidate (8d - O(d^{4/5}) lower bound conditional on repairing Sec. 2.4 and Sec. 2.5).

**A2 (Theorem B).** Constants checked by hand and in Lean (`Init` only):
`V23.exceptional_constant`: 28672 t^3 < (64t)^3 (so 28672 t^4/sqrt d < t when d >= (64t)^6);
`V23.triple_constant`: 262144 t^4 <= (64t)^6 (so n^2 p^3 <= t);
`V23.final_exponent`: d < (64t)^6 and t d <= 2n imply d^7 < (128n)^6, i.e. n > d^{7/6}/128.
Retained-count arithmetic (32t - t - t >= 8t; < d/8 large columns since columns partition <= td points; 15d/16 - d/4 >= d/2)
also checks. Theorem B does not use Lemma 5, so A1 does not touch it. It does rest on the Sec. 2.2 quotient,
Lemma 2 (exceptional pairs <= 7t^2 d^{3/2} at T = 16t) and Lemmas 1, 3, 4, which were read but not re-proved.
Verdict: plausible, arithmetic verified, structural inputs unrefereed. Novelty N0 for the checks.

## 2. Algebraic cofactor escape beyond the two-block w=8, d<=24 wall

**Statement (proved part).** For an abelian monomial CSS pair with support S (m x N), every cofactor vector u_J
(|J| = m+1) lies in ker H and has weight <= Gamma_J(S) = sum_{j in J} perm(S[:, J-j]) (MacKay-Davey / Smarandache-
Vontobel, N0; core identity `V23.cramer_3x4` over any `Lean.Grind.CommRing`). Exact values, all kernel-checked:
- J_{3x8} (two-block w=8): min_J Gamma_J = (m+1)m! = 24 (`V23.wall_3x8`). This is the V22 wall.
- Pair-deleted 4x10, row weight 8 (row i zero on columns 2i,2i+1): min_J Gamma_J = 40 (`V23.ceiling_4x10`).
- Among all 1331 row-weight-8 4x10 supports (first-appearance labelling), 40 is the maximum and is attained once
  (`b0_support_ceiling_probe.py`, 6 s); histogram tops are 30 (44 supports), 25 (80), 24 (159). N=10 is the least
  even column count with 4 rows (a fixed-point-free pair partition needs N even), so the pair-deleted 4x10 support is
  the minimal support-level escape within abelian pair-partition lifts. 4x11 (166289 supports, 9 min, earlier pass,
  `--full`) tops out at 24, so adding columns does not help. N1.
- This refutes V22's stated falsifier ("every 4x10 row-weight-8 support has ceiling <= 26"); the falsifier fails.

**Explicit family.** `b2_escape_search.py`: CSS condition for the lift B[i][pi(j)] = t^{h_j} A[i][j](t^{-1}), pi = pair swap,
h_{2p} = h_{2p+1}, reduces to: for i<l, sum_{p not in {i,l}} t^{-h_p}(A_{i,2p+1}A_{l,2p} + A_{i,2p}A_{l,2p+1}) = 0.
Each of 6 row pairs has 6 monomials; choosing a perfect matching per pair gives a homogeneous integer linear system
on 37 exponents whose integer nullspace (19 parameters) is an explicit linear family, isotropic for every P.
Exact witnesses (orthogonality, GF(2) ranks, syndrome-checked cofactors, nontriviality vs the other sector):
| P | n | k | least nonzero cofactor wt (Z / X) | nontrivial | ceiling kd^2/n |
|---|---|---|---|---|---|
| 61 (seed 1, 60 trials, 4 s) | 610 | 122 | 24 / 24 | yes | <= 115.2 |
| 127 (seed 3, 400 trials, 24 s) | 1270 | 254 | 36 / 36 | yes | <= 259.2 |
Full A and h for both are in `results/`. At P = 127 the cofactor obstruction at 24 is absent: no cofactor syzygy
has weight below 36. Support ceiling for the family with k = 2P: kd^2/n <= 2*40^2/10 = 320.

**Scope (Law 4).** Ceilings only. The true minimum distance of the [[1270,254]] instance was not computed; a
non-cofactor logical could be lighter than 24. The w=6 push toward 87.1 was not attempted in this pass.
Non-abelian / 3-block lifts were not searched; the escape found is a support change within abelian lifts.
Next falsifier: exact distance certificate (or a weight < 25 logical) for the P = 127 instance.

## 3. SOP-27 peel (T1-T4) and novelty

- T1 (definitions): cofactor ceiling = ceiling on d only if some u_J is nontrivial; checked per instance (yes).
- T2 (bedrock "24 is a w=8 law"): false bedrock; it is a property of the J_{3x8} support, not of weight 8.
- T3 (bedrock "Ramsey gives A^*A = 0"): unproved; left/right quotient mismatch and missing involution.
- T4 (bedrock "d^{7/6}/128 is proved"): only conditionally; constants verified, Sec. 2.2 lemmas not refereed.
Novelty: N0 for Lean checks of known arguments and the permanent bound; N1 for the 4x10 ceiling 40, the
exhaustive support histogram, the P = 127 cofactor-36 witness, and the Sec. 2.4 gap identification. No N2 claim.

## 4. Lean and verification receipts

- Lean 4.37.1, `Init` only, 0 `sorry`, 0 custom `axiom`. **10 theorems**: `Cloud17.{seed_certificate,
  count_implication, sampling_constants, construction_count}`, `V23.{exceptional_constant, triple_constant,
  final_exponent, cramer_3x4, wall_3x8, ceiling_4x10}`.
- `lake build --wfail`: success (9 jobs). `#print axioms`: subsets of {propext, Classical.choice, Quot.sound};
  `sampling_constants` uses none.
- `leanchecker --fresh -v`: V23 exit 0 (58 s), V23.Cloud17Seed exit 0 (40 s), V23.Escape exit 0 (48 s).
- Python 3.14, `-I -B`, `-I -O -B`, `-I -B -W error`: all 4 scripts exit 0 with identical stdout hashes; 0 `assert`.
- `.lake/` and `__pycache__` removed before hashing; `sha256sum -c SHA256SUMS`: 18/18 OK.
