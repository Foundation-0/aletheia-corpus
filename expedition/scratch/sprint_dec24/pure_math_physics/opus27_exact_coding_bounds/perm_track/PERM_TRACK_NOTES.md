# Permutation-code track: M(n,d) in the conjugacy scheme of S_n

Status of this track: **N0 only. No integer upper-bound improvement was obtained.**
Survey date: 2026-12-30.

## 1. Prior art checked (permutation codes, Hamming metric)

| (n,d) | best known upper bound U | source | status |
|---|---|---|---|
| (5,4) | 20 (exact) | AGL(1,5) meets the Singleton/LP bound | closed |
| (6,4) | 120 (exact) | PGL(2,5) meets the LP bound | closed |
| (6,5) | 18 (exact) | Barta & Montemanni, J. Optim. Theory Appl. (2022), clique method; SDP gave 25, LP gives 30 | closed |
| (7,4) | **535** | Bogaerts & Dukes, "Semidefinite programming for permutation codes", Discrete Math. 326 (2014), arXiv:1212.1185, Table 4 (D={4,5,6,7}); LP = 543 | **open**; the lower bound L for (7,4) was not confirmed from a primary source in this survey |
| (7,5) | **122** | Montemanni, Barta & Smith (2014), combinatorial; improves the SDP value 134 of Bogaerts & Dukes; LP = 140 | **open**, gap (L,U) = (78,122). L = 78 from Janiszczak, Lempken, Östergård & Staszewski, "Permutation codes invariant under isometries", Des. Codes Cryptogr. 75 (2015) 497–507; restated as 78 <= M(7,5) <= 122 by Bereg & Dukes (2019) |
| (7,6) | 42 (exact) | AGL(1,7) | closed |
| (8,6) | 336 (exact) | PGL(2,7) | closed |
| (8,7) | 56 (exact) | AGL(1,8) | closed |

Other sources checked:
- Abiad, Jaramillo-Velez, Morris & Rosenthal, "Permutation codes via spectral graph theory", arXiv:2611.14819v1 (10 Nov 2026), Table 1. This is the most recent survey found. It still lists U(7,4)=535 (the SDP bound) and U(7,5)=122. Its new results concern the Kendall and Cayley metrics, not the Hamming metric.
- Tarnanen, "Upper bounds on permutation codes via linear programming", European J. Combin. 20 (1999). Bogaerts, "New upper bounds for the size of permutation codes via linear programming", Electron. J. Combin. 17 (2010), #R135 (11 <= n <= 14). Bierbrauer & Metsch, Electron. J. Combin. (2013). Dukes & Sawchuck, J. Algebraic Combin. 31 (2010).
- No 2024–2026 arXiv, Zenodo or GitHub posting improving U(7,4)=535 or U(7,5)=122 was found. The search was limited (web search plus the two papers above), so this is not a guarantee.

Bogaerts & Dukes state that their SDP was not feasible for n >= 8. Their program (4.2) uses the orbits of pairs under conjugation and inversion (4043 orbits for n=7), with the constraints 0 <= a_l <= 1 and two PSD matrices. Read literally, (4.2) imposes neither the S_3 relabelling symmetry of triple types (a_l = a_{sigma l}) nor the Schrijver-type inequalities max(0, a_phi + a_psi - 1) <= a_l <= min(a_phi, a_psi). Adding these is a concrete, untested route to pushing U(7,4) below 535. It was **not** carried out here. See Section 5.

## 2. Theorem verified by the checker (Delsarte LP for the conjugacy scheme)

Let G be a subset of S_n with pairwise Hamming distance >= d, where dist(s,t) = n - fix(s^{-1} t). For a partition mu of n, let A_mu = #{(s,t) in G^2 : s^{-1} t has cycle type mu}.

**Lemma 1 (positivity).** For every irreducible character chi of S_n, sum_mu A_mu chi(mu) >= 0.
*Proof.* Let rho be a real orthogonal representation affording chi. Every irreducible representation of S_n is realisable over Q, hence orthogonal over R. Then sum_mu A_mu chi(mu) = sum_{s,t in G} tr(rho(s)^T rho(t)) = ||sum_{t in G} rho(t)||_F^2 >= 0.

**Lemma 2 (support).** A_{1^n} = |G|, A_mu >= 0, and A_mu = 0 whenever mu != 1^n and n - m_1(mu) < d. Here m_1 is the number of fixed points. *Proof.* s^{-1}t = id iff s = t, and distinct codewords are at distance >= d.

**Theorem.** Let y_lambda >= 0 be rationals with y_(n) = 1, and suppose P(mu) := sum_lambda y_lambda chi_lambda(mu) <= 0 for every mu != 1^n with n - m_1(mu) >= d. Then |G| <= B := sum_lambda y_lambda chi_lambda(1^n).
*Proof.* Let S = sum_lambda y_lambda sum_mu A_mu chi_lambda(mu). By Lemma 1 each lambda-term is >= 0, and the trivial term equals sum_mu A_mu = |G|^2, so S >= |G|^2. By Lemma 2, S = |G| P(1^n) + sum_{allowed mu} A_mu P(mu) <= |G| B. Hence |G|^2 <= |G| B. ∎

The checker uses int and Fraction only. It recomputes chi_lambda(mu) by the Murnaghan–Nakayama rule (beta-set implementation) and checks both orthogonality relations for every n used. It checks y >= 0, y_(n) = 1, every partition listed exactly once, and P(mu) <= 0 on every allowed class. It checks that B equals the claimed bound exactly. For entries tagged N0-tight it also verifies an explicit code (pairwise distances by enumeration) of size floor(B), which proves equality.

## 3. Results (all N0)

| cert | exact LP bound | known U | outcome |
|---|---|---|---|
| M(4,3) | 12 | 12 | N0-tight, AGL(1,4) code of size 12 verified |
| M(5,4) | 20 | 20 | N0-tight, AGL(1,5) |
| M(6,4) | 120 | 120 | N0-tight, PGL(2,5) |
| M(7,6) | 42 | 42 | N0-tight, AGL(1,7) |
| M(8,6) | 336 | 336 | N0-tight, PGL(2,7) |
| M(8,7) | 56 | 56 | N0-tight, AGL(1,8) |
| M(6,5) | 30 | 18 | N0 reference, LP far from the truth |
| M(7,5) | 140 | 122 | N0 reference, does not improve |
| M(7,4) | 9240/17 ≈ 543.53 | 535 | N0 reference, reproduces the published LP value 543; does not improve |

## 4. Negative exploratory result for M(7,4) (floating point, not certified)

I added "local" caps to the LP: the distance-4 (respectively distance-5) neighbours of a codeword form a code with pairwise distance >= 4, so (1/|G|) * (number of ordered pairs at distance k) <= K_k, where K_k is the clique number of the distance->=4 graph on the 315 (respectively 924) permutations at distance k from the identity. A time-limited clique search found cliques of size 57 (k=4) and 117 (k=5), so K_4 >= 57 and K_5 >= 117. At the LP optimum the distance-4 mass is about 55.6 and the distance-5 mass about 84.0, both below these lower bounds. The caps therefore cannot be active, whatever the true K_k are, and these local constraints **cannot** improve the 543.53 LP bound. Any improvement below 535 needs genuine 3-point (SDP) information.

## 5. What was not done

The strengthened three-point SDP for n=7 was not implemented within the time available. That SDP adds S_3 triple symmetry and Schrijver-type inequalities to the Bogaerts–Dukes program. Running it would need the 4043 pair orbits of S_7 and a block diagonalisation, which can be done with the Gelfand–Tsetlin (Jucys–Murphy) eigenspaces of the conjugation action, split by the inversion sign. An exact rational verifier for it also needs a design that avoids summing over all 5040^2 pairs in pure Python. It remains the most promising route to an N1 result for M(7,4).

## 6. Reproduction

`python3 -I -B verify_perm_lp.py` gives byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error` (output saved as `verification.txt`). `python3 -I -B mutate_perm_lp.py` gives 195 mutants, 195 killed, 0 survivors.
