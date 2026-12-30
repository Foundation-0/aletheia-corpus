# Exact-rational semidefinite upper bounds for small codes: report (2026-12-30)

## 0. Bottom line

* **No `N1` result was obtained.** No integer upper bound in any table or paper located in the 2026-12-30 survey (`PRIOR_ART_CODING_BOUNDS.md`) was lowered.
  * Every tabulated cell attacked ended at or above its current record. This covers 502 plain three-point constant-weight cells, 503 cells with added derived-code constraints, the ternary cells and the permutation-code cells.
  * Every apparent "improvement" seen during the float search was traced to an inaccurate solver run. Each one disappeared under an accurate solve and an exact dual certificate (section 5.4).
* **Delivered:** 11 exact-rational dual certificates, checked by a pure standard-library verifier (zero floats, zero true divisions, zero `assert`, stdlib imports only). Each certificate is an exact algebraic identity:
  * 4 `N0-tight` certificates. Upper bound = known exact value, and the verifier also builds an explicit optimal code: A(12,6,6) = 22, A(23,8,7) = 253, A(24,8,8) = 759, A_3(11,5) = 729.
  * 3 `N0-reproduction` certificates that reproduce **current table records** exactly from a self-contained certificate: A(22,6,10) <= 4415, A(28,8,10) <= 7016 (Schrijver 2005), A_3(13,8) <= 95 (Gijswijt–Schrijver–Tanaka 2006).
  * 4 `N0-fractional / N0-negative` certificates. They document the best three-point value and show that it does not reach the integer floor of the record: A(17,6,7), A(25,8,8), A(27,6,11), A(28,6,12).
* The verifier passes byte-identically under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The mutation suite kills **387 of 387** mutants (0 survivors).
* The companion permutation-code track (`perm_track/`, separate checker) gives `N0` results only: 6 tight values and 3 reference LP bounds. It re-verifies here: 9/9 certificates, 195/195 mutants killed.

## 1. Phase 1 summary

See `PRIOR_ART_CODING_BOUNDS.md` for every source, date and identifier, and for the parsed snapshot hashes of Brouwer's binary, constant-weight, ternary, quaternary and 5-ary tables. Three points from the survey shaped the search:

1. For constant-weight codes with n > 28, the table's upper bounds are the Johnson bound, or the Delsarte LP (mark `L`), or Polak's values for 29 <= n <= 32, d >= 10. The three-point SDP had apparently not been evaluated for most n > 28 cells.
2. Schrijver's 2005 table has no entry for (27,6,w) or (28,6,w). Kang–Kim–Toan (2011) improved several of these cells by exactly 1 below the previous value. That raised the possibility that the three-point bound had never been computed there, because it is numerically delicate.
3. Several ternary cells are bounded only by the trivial step A_3(n,d) <= 3·A_3(n−1,d) from exact smaller values: A_3(12,7) <= 108, A_3(13,7) <= 324, A_3(15,10) <= 39. This suggested combining the nonbinary three-point SDP with shortening constraints.

## 2. The relaxations (definitions)

### 2.1 Constant-weight codes (family `cw`)

Notation:
* V is the set of w-subsets of [n], with 2w <= n, and G = S_n.
* A code C ⊆ V has minimum Hamming distance >= d (d even). For X, Y ∈ V write the Johnson distance as d_J(X,Y) = |X \ Y|. The condition is d_J >= δ := d/2 for distinct words.
* For every ordered triple (B,X,Y) ∈ V³, its **type** is the 7-tuple of Venn-region sizes (|B∩X∩Y|, |B∩X\Y|, |B∩Y\X|, |X∩Y\B|, |B\(X∪Y)|, |X\(B∪Y)|, |Y\(B∪X)|).
* Two triples lie in the same G-orbit iff they have the same type.
* A **variable** is an S₃-class of types, i.e. types identified under permutations of the roles of B, X, Y. Its identifier is the lexicographically smallest image, written `cw:a,b,c,d,e,f,g`. Variables in which some pairwise Johnson distance lies in {1,…,δ−1} are omitted, i.e. fixed to 0.

Fix B ∈ V and let H = Stab_G(B) ≅ S_w × S_{n−w}. The H-orbits on V × V correspond bijectively to G-orbits ω on triples (B,X,Y). The orbit ω is described by (i,j,p,q) with i = |X\B|, j = |Y\B|, p = |X∩Y∩B| and q = |X∩Y\B|. Let ω_B = {(X,Y) : (B,X,Y) ∈ ω}.

For a code C, let λ_ω be the number of triples of C³ in ω, and put

    x_ω := λ_ω / ( |C| · |ω_B| ).

* x depends only on the S₃-class of ω. This holds because |ω_B| = |ω|/|V| is invariant under permuting coordinates of a triple, and so is λ_ω.
* x_0 := x_{(B,B,B)} = 1.
* The pair variables x_{0,s} (types (B,B,Y) with d_J(B,Y) = s) satisfy

      |C| = Σ_s C(w,s) C(n−w,s) x_{0,s}        (objective)

  because μ_s := #{(X,Y) ∈ C² : d_J = s} = λ_{(B,B,Y)} = x_{0,s}|C|v_s with v_s = C(w,s)C(n−w,s), and Σ_s μ_s = |C|².

**Probabilistic form.** Let g be uniform on G and let Z be any fixed word. Then P(Z ∈ gC) = |C|/|V|. For (B,X,Y) of type ω, the number of g with B, X, Y ∈ gC is λ_ω |G|/|ω|. Hence

    x_ω = P(B,X,Y ∈ gC) / P(B ∈ gC),     x_{0,s} = P(B,Y ∈ gC) / P(B ∈ gC)  (d_J(B,Y) = s).   (★)

**Constraints of the program.**

* (PSD) For every block (k,l) with R = {i : max(k,l) <= i <= min(w−k, n−w−l)}, the integer matrix

      N_{k,l}(x)[i,j] = Σ_{p,q} x_{(i,j,p,q)} · β_w(w−i, w−j, k, p) · β_{n−w}(i, j, l, q)

  must be PSD. Here β_m(a,b,k,t) = Σ_u (−1)^{u−t} C(u,t) C(m−2k,u−k) C(m−k−u,a−u) C(m−k−u,b−u) (Schrijver's coefficient).
* (DEL) Delsarte: for k = 1..w, Σ_s E_s(k) x_{0,s} >= 0, where E_s(k) = Σ_h (−1)^h C(k,h) C(w−k,s−h) C(n−w−k,s−h) are the Eberlein eigenvalues.
* (LIN) Elementary linear inequalities:
  * `nonneg`: x_v >= 0.
  * `le1`: x_v <= 1.
  * `lepair`: x_v <= x_{0,s} for every pair distance s of the triple.
  * `incl`: x_{0,a} + x_{0,b} <= 1 + x_v for every two of the three pair distances a, b.
  * `triv`: Σ_s v_s x_{0,s} <= C(n,w).

### 2.2 q-ary codes (family `qary`)

For triples (0,X,Y) of words of [q]^n, the type is the vector of counts of the coordinate patterns aaa, aab, aba, baa, abc. Here a, b, c denote distinct symbols and the positions correspond to (0,X,Y). The type determines the orbit of the triple under the full isometry group S_q ≀ S_n. A variable is the class `q:(sorted aab,aba,baa)|abc`.

GST parameters: i = wt X, j = wt Y, t = |supp X ∩ supp Y|, p = #{k : X_k = Y_k ≠ 0}. Then aab = j−t, aba = i−t, baa = p, abc = t−p, and d(X,Y) = i+j−t−p.

* PSD: for 0 <= a <= k <= n+a−k and R = {k,…,n+a−k}, the block is

      N_{a,k}(x)[i,j] = Σ_{t,p} x_{(i,j,t,p)} · β_{n−a}(i−a, j−a, k−a, t−a) · G_q(t,p,a) · (q−1)^{n−t}

  with G_q(t,p,a) = Σ_g (−1)^{a−g} C(a,g) C(t−a,p−g) (q−2)^{t−a−p+g}.
* DEL: Σ_s K_s(k) x_{0,s} >= 0 for k = 1..n, with Krawtchouk K_s(k) = Σ_h (−1)^h (q−1)^{s−h} C(k,h) C(n−k,s−h).
* LIN: as in 2.1. Here `triv` is the Singleton bound Σ_s C(n,s)(q−1)^s x_{0,s} <= q^{n−d+1}.
* Objective: |C| = Σ_s C(n,s)(q−1)^s x_{0,s}.

## 3. Proof that every constraint holds for every code

Let C be any code meeting the distance condition. Define x from C as in 2.1 or 2.2.

**(Z) Forbidden types.** If a type has a pairwise distance in {1,…,d−1} (Hamming), no triple of C³ has that type, so λ = 0 and x = 0. Distance 0, meaning repeated words, is allowed. This is why the omitted variables may be set to 0.

**(LIN) Linear inequalities.** These are elementary consequences of (★) for events of a uniformly random g:
* x_v >= 0 is immediate.
* x_v <= 1 and x_v <= x_{0,s} follow from P(B,X,Y) <= P(two of them). For a pair other than (B,·), we use that P(Z ∈ gC) is the same for every word Z, so P(X,Y ∈ gC)/P(B ∈ gC) = x_{0,d(X,Y)}.
* `incl` is Bonferroni: P(E₁∩E₂∩E₃) >= P(E₁∩E₂) + P(E₁∩E₃) − P(E₁). It is applied with E₁ the event for any one of the three words, and divided by P(E₁).
* `triv` holds because |C| <= |V| = C(n,w) (cw), and |C| <= q^{n−d+1} (q-ary: deleting d−1 coordinates is injective on C).

**(DEL) Delsarte.** Let T = Σ_{g∈G} χ^{gC} (χ^{gC})^T. This is a sum of rank-one PSD matrices, so T ⪰ 0. Its (X,Y) entry is |G| μ_s/(|V| v_s) for d(X,Y) = s, i.e. a positive multiple of x_{0,s}. Hence Σ_s x_{0,s} A_s ⪰ 0, where A_s is the distance-s matrix of the Johnson or Hamming scheme. The A_s commute and share eigenspaces, on which A_s acts as E_s(k) (Johnson) or K_s(k) (Hamming). The inequality on eigenspace k is (DEL). This is Delsarte's classical argument.

**(PSD) Three-point moment matrix.** Let R' = Σ_{g ∈ G : B ∈ gC} χ^{gC} (χ^{gC})^T, a sum of rank-one PSD matrices, so R' ⪰ 0.
* Its (X,Y) entry is #{g : B,X,Y ∈ gC} = λ_ω |G|/|ω|. Since |ω| = |V||ω_B|, this equals (|G||C|/|V|) · x_ω.
* So M'(x) := Σ_ω x_ω 1_{ω_B} ⪰ 0.
* M'(x) lies in the centraliser algebra 𝒜 of H acting on ℝ^V. For q-ary codes, H is the stabiliser of the zero word, (S_{q−1} ≀ S_n), and 𝒜 is the Terwilliger algebra.

Block reduction:
* For each block index there is a linear map φ: 𝒜 → ℝ^{R×R} that sends the orbit matrix 1_{ω_B} to the coefficient matrix appearing in N(x), up to a positive diagonal congruence D (below).
* φ is multiplicative and satisfies φ(M^T) = φ(M)^T.
  * Multiplicativity is the block-diagonalisation theorem: Schrijver 2005, Theorem for the Boolean lattice, with the cw case being the tensor product of the two Boolean pieces on B and on [n] \ B; Gijswijt–Schrijver–Tanaka 2006 for the q-ary case.
  * φ(M^T) = φ(M)^T because β_m(a,b,k,t) = β_m(b,a,k,t).
* Therefore φ is a *-homomorphism. Since 𝒜 is a finite-dimensional *-algebra closed under the PSD square root, M' ⪰ 0 implies M' = S^T S with S = (M')^{1/2} ∈ 𝒜, and so φ(M') = φ(S)^T φ(S) ⪰ 0.

Normalisation:
* GST and Schrijver normalise by D^{−1}·(·)·D^{−1} with D_i = (C(m−2k, a_i−k) · …)^{1/2} and, for q-ary, an extra factor (q−1)^{(n−i)/2}. This is a congruence by a positive diagonal matrix, so PSD-ness is unchanged. The verifier therefore uses the integer matrices N(x) displayed in section 2.
* The verifier contains **exact, brute-force self-tests** of multiplicativity of both formulas in the normalisation used:
  * Boolean lattice, m = 2..6: every product M^t_{a,b} M^{t'}_{b,c} computed by enumeration of subsets and compared with the block products.
  * GST, (n,q) = (2,3), (3,3), (2,4): every product enumerated over all words.
  * For general parameters the multiplicativity is the cited theorem. This is the single place where the proof relies on a published theorem rather than on a computation inside the verifier.

**Certificate theorem.** Write M_b(x) = Σ_v x_v A_{b,v} for the PSD blocks and g_r(x) = c_r + Σ_v g_{r,v} x_v >= 0 for the linear constraints. Suppose that:
* Q_b ⪰ 0 (rational) for every block b;
* μ_r >= 0 (rational) for every r;
* for every variable v ≠ x_0,

      F_v := obj_v + Σ_b ⟨Q_b, A_{b,v}⟩ + Σ_r μ_r g_{r,v} = 0 .

Then for every code C, with x as above (x_0 = 1):

    |C| = obj(x) <= obj(x) + Σ_b ⟨Q_b, M_b(x)⟩ + Σ_r μ_r g_r(x) = F_{x_0} + Σ_r μ_r c_r =: p/q .

The inequality holds because each added term is >= 0 by the facts above. The equality is a polynomial identity in x, valid because all other coefficients cancel. Since |C| is an integer, |C| <= ⌊p/q⌋.

## 4. Certificates (all verified exactly)

Each certificate stores every entry of every Q_b and every μ_r as an exact rational string `"num/den"`, and states the claimed bound p/q exactly. The 68- to 172-digit numerators are shown only as decimals here.

| id | cell | exact bound p/q ≈ | ⌊p/q⌋ | prior best U (source) | tag |
|---|---|---|---|---|---|
| C01 | A(12,6,6) | 22.000000 | **22** | 22 exact (Hadamard) | N0-tight; explicit Paley code, 22 words, verified |
| C02 | A(23,8,7) | 253.000002 | **253** | 253 exact (S(4,7,23)) | N0-tight; Golay weight-7 words, 253, verified |
| C03 | A(24,8,8) | 759.000056 | **759** | 759 exact (S(5,8,24)) | N0-tight; extended Golay weight-8 words, 759, verified |
| C04 | A_3(11,5) | 729.000000 | **729** | 729 exact (ternary Golay) | N0-tight; ternary Golay code, 729, min weight 5, verified |
| C05 | A(22,6,10) | 4415.131559 | 4415 | 4415 (Schrijver 2005; current record) | N0 reproduction of record |
| C06 | A(28,8,10) | 7016.872342 | 7016 | 7016 (Schrijver 2005; current record) | N0 reproduction of record |
| C07 | A_3(13,8) | 95.956351 | 95 | 95 (GST 2006; current record) | N0 reproduction of record |
| C08 | A(17,6,7) | 228.998977 | 228 | 206 (Polak, 4-point) | N0-fractional: three-point value |
| C09 | A(25,8,8) | 926.220534 | 926 | 850 (Polak, 4-point) | N0-fractional: three-point value |
| C10 | A(27,6,11) | 66079.000015 | 66079 | 66078 (KKT 2011) | N0-negative: three-point = Delsarte here, 1 above record |
| C11 | A(28,6,12) | 145493.876756 | 145493 | 142117 (AVZ 2000) | N0-negative: three-point < Delsarte (145558.6) but > record |

C08/C09 reproduce exactly the floor(A3) column of Polak's Table 2 (228 and 926). C05/C06 reproduce Schrijver's Table II entries. These agreements independently validate the implementation.

## 5. Search for N1 (what was tried, and the outcome of each attempt)

All float search used a separate scratch environment. Double-precision conic solvers proved unreliable on these badly scaled programs, so the decisive runs used a multiprecision primal–dual interior-point SDP solver. Its input was well scaled:
* variables y_v = x_v·|ω_B|;
* rows of each block congruence-scaled by (v_i / c_i)^{1/2};
* each linear constraint normalised;
* large initial-point scale for the largest cells.

### 5.1 Plain three-point bound, constant weight
| scope | cells | solved reliably | ⌊value⌋ < U |
|---|---|---|---|
| n > 28, every open cell with 2w <= n | 317 | 317 | **0** |
| n <= 28, every open cell | 185 | 177 in the scan + all 8 remaining cells resolved individually (5.4) | **0** |

For n > 28 the three-point value is never below the table's value. It either coincides with the Johnson value up to solver tolerance, or exceeds it: for example A(29,6,5) has three-point value 365.4 against the table's 364. The tightest n <= 28 margins were all > 0:
* A(26,8,13): 7080.08 vs 7080
* A(22,6,10): 4415.13 vs 4415
* A(26,8,12): 6741.14 vs 6741
* A(24,8,11): 2142.22 vs 2142

### 5.2 Three-point bound plus triple-level derived-code constraints
For codewords B, X and any point sets S_in ⊆ Y, S_out ∩ Y = ∅ inside the regions B∩X, B\X, X\B and the complement:

    #{Y ∈ C : S_in ⊆ Y, Y ∩ S_out = ∅} <= A(n−|S|, d, w−|S_in|).

Averaged over pairs (B,X) at distance i, this is linear in x. Table upper bounds were used for the right-hand side, with 1 <= |S_in| + |S_out| <= 3. This was run on 503 cells (421 solved reliably).

**Result: 0 cells crossed the floor.** The optimum equals max(A3, first-part Johnson fraction n·A(n−1,d,w−1)/w, second-part Johnson fraction n·A(n−1,d,w)/(n−w)) in every examined case. For example, A(17,6,7) drops from 228.999 to 207.4 = 17·122/10, but the record is 206. A(18,6,6) gives 186 vs the record 183. The constraints never interact with the SDP below the Johnson fraction. These runs relied on table values and gave no improvement, so no certificate was issued for them.

### 5.3 Ternary: GST three-point bound plus shortening constraints
With shortening constraints taken from the table values of A_3(n−1,d), for example A_3(11,7) = 36 and A_3(14,10) = 13:
* A_3(12,7) → 108.000
* A_3(13,7) → 324.000
* A_3(15,10) → 39.000
* A_3(16,10) → 117.0, vs GST's own 114

Each result is exactly the trivial bound 3·A_3(n−1,d), so the integer bound is unchanged (**negative**). GST values reproduced: A_3(13,8) 95.96 (record 95); A_3(14,9) 63.1 vs record 62, so this implementation is weaker by one there (GST also used Schrijver's second matrix).

### 5.4 Spurious candidates and how they were eliminated (important for honesty)

* **A(27,6,11)** (record 66078). An inaccurate run reported 65996.06.
  * On inspection, that primal point violates x_0 = 1 (x_0 = 0.99997). In any case, a primal objective is only a *lower* estimate of the SDP maximum and never an upper bound.
  * The accurate solve gives 66079.000 and the exact certificate gives 66079.000015 (C10). There is no improvement.
* **A(28,6,11), A(28,6,12), A(28,6,13), A(27,6,12)**. The solver first reported spurious infeasibility. A double-precision solver then reported values near 104100–104222 for (28,6,11) and 125655 for (28,6,12). Both runs were flagged inaccurate, and their primal points are not certified, so they bound nothing. With a correct initial-point scale the multiprecision solver gives:
  * (28,6,11) = 104231.4, the Delsarte value; record 104230;
  * (28,6,12) = 145493.88, record 142117, exact certificate C11;
  * (28,6,13) = 164220.0, record 164219;
  * (27,6,12) = 84574.29, record 84573.
* **A(24,10,11), A(25,10,11), A(27,10,13), A(28,12,13)** gave 223.35, 380.36, 1419.03, 245.19 against records 222, 379, 1406, 244.

Conclusion: no improvement anywhere, now with an accurate solve or an exact certificate for every cell.

### 5.5 Permutation codes (`perm_track/`)
Delsarte LP on the conjugacy-class scheme of S_n, with characters computed by Murnaghan–Nakayama and both orthogonality relations checked:
* Tight, with explicit group codes: M(4,3) = 12, M(5,4) = 20, M(6,4) = 120, M(7,6) = 42, M(8,6) = 336, M(8,7) = 56.
* Reference: M(7,4) LP = 9240/17 ≈ 543.5 vs record 535; M(7,5) LP = 140 vs 122; M(6,5) LP = 30 vs exact 18.

All `N0`. Re-run here: 9/9 PASS, 195/195 mutants killed, and its checker passes this project's AST audit.

## 6. Verification record

* `verify_coding_bounds.py`
  * sha256 `6357de46bd6b3c16980dbb33dc597122d12c0bfaef9d35b1841b94c86e473966`
  * its AST self-audit rejects float/complex literals, `float`, true division, `assert` and imports outside {ast, hashlib, itertools, json, os, sys, fractions, math}
* Parity (Python 3.14.8, CPU only):

| command | rc | wall | stderr | stdout sha256 |
|---|---|---|---|---|
| `python3 -I -B verify_coding_bounds.py` | 0 | 2.68 s | 0 B | `09911a4fd104372ec3b6909d2a22894ed3f998e468c830f32d8e5c146ef0ab44` |
| `python3 -I -O -B verify_coding_bounds.py` | 0 | 2.81 s | 0 B | `09911a4f…0ab44` (identical) |
| `python3 -I -B -W error verify_coding_bounds.py` | 0 | 2.76 s | 0 B | `09911a4f…0ab44` (identical) |

  The stdout is saved as `verification.txt`, byte-identical across the three modes.

* `mutate_coding_bounds.py` (`python3 -I -B -W error`, 70.6 s, rc 0, empty stderr): **387 mutants, 387 killed, 0 survivors** (`mutation.txt`). The mutants per certificate are:
  * claimed bound tightened by 10⁻⁶ and 10⁻¹², or loosened by 10⁻⁹;
  * integer bound ±1;
  * a relevant dual entry scaled by 1+10⁻⁹, sign-flipped, made asymmetric, given a negative diagonal, or made indefinite;
  * a block (symmetry orbit) dropped; all blocks zeroed; the whole dual scaled by 2;
  * the largest multiplier dropped, halved or negated; an unknown constraint id added;
  * n changed; d weakened (distance constraint violated) or strengthened; w or q changed; family swapped;
  * tag inflated to N1; prior record made inconsistent;
  * explicit code dropped or swapped;
  * JSON float, NaN, Infinity, truncation or non-object; rational given as a JSON int; zero denominator; decimal string; missing claim; short row;
  * plus 5 verifier-source mutants (float literal, true division, assert, foreign import, `float`), all caught by the audit.

  Strictness matters here: the verifier demands F_v = 0 *exactly*, with all slack carried by explicit `nonneg:` multipliers. Dropping or rescaling any multiplier therefore breaks the identity. An earlier inequality-based format allowed 25 equivalent mutants, and degenerate constraints (1 − x_0 >= 0) were removed for the same reason.
* `SHA256SUMS` seals every deliverable; `sha256sum -c SHA256SUMS` returns 0.

## 7. Limitations and what would be needed for an N1

* Every practical improvement on the d = 6, 8 records for n <= 28 now comes from 4-point hierarchies (Polak's A4/B4; Gijswijt–Mittelmann–Schrijver for binary codes) or from problem-specific constraints (KKT/KT, Chang 2026). The three-point bound, with or without Johnson-type constraints, is exhausted on the current tables.
* For n > 28 the table's Johnson-based values beat the three-point bound wherever w is small. A 4-point bound in that regime, or exact integrality arguments, would be required.
* The permutation track did not implement the S₃-symmetrised three-point SDP with Schrijver-type inequalities for S_n. That remains an untested route.

## 8. Files

| file | content |
|---|---|
| `OPUS27_CODING_BOUNDS_REPORT.md` | this report |
| `PRIOR_ART_CODING_BOUNDS.md` | live survey, sources, snapshot hashes, targeted gaps |
| `verify_coding_bounds.py` | pure-stdlib exact verifier (rebuilds every program from (n,d,w)/(n,q,d)) |
| `mutate_coding_bounds.py` | mutation suite |
| `certificates/C01…C11_*.json` | exact rational certificates |
| `verification.txt`, `mutation.txt` | outputs of the two scripts |
| `perm_track/` | permutation-code track (own checker, certificates, notes, SHA256SUMS) |
| `SHA256SUMS` | seal |

Reproduce: `python3 -I -B verify_coding_bounds.py` and `python3 -I -B mutate_coding_bounds.py`, then `sha256sum -c SHA256SUMS`.
