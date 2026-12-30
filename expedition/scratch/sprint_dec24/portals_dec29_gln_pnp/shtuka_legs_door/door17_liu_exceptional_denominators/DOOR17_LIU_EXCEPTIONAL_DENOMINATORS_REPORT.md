# Door 17 · Exceptional collision scalars and sharp prime support

**No new residue characteristic is unlocked.** Theorem 1.2 expressly makes no assumption on \(p\) (244–246). In Lemma 10.12(3) the letter \(e\) denotes an endomorphism. The large integer is its **eigenvalue on one constituent**. Step 5 uses nonvanishing in \(\overline{\mathbb Q}_\ell\). The product of characteristics excluded by this test is \(1\) for each group, before and after this audit. The ratio of these two products is \(1\).

**There is a separate sharp result about the integer.** Allow the Hecke weights to vary across the \(m\) legs of the same Chern-class calculation. For these five groups the primes common to every resulting Cartan eigenvalue are exactly the primes \(\le h\), where \(h\) is the Coxeter number. For \(G_2\) a single tuple gives \(2^{24}3^5 5^4\) and Cartan dimension \(3^{18}\). Both 7 and 11 disappear. The gcd over all tuples is \(345\,600=2^9 3^3 5^2\). The surviving 5 has a proof independent of the enumeration.

## 1. Results at a glance

Write \(\mathcal P_t=\{q\ \mathrm{prime}:q\le t\}\), \(P_t=\prod_{q\in\mathcal P_t}q\), and \(E=\lvert e_{\rm Cartan}\rvert\). The signed value is negative only for \(E_7\). Write \(A\) for the part of \(E\) on \(\mathcal P_h\) and \(U\) for the remaining part, factored immediately below. The closest well-defined **localization** version of the requested \(e_{\rm sharp}\) is \(P_h\), the least positive \(b\) for which the mixed integer eigenvalues generate the unit ideal in \(\mathbb Z[1/b]\). This definition is ours. The source supplies no \(e_{\rm Liu}\) with the proposed characteristic-exclusion property.

| Group | \(E=A U\) | Support of \(E\) | Sharp mixed localization \(P_h\) | Primes lost from scalar support | Exact \(E/P_h\) | Newly admitted \(p\) |
|---|---|---|---:|---|---|---|
| \(G_2\) | \(2^{28}3^7 5^4 U\) | \(\mathcal P_{12}\) | 30 | 7, 11 | \(2^{27}3^6 5^3 U\) | ∅ |
| \(F_4\) | \(2^{124}3^{36}5^{18}7^{10}11^6 U\) | \(\mathcal P_{48}\) | 2310 | \(\mathcal P_{48}\setminus\mathcal P_{12}\) | \(2^{123}3^{35}5^{17}7^9 11^5 U\) | ∅ |
| \(E_6\) | \(2^{192}3^{54}5^{26}7^{17}11^8 U\) | \(\mathcal P_{72}\) | 2310 | \(\mathcal P_{72}\setminus\mathcal P_{12}\) | \(2^{191}3^{53}5^{25}7^{16}11^7 U\) | ∅ |
| \(E_7\) | \(2^{340}3^{105}5^{51}7^{32}11^{18}13^{13}17^9 U\) | \(\mathcal P_{126}\) | 510510 | \(\mathcal P_{126}\setminus\mathcal P_{18}\) | \(2^{339}3^{104}5^{50}7^{31}11^{17}13^{12}17^8 U\) | ∅ |
| \(E_8\) | \(2^{670}3^{210}5^{100}7^{66}11^{38}13^{31}17^{22}19^{18}23^{14}29^{10} U\) | \(\mathcal P_{240}\) | 6469693230 | \(\mathcal P_{240}\setminus\mathcal P_{30}\) | \(2^{669}3^{209}5^{99}7^{65}11^{37}13^{30}17^{21}19^{17}23^{13}29^9 U\) | ∅ |

Every prime in the following row-specific \(U\) comes solely from \(m!\). Juxtaposition in formulas denotes multiplication. The code blocks separate factors by spaces.

```text
G2   7 11
F4   13^3 17^2 19^2 23^2 29 31 37 41 43 47
E6   13^5 17^4 19^3 23^3 29^2 31^2 37 41 43 47 53 59 61 67 71
E7   19^6 23^5 29^4 31^4 37^3 41^3 43^2 47^2 53^2 59^2 61^2 67 71 73 79 83 89 97 101 103 107 109 113
E8   31^7 37^6 41^5 43^5 47^5 53^4 59^4 61^3 67^3 71^3 73^3 79^3 83^2 89^2 97^2 101^2 103^2 107^2 109^2 113^2 127 131 137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239
```

For the five signed decimal expansions, signed hashes, prime valuations, dimension and degree factors, and modular certificates see [ORACLE.txt](ORACLE.txt). Sections 5–7 give the proof and a second table for **integer magnitudes**, keeping localization and gcd separate.

## 2. Which prime and which coefficient?

The [local abstract](../../../portals_dec29_dissection_jihaoliu/raw/jihaoliu_abs_2612.0205.txt) identifies Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*, **liuXiv:2612.0205 v2**, revised 29 December 2026. I use the local version, without assuming arXiv publication or independent validation of the paper. All line ranges refer to the [full text](../../../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt), counting LF, with [Door 12's numbered extract](../door12_liu_exceptional_sheaf_audit/LIU_V2_LF_EXTRACT.txt) for §§10–12. The text layer sometimes loses bars, hats and fraction bars. See also [Door 12 §§1, 5](../door12_liu_exceptional_sheaf_audit/DOOR12_LIU_2612_0205_SHEAF_AUDIT_REPORT.md).

* Lines 7–11, 209–249 and 251–275 give the advertised range of Theorems 1.2 and 1.3, including the split exceptional cases in small characteristic. In Theorem 1.2 the target is quasi-split, the map is admissible, and the matching is at the specified unramified places. Theorem 1.3 concerns semisimple parameters for quasi-split groups. The conclusions and all other hypotheses stay in force.
* Set-up 2.1, 478, 510–518, and Set-up 10.1(1)–(4), 9203–9213, distinguish residue characteristic \(p\) from the auxiliary prime \(\ell\ne p\). The generic fiber in §10 has characteristic zero. The complexes have coefficients \(\Lambda=\overline{\mathbb Q}_\ell\). Use \(q\) below for an arithmetic test prime, independently of either.
* For every nonzero integer \(a\), \(\mathbb Z\hookrightarrow\mathbb Q\hookrightarrow\Lambda\) carries \(a\) to a unit. For example, take \(p=11,\ell=7\) in the \(G_2\) calculation. Both divide \(E\). The scalar has 7-adic valuation 1, and its inverse has valuation \(-1\) in \(\mathbb Q_7\). Neither fact conflicts with invertibility there.
* Over \(\mathbb Z_\ell\), multiplication by \(a\) on a free rank-one module has cokernel \(\mathbb Z_\ell/\ell^{v_\ell(a)}\). It is still injective. Over \(\mathbb F_\ell\) the same endomorphism is zero if \(\ell\mid a\). On general torsion modules cancellation may fail. These facts concern a chosen lattice or reduction. They give no failure of an eigencomplex theorem, even with such coefficients, just from one constituent.

There are three exact answers for the **fixed** scalar. Its nonvanishing over \(\Lambda\) excludes no \(p\). If one asks for the reduced rational denominator of its inverse, it is exactly \(E\), since \(1/E\) is in lowest terms. If one asks for the smallest positive localization parameter to make that inverse available over \(\mathbb Z\), it is \(P_m\). Indeed \(E\) is a unit in \(\mathbb Z[1/b]\) iff \(E\mid b^k\) for some \(k\), equivalently every prime of \(E\) divides \(b\). This proves minimality and the equality \(\mathbb Z[1/E]=\mathbb Z[1/P_m]\). The fixed ratio is \(\prod_{q\le m} q^{v_q(E)-1}\) over primes and is expanded for each group in the oracle. No prime drops in this step.

## 3. Source audit and the fixed scalar

### 3.1. The proof in order

The relevant notation is local. I found no table or definition of group denominators \(e(G),c(G),N(G)\) in this argument. In Lemma 10.11, \(N=|\Phi|/2\) and \(c\) is a first Chern class. In Lemma 10.12, \(e\) is an operator. The scalar display following (10.3) is **unnumbered**. It is easy to confuse that display with the equation.

| Source location | Contribution |
|---|---|
| 9145–9185, 9607–9631, 9640–9679 | Part 3 describes two different Higgs-field cases. The split derived group \(G\) of Set-up 10.7 is simple and simply connected. Permitted relative positions here are cocharacters of \(G\), hence in the coroot lattice \(Q^\vee\). |
| Set-up 10.8(8)–(16), 9727–9768, 9778–9794 | The chain construction already allows stepwise representations \(V_h\), with the Schubert bound given by the highest weight of that step. The auxiliary embedding for projectivity does not enter a root pairing or factorial. |
| Lemma 10.11(1), 10024–10056, (10.2) | A torus reduction splits the adjoint bundle into trivial zero weights and all the root lines. Its \(c_m\), \(m=\#\Phi\), is the product of their first Chern classes. This is usually below the rank of the bundle. |
| Lemma 10.11(2), 10057–10103 | Pullback to the flag bundle is injective via a trace of degree \(d>0\). Sections of the dual root lines have empty common zero locus under the given hypotheses. This gives the vanishing used in (10.11). The degree is computed in §4 below. |
| Lemma 10.12, 10104–10115, 10123–10148 | Exactly \(m\) moving sites and a separate marker \(x_0\). Each moving site has \(V_{2\rho^\vee}\). There is no extra moving leg for the marker. |
| 10150–10195, (10.3), 10211–10227, (10.4) | \(P=\prod_i(1-\mathrm{fold}_i^*)\) is an integral polynomial in commuting idempotents. It extracts the all-plus supported term. \(PA=\mathrm{gys}(e)\). Support only needs the underlying closed locus. |
| 10245–10355, (10.5) | Gluing preserves the steps at each site. Fusion, purity and proper direct image produce a \(\widehat G\)-equivariant endomorphism of \(V^{\otimes m}\) over the characteristic-zero generic fiber. |
| 10356–10367, 10375–10385 | On the section twisting by \(2\rho^\vee\sum_i x_i\) the open orbit has a unique chain. Each root gives \(\pm\langle\beta,2\rho^\vee\rangle\sum_i[N_i]\). This is the source of every factor of \(2^m H^2\) below. |
| 10387–10398 | The fold kills its own divisor class and fixes the others. The projector retains the monomials involving all variables. The \(m!\) surviving words give \(m!\) times the transverse diagonal class. This is the source of every factorial valuation. |
| 10400–10427 | Support splits off. Only the multiplicity-one summand of highest weight \(2m\rho^\vee\) reaches this orbit. The coefficient on this summand determines the displayed scalar. |
| Theorem 10.13 and Corollary 10.14, 10428–10505, (10.6) | Under the stated hypothesis on generic Hecke eigenisomorphisms with extending lisse factors, the geometric Borel and the failure of descent, the conclusion is \(\mathrm{van}_f(F)_o=0\), or the corresponding family statement. No scalar bound on \(p\) occurs. |
| 10510–10550, 10559–10582, 10612–10637, (10.7)–(10.9) | The proof chooses the indicated open and representation. The characteristic-zero residue case contradicts the Borel hypothesis. ULA extension and naturality carry the operator to \(\mathrm{id}_R\otimes e_\rho\). |
| 10645–10706, (10.10), (10.11) | Specialization gives \(PA_s=\mathrm{gys}(\mathrm{id}_K\otimes e_\rho)\). Lemma 10.10, Corollary 10.5 and Lemma 10.11(2) give \(A_s=0\). Equation (10.11) is a vanishing of a restricted Chern class. |
| 10707–10730, Step 5 | A nonzero cohomology group of \(K\) would split off a shifted copy of the field. Gysin injectivity would give \(e_\rho=0\). Its Cartan summand survives by the tensor unit and pairing, whose composite is the nonzero dimension. The scalar on that summand is nonzero, a contradiction. |
| 10738–10784, (10.12) | Passage from the \(L\)-group via functions on the finite quotient and the identity-point projector. This is a characteristic function idempotent, with no factorial. |
| 13884–13917, 13953–13972, Theorem 12.9, (12.48)–(12.49) | In the vertical case the Borel branch invokes 10.13 or 10.14. Lemma 11.3 handles the other branch. The downstream uses include 30825–30844, 31235–31236 and 31786–31799. |
| Theorem 25.6, 33187–33240, 33241–33277, (25.11) | The auxiliary prime differs from \(p\). The occurrence result feeds Proposition 3.8, Theorem 1.3 and then Theorem 1.2. There is no exclusion list built from the Cartan scalar. |

### 3.2. Prime-by-prime derivation

Define \(r=\mathrm{rank}(G)\), \(N=\#\Phi^+\), \(m=2N=rh\), \(H=\prod_{\beta>0}\mathrm{ht}(\beta)\). For the Cartan matrix \(a_{ij}=\langle\alpha_j,\alpha_i^\vee\rangle\), start from the coordinate vectors and close under \(x\mapsto x-(a_i x)e_i\). The simple reflections generate the roots this way. Transpose the matrix for coroots. Summing the positive coroots gives the coordinates of \(2\rho^\vee\) and its pairings with the simple roots are all 2. In the following table \(b_i\) are the exponents. The oracle checks for each height \(t\) that the number of positive roots of that height is \(\#\{i:b_i\ge t\}\), hence \(H=\prod_i b_i!\). No table of scalar values is required.

| Type | \(N,m,h\) | \(b_i\) | \(2\rho^\vee\) in simple coroots | \(H\) |
|---|---|---|---|---|
| \(G_2\) | 6,12,6 | 1,5 | 6,10 | \(2^3 3\,5\) |
| \(F_4\) | 24,48,12 | 1,5,7,11 | 22,42,30,16 | \(2^{15}3^7 5^4 7^2 11\) |
| \(E_6\) | 36,72,12 | 1,4,5,7,8,11 | 16,22,30,42,30,16 | \(2^{25}3^{10}5^5 7^3 11\) |
| \(E_7\) | 63,126,18 | 1,5,7,9,11,13,17 | 34,49,66,96,75,52,27 | \(2^{47}3^{22}5^{10}7^6 11^3 13^2 17\) |
| \(E_8\) | 120,240,30 | 1,7,11,13,17,19,23,29 | 92,136,182,270,220,168,114,58 | \(2^{97}3^{47}5^{21}7^{14}11^8 13^6 17^4 19^3 23^2 29\) |

Let \(D_i=[N_i]\) denote the moving divisors of Lemma 10.12. The adjoint Chern class along the chosen chain is
\[
 \prod_{\beta\in\Phi} (2\mathrm{ht}(\beta))\, (D_1+\cdots+D_m)^m
 =(-1)^N 2^m H^2 (D_1+\cdots+D_m)^m .
\]
The common convention sign disappears since \(m\) is even. The sign from the \(N\) negative roots remains. In degree \(m\), a word in \(m\) letters using them all is a permutation. Consequently
\[
 e_{\rm Cartan}=(-1)^N m!\,2^m H^2,\qquad
 v_q(E)=\underbrace{\sum_{j\ge1}\lfloor m/q^j\rfloor}_{10387\text{–}10398}
   +\underbrace{m[\,q=2\,]}_{10105\text{–}10107,\ 10375\text{–}10385}
   +\underbrace{2\sum_i\sum_{j\ge1}\lfloor b_i/q^j\rfloor}_{10053\text{–}10056,\ 10375\text{–}10385}.
\]
Counting multiples of each \(q^j\) proves the factorial formula. This partitions *every* valuation. For \(q>h\), use the \(U\) row of §1 and put zero in both other columns. For \(q\le h\), the following entries are in increasing prime order.

| Type | \(q\) | From \(m!\) | From \(2^m\) | From \(H^2\) | Total |
|---|---|---|---|---|---|
| \(G_2\) | 2,3,5 | 10,5,2 | 12,0,0 | 6,2,2 | 28,7,4 |
| \(F_4\) | 2,3,5,7,11 | 46,22,10,6,4 | 48,0,0,0,0 | 30,14,8,4,2 | 124,36,18,10,6 |
| \(E_6\) | 2,3,5,7,11 | 70,34,16,11,6 | 72,0,0,0,0 | 50,20,10,6,2 | 192,54,26,17,8 |
| \(E_7\) | 2,3,5,7,11,13,17 | 120,61,31,20,12,9,7 | 126,0,0,0,0,0,0 | 94,44,20,12,6,4,2 | 340,105,51,32,18,13,9 |
| \(E_8\) | 2,3,5,7,11,13,17,19,23,29 | 236,116,58,38,22,19,14,12,10,8 | 240,0,0,0,0,0,0,0,0,0 | 194,94,42,28,16,12,8,6,4,2 | 670,210,100,66,38,31,22,18,14,10 |

In \(G_2\), short root first, the six positive roots are \(10,01,11,21,31,32\) in simple coordinates. Their pairings are \(2,2,4,6,8,10\). Thus
\[
 58\,982\,400=(2\cdot2\cdot4\cdot6\cdot8\cdot10)^2=2^{18}3^2 5^2,\qquad
 12!=479\,001\,600=2^{10}3^5 5^2 7\,11.
\]
The product is \(28\,252\,663\,971\,840\,000\). The height-five pair contributes two fives and slots 5 and 10 in \(12!\) contribute the other two. Slots 7 and 11 account for their respective primes in full. Changing an lcm or ignoring order would give the wrong coefficient. Independently the oracle evaluates \(\sum_{j=0}^m(-1)^{m-j}\binom mj j^m=m!\) by inclusion–exclusion.

## 4. Other constants and what they control

### 4.1. The flag trace can use a smaller class

Liu's unnumbered trace identity at 10065–10071 is \(q_*(c^N q^*a)=d\,a\), with \(c=c_1(\omega_q^{-1})\). Here \(q\) denotes the flag morphism in the source. Its degree is exactly \(d=2^N N!\). The split flag and anticanonical bundle extend over \(\mathbb Z\), with constant Hilbert polynomial by flat projectivity. In characteristic zero the anticanonical weight is \(2\rho\) by the tangent root decomposition. [Borel–Weil](https://www.math.columbia.edu/~woit/LieGroups-2012/borelweil.pdf) and the [Weyl dimension formula](https://www.math.columbia.edu/~woit/LieGroups-2012/weylcharacter.pdf#page=7) give \((2t+1)^N\) sections for its \(t\)-th power. For large \(t\) this is the Hilbert polynomial, with leading coefficient \(d/N!\). The oracle checks the \(N\)-th finite difference. This trace uses one more integer, independently of the Cartan computation.

**Replacement.** Use \(c_N(T_q)\) in the projection formula. Its degree on the split flag equals \(\#W\). Indeed compute on the characteristic-zero fiber, where a regular torus element of the Lie algebra gives a vector field whose zeros are the Borels containing the torus. They are indexed by \(W\), and the differential at each is invertible by the root-space description. The top Chern number counts these simple zeros. The relative tangent bundle extends on the smooth split flag over \(\mathbb Z\), and proper pushforward of the top Chern class commutes with specialization, so the degree is the same on every geometric fiber. For a twisted flag bundle the trace of the class is checked on geometric fibers in degree zero. Thus the same argument gives \(q_*(c_N(T_q)q^*a)=\#W\,a\). This proves the injection with \(\#W\) inverted whenever the indicated trace and projection formula are available. It supplies no proof that \(\#W\) is minimal. For \(G_2\) the trace factor falls from \(46\,080\) to \(12\). This change alone leaves the eigenvalue unchanged.

### 4.2. Dimensions, pinning and other potential confounders

For \(V=V_{2\rho^\vee}\) and \(V_1=V_{2m\rho^\vee}\), the same dimension formula on the dual system gives \(3^N\) and \((2m+1)^N\). The second number occurs in Step 5. For example \(97\mid\dim V_1\) for \(F_4\) although \(97\nmid E\). Treating every nonzero scalar in the proof as a forbidden residue characteristic is inconsistent even with the proposed list.

| Group | \(\#W\) | Flag \(d\) | \(\dim V_1\) | \(2h^\vee\) |
|---|---:|---|---|---:|
| \(G_2\) | 12 | \(2^6 6!\) | \(5^{12}\) | 8 |
| \(F_4\) | 1152 | \(2^{24}24!\) | \(97^{24}\) | 18 |
| \(E_6\) | 51840 | \(2^{36}36!\) | \(5^{36}29^{36}\) | 24 |
| \(E_7\) | 2903040 | \(2^{63}63!\) | \(11^{63}23^{63}\) | 36 |
| \(E_8\) | 696729600 | \(2^{120}120!\) | \(13^{120}37^{120}\) | 60 |

The program computes \(\#W\) recursively. The stabilizer of a fundamental weight is the parabolic on its zero simple pairings, so its orbit size times that parabolic order gives the next order. It compares with \(\prod_i(b_i+1)\). For \(h^\vee=1+\mathrm{ht}(\theta^\vee)\), \(\theta\) is the highest long root. With long squared length 2 and \(s_i=2/(\alpha_i,\alpha_i)\), the coefficients of \(\theta^\vee\) are \(\theta_i/s_i\). The oracle also checks the adjoint trace identity \(\sum_{\beta>0}\langle\beta,\alpha_i^\vee\rangle^2=2h^\vee s_i\).

| Source | Distinction from the collision coefficient |
|---|---|
| 709–721, 786–790, Set-up 2.1(8) and following discussion | Excursion operators use regular functions invariant on both sides and simultaneous eigenvalues over a characteristic-zero field. |
| 9145–9155, 10791–10797, 25829–25837, 26102–26113 | Restrictions using the order of \(W\) describe earlier results of Hu. Liu contrasts them with the arbitrary-\(p\) problem, including wild inertia. |
| Lemma 11.1, (11.1), 10799–10841, 10914–10927 | The connected-center extension uses \(n_i=\lceil\langle\varpi_i,\rho^\vee\rangle\rceil\). The selected values are 8 in \(E_6\) and 14 in \(E_7\). The same passage confirms the lattice distinction in §5. |
| Set-up 10.7(1), 9609–9611, Set-up 12.1(10),(14), 11679–11705, 11739–11743, Proposition 12.2(4), 12139–12163, 12203–12212, (12.8), and 12503–12511, 12927–12930 | Nodal stabilizers must have invertible orders where specified. The averaging in (12.8) is on the generic curve of characteristic zero. The horizontal case has residue characteristic zero. In the vertical case the curve is smooth and the ramification condition is explicitly different. |
| Lemma 12.7, 13218–13230, 13352–13459, (12.31), (12.34) | Height gradings and the folded \(E_6\) table use a triangular calculation with signs. The oracle checks the ten fixed roots of height at least two, the ten paired orbits, and the other summands in each row. No division by a height is used in this table. |
| Set-up 13.1, 14056–14069, 14118–14147, Lemma 14.7 (14.16) at 16585–16595 and 16856–16864, Proposition 14.12 at 17240–17251 | Killing form, invariant degrees and Taylor coefficients \(\partial^j/j!\) in the characteristic-zero oper argument. The Taylor index has no fixed relation to the number of moving legs. |
| Proposition 15.6, 18925–18976, 19023–19054, 19091–19132, (15.17)–(15.19) | The antisymmetrizer uses \(1/j!\) on \(j\) tensor factors. Here \(n=\dim\widehat{\mathfrak g}\), with \(n=78\) in the exceptional \(E_6\) case of Part 4. The \(n+1\) antisymmetrizer acts by zero. The \(n\)-fold one has a genuine \(n!\) denominator on the ordinary tensor lattice, as seen by applying it to an ordered tensor of distinct basis vectors. The coefficients are \(\pm1/n!\). This is a different operator and coefficient setting. |
| Lemma 15.8, 19205–19231, 19239–19272, (15.20) | The determinant-line class gives a nonzero multiple of the Killing tensor. The root **sum** gives absolute degree 24 on the selected \(E_6\) line, by the trace calculation above and simple pairing 1. |
| Steinberg citations 15376, 17418, 24331, 26089 and Set-up 19.1(c), Lemmas 19.2 and 19.4, 23130–23142, 23210–23217, 23319–23331 | Torsor or Borel facts and the invariant discriminant argument are separate. There is a second occurrence of a product of roots, with double vanishing along the reflecting hyperplanes, in the characteristic-zero discriminant. It supplies no extra multiplier in (10.3). |
| Proposition 20.2(4), 25190–25229, 25305–25355 | The coefficients \(n_i\ne0\) in \(\sum n_i e_i\) specify a normalization of a pinning. Lemma 11.1 uses the same letter for its separate ceiling calculation. |
| Set-up 22.8, 28383–28392, (22.11), 28433–28449, 28481–28499, Lemma 22.9 at 28797–28807, Proposition 24.2 at 30978–30998 | There **is** a displayed \(c_1(L_{\rm det})/(2h^\vee)\) in the dual pinning. The coefficient field already contains that inverse. In the comparison, preserving the unscaled class implies preserving the scaled class by linearity. This does not establish the same pinning over an integral base. |
| 30403–30414, Proposition 25.2 at 32823–32838 and 32974–32979, (25.8) | Kostant's slice is used in characteristic zero. The final generalized-eigenspace argument uses an operator with nonzero eigenvalue difference, depending on the system of eigenvalues. There is no universal product of these differences in Lemma 10.12. |

This is a dependency audit of the proposed integer. The full-text searches and bounded passages do not amount to constructing integral models for all 396 pages.

## 5. Changing the leg labels

### 5.1. Sharp result when all labels agree

Put \(L=Q^\vee\), write \(x_i=\langle\alpha_i,x\rangle\) for simple-root coordinates on \(P^\vee\), and put
\[
 D(x)=\prod_{\beta>0}\langle\beta,x\rangle,\qquad F(x)=D(x)^2.
\]
For one dominant \(\lambda\in L\) repeated on all sites, the signed coefficient is \((-1)^Nm!D(\lambda)^2\) by the same root-line calculation. Singular \(\lambda\) gives zero. For regular dominant \(\lambda\) the dual Weyl dimension formula gives
\[
 D(\lambda)=H\dim V_{\lambda-\rho^\vee}^{\rm sc}.
\]
Here the superscript refers to the simply connected cover of the dual group, allowing \(\lambda-\rho^\vee\) to be any dominant coweight. This is an arithmetic identity. The actual Satake labels must lie in \(L\). Reflecting a regular element to the dominant chamber changes \(D\) only by a sign.

For \(G_2,F_4,E_6,E_8\), \(\rho^\vee\in L\) by the even rows of the \(2\rho^\vee\) table. Thus \(B=\gcd_{x\in L}D(x)=H\), attained at \(\rho^\vee\). In \(E_7\), the kernel condition on simple-root coordinates for membership in \(L\) is \(x_2+x_5+x_7=0\bmod 2\). The Cartan rows lie in this kernel and have index 2. The weight \(\rho^\vee\) has odd class. The possible \(\mu=\lambda-\rho^\vee\) run through all dominant weights of odd class. The fundamental dimensions in order are
\[
 133,\ 912,\ 8645,\ 365750,\ 27664,\ 1539,\ 56.
\]
They follow by replacing each height \(t\) by \(t+\beta_i\) in the numerator of the dimension formula. The three odd-class fundamental dimensions have gcd 8. Every odd-class irreducible has dimension divisible by 8. Indeed the tensor product of fundamentals prescribed by its highest weight includes an odd factor, contains the highest constituent once and has only lower remaining highest weights, all of the same class. Induction in dominance proves the assertion. Conversely \(\rho^\vee+\varpi_i^\vee\) for \(i=2,5,7\) are permitted labels. This proves \(B=8H\). The least positive dimension here is 56 since the dimension product is nondecreasing in every fundamental coordinate and an odd coordinate is required.

It follows that the repeated-label gcd \(R=m!B^2\) has exact ratios \(E/R=2^{12},2^{48},2^{72},2^{120},2^{240}\) in group order. In \(E_7\) the least nonzero magnitude for **one** repeated label is \(49R\), which does not divide \(E\). The gcd is attainable by an integer combination. All repeated-label gcds retain every prime through \(m\). This rules out removing 7 or 11 in \(G_2\) by a uniform change of representation alone.

### 5.2. Mixed-label replacement for the Cartan calculation

**Lemma.** Under the same generic, characteristic-zero Satake and chain hypotheses, place \(V_{\lambda_i}\) at site \(i\) with arbitrary dominant \(\lambda_i\in L\). On the highest summand \(V_{\sum_i\lambda_i}\) the analogue of (10.3) has coefficient
\[
 (-1)^N T(\lambda_1,\ldots,\lambda_m),\qquad
 T=[t_1\cdots t_m] F\left(\sum_i t_i\lambda_i\right).
\]
This statement concerns a coefficient computed in characteristic zero, with an integer formula. The proof does not require an integral intermediate-extension theorem.

**Proof.** Set-up 10.8(10)–(13) allows varying representations. Attach the label to the **site** as its position in the ordered chain changes. On a chart overlap only disjoint modifications commute. Their kernels and reductions near \(x_0\) are preserved by the same disjoint-support identification at 10245–10277. The order within each coincident block is unchanged. The product of the labeled Schubert varieties still gives the local chain model. For a tuple of kernels, intermediate extension from the distinct-site locus and its identification on fusion follow from [Richarz, Proposition 3.22 and Theorem 3.24](https://ems.press/content/serial-article-files/26224?nt=1#page=15). The identifications agree on overlaps by intermediate-extension uniqueness. The support splitting (10.4) is independent of the labels. For (10.5), on the chain model the kernels pull back from the Schubert factors and the smooth diagonal is on the base. Purity there and proper direct image give the same shift and twist. The resulting endomorphism is on \(\bigotimes_i V_{\lambda_i}\) by the diagonal Satake equivalence.

Use the torus section twisting by \(\sum_i\lambda_i x_i\). For a coincident block \(J\), its position is \(\sum_{i\in J}\lambda_i\). Convolution for dominant labels is an isomorphism over that orbit by [Richarz, paragraph before Corollary 5.3](https://ems.press/content/serial-article-files/26224?nt=1#page=24). All steps are open there, so the shifted stalk has rank one. The fiber at the marker sees the plus steps, giving root divisor \(\pm\sum_i\langle\beta,\lambda_i\rangle N_i\). Multiplying all root classes gives \((-1)^N F(\sum_i D_i\lambda_i)\). The projector retains just the coefficient of \(\prod_i D_i\). The unique highest constituent is the only one supported on the top orbit. This proves the formula, including for singular individual weights.

For use in the rational proof, (10.6)–(10.8) allow the external product of these site representations. Naturality under fusion carries the new endomorphism through (10.9). The specialization of the external products in (10.10) uses only the extending lisse factors, and the vanishing (10.11) uses the same \(c_m\) and regularity locus for the labeled chains. A nonzero \(T\) therefore suffices in Step 5, since the new highest constituent has positive dimension. This change requires the same input hypotheses on all representations. In particular it constructs no new eigenobject.

### 5.3. Integer meaning and an explicit \(G_2\) solution

Let \(M\) be the positive generator of the ideal in \(\mathbb Z\) generated by these \(T\)'s. Every \(x\in L\) is the difference of two dominant labels, by adding a sufficiently large multiple of \(2\rho^\vee\). Thus multilinearity permits all of \(L\). In **any integral basis** \(v_i\) of \(L\), if
\[
 F\left(\sum_{i=1}^r x_i v_i\right)=\sum_{|a|=m}c_a x^a,
 \qquad M=\gcd_{|a|=m}\left(c_a\prod_i a_i!\right),
\]
the second equality follows by taking \(a_i\) copies of \(v_i\) and expanding. Each monomial assignment has \(\prod_i a_i!\) orderings. Conversely these entries generate every evaluation by multilinearity. More explicitly, multilinearity here comes from the coefficient in §5.2, and the same entry can be computed without dividing by any factorial,
\[
 T(\lambda_1,\ldots,\lambda_m)
 =\sum_{J\subseteq\{1,\ldots,m\}}(-1)^{m-\#J} F\left(\sum_{j\in J}\lambda_j\right).
\]
Indeed inclusion–exclusion kills every monomial missing a slot, and degree \(m\) forces exponent one on each surviving slot. Thus \(M\mid R\mid E\). Gcd combinations refer to **integers**. Endomorphisms of different tensor products need not have a common domain.

For \(G_2\) the fundamental coweights form a lattice basis, and
\[
 F(x,y)=[xy(x+y)(2x+y)(3x+y)(3x+2y)]^2.
\]
The following are all nonzero entries \(T_i\) for \(i\) first and \(12-i\) second fundamental coweights.

| \(i\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(c_{i,12-i}\) | 4 | 60 | 385 | 1380 | 3022 | 4140 | 3465 | 1620 | 324 |
| \(T_i/345600\) | 84 | 378 | 1078 | 2415 | 4533 | 7245 | 9702 | 10206 | 6804 |

In particular \(1846 T_4-439 T_6=345600\). The table and identity prove the exact minimum valuations \(9,3,2\) at \(2,3,5\), and zero at every other prime. The ratio \(E/M=81\,749\,606\,400\).

**One tuple, with no new prime in the eigenvalue.** Use two copies of \((1,0)\), six of \((0,1)\), and \((1,5),(1,7),(4,3),(18,5)\). Equivalently contract the last four slots by replacing the list \(T_i\) successively by \(yT_i+xT_{i+1}\) for each label \((x,y)\), then take index 2. This gives \(2\,548\,039\,680\,000=2^{24}3^5 5^4\), exactly \(E/11088\). The sum is \((26,26)=26\rho^\vee\), so the top dimension is \(27^6=387\,420\,489\). The script independently takes the permanent of the \(12\times12\) matrix of all signed root pairings using a subset recursion. Both integers reduce to units in both \(\mathbb F_7\) and \(\mathbb F_{11}\).

For \(F_4\) the Cartan determinant is also 1. The oracle expands the 48 linear factors by integer convolution in four variables. Starting from coefficient 1 at the zero vector, each factor \(\sum b_i x_i\) adds \(b_i c_a\) to the new coefficient at \(a+e_i\). Induction gives the entire polynomial. All factors in the positive-root square have nonnegative coefficients. The sum of coefficients is checked against \(H^2\). There are 11,249 nonzero entries and the gcd formula gives exactly \(2^{38}3^{16}5^8 7^4 11^2\).

## 6. Sharp mixed prime support for all five types

**Theorem.** For the mixed Cartan coefficient on \(Q^\vee\), \(\operatorname{rad}(M)=P_h\). The proof gives a lower obstruction for each retained prime and a finite certificate for each removed prime. The following argument is additional to the source.

### 6.1. Why every small prime survives

On the lattice \(L\), \(D(x)\in B\mathbb Z\) by §5.1. In particular \(F(x)\) is divisible by \(B^2\). The multilinear coefficient of \(D\) in \(N\) labeled slots is the signed subset sum of its evaluations, hence is divisible by \(B\). To polarize \(D^2\), partition the \(2N\) slots between two copies of \(D\), each using \(N\) slots. Complementary choices have the same product and are distinct. Thus \(2B^2\mid M\). The height table contains each height from 1 through \(h-1\). Since each of the five \(h\)'s is composite, every prime \(\le h\) divides \(H\). For \(G_2\) this already proves \(5^2\mid M\).

There is an independent obstruction. If \(q\le h\), then \(m=rh>r(q-1)\), so some \(a_i\ge q\) in every basis monomial of degree \(m\). The corresponding factorial kills every entry modulo \(q\). This argument applies to **any integral homogeneous polynomial of the same degree in rank \(r\)**.

**How structural is the degree?** Consider universal characteristic classes whose restrictions to a torus are integral Weyl-invariant polynomials and which vanish under the nonzero Borel-annihilating section hypothesis of Lemma 10.11(2) for arbitrary bases. Over characteristic zero fix a root \(\beta\) and reduce to \(S=(\ker\beta)^\circ\). A constant nonzero covector supported on the \(\beta\) line is \(S\)-invariant and kills the Borel whose positive system omits \(\beta\). Thus all \(S\)-bundles supply the required section after extension of structure group. Testing products of projective spaces with the tautological line bundles, of dimensions greater than the degree, detects each polynomial coefficient on \(S\). The restriction must vanish on \(\beta=0\). Reflection invariance makes the polynomial even in the normal coordinate, so it is divisible over \(\mathbb Q\) by \(\beta^2\). Distinct positive roots are nonproportional, hence the polynomial contains \(F\). The simple-coroot evaluations of every root have gcd 1 in these five types, checked by the oracle. Gauss's lemma makes \(F\) primitive and the quotient integral on \(L\). Any nonzero such restriction has degree at least \(m\). In the same full polarization, even the entries of \(F\) times a higher-degree integral polynomial are multiples of \(M\), by distributing the slots between the factors. This proves a method-specific obstruction. A class only required to vanish on one particular geometric family, a different operation on the cohomology, or detection on another summand is outside this argument.

### 6.2. Why all larger primes disappear from the gcd

It suffices to consider \(h<q\le m\), since \(M\mid E\). For these primes the index \(d_L=[P^\vee:L]\) is a unit modulo \(q\). Work in fundamental coweight coordinates over \(\mathbb F_q\). A label along a coordinate axis can always be lifted using \(d_L\) times the fundamental coweight and multiplication by an integer inverse of \(d_L\bmod q\). The factorial formula in §5.3 therefore gives the criterion
\[
 q\nmid M \quad\Longleftrightarrow\quad
 F\ne0\quad\text{in}\quad
 \mathbb F_q[x_1,\ldots,x_r]/(x_1^q,\ldots,x_r^q).
\]
Indeed a surviving monomial has every exponent \(<q\) and all the associated factorials are units. When no monomial survives, every polar entry is zero modulo \(q\).

Here is a certificate avoiding a full \(E_8\) expansion. Put \(q=kh+s\), \(1\le s<h\), and \(S_j(x)=\sum_{\beta>0}\beta(x)^j\) for even \(j\). Choose nonnegative \(u,v\) with \(2u+8v=r(s-1)\). Define
\[
 A(x)=S_2(x)^u S_8(x)^v
 \prod_{\beta>0}\prod_{j=0}^{k-1} \big(\beta(x)^2-j^2\big).
\]
This is \(W\)-invariant and contains \(F\). Its degree is at most \(km+r(s-1)=r(q-1)\). In the finite-field sum of any polynomial of at most that degree the only contributing monomial is \(\prod_i x_i^{q-1}\). Indeed summing a constant in one variable gives \(q=0\), and the positive powers sum to \(-1\) exactly at multiples of \(q-1\) and to zero otherwise. Thus
\[
 [x_1^{q-1}\cdots x_r^{q-1}]A=(-1)^r\sum_{x\in\mathbb F_q^r} A(x).
\]
A nonzero result certifies \(F\) survives, since the ideal of the \(q\)-th powers cannot contain a polynomial with this monomial.

**Exact sum reduction.** The grid is \(P^\vee/qP^\vee\). Lift it to \(P^\vee/qQ^\vee\), multiplying the sum by \(d_L\). Terms on the affine reflection walls vanish from the \(j=0\) factors. The group \(W\ltimes qQ^\vee\) acts simply transitively on the open alcoves, with fundamental alcove \(x_i>0,\ \theta(x)<q\), for highest root \(\theta\). This is the usual [affine Weyl alcove theorem](https://www.lamfa.u-picardie.fr/agarnier/unpub/fund_dom_KP.pdf#page=5), rescaled by \(q\). Each regular orbit in the lifted finite grid has order \(\#W\) and exactly one representative in this alcove. In fact an element fixing an interior point must preserve its alcove and hence be the identity. All summands are translation invariant modulo \(q\).

In the alcove, \(x_i\le\beta(x)\le\theta(x)\) whenever the positive root \(\beta\) contains the \(i\)-th simple root. The nonzero shifted products require and, for those factors, are guaranteed by
\[
 x_i\ge k,\qquad \theta(x)\le q-k.
\]
Necessity follows by testing the simple roots and \(\theta\), and sufficiency by the bounds just given. Writing \(x=k\mathbf1+y\) and \(\theta=\sum_i b_i'\alpha_i\) gives precisely \(\sum b_i'y_i\le s\), since \(\sum b_i'=h-1\). Consequently the exact residue is
\[
 (-1)^r\,\frac{\# W}{d_L}
 \sum_{\substack{y\in\mathbb Z_{\ge0}^r\\\sum b_i'y_i\le s}} A(k\mathbf1+y)
 \pmod q .
\]
The slack here is **\(s\)**. The remaining polynomial degree is **\(r(s-1)\)**. Confusing the two changes the sum.

**Finite verification.** The function named `witness` enumerates this simplex recursively in simple-root coordinates. Each positive nonsimple root is the sum of a previously computed root and a simple one. The program checks the addition circuit and uses it to evaluate all roots. For each test it tries \(v=0,1,\ldots,\lfloor r(s-1)/8\rfloor\), with \(u=(r(s-1)-8v)/2\). It verifies a nonzero residue in all 92 cases. The following table plus the rule \(v=0\) at every unlisted prime specifies a witness at **each** prime of \(U\). The last column is the residue of the top coefficient, in the same order as the exceptional choices.

| Type | Tests | Largest enumerated simplex | \(q\) requiring \(v>0\) | \(v\) | Top residues for those \(q\) |
|---|---:|---:|---|---|---|
| \(G_2\) | 2 | 5 | none | — | — |
| \(F_4\) | 10 | 66 | none | — | — |
| \(E_6\) | 15 | 1254 | 23 | 2 | 21 |
| \(E_7\) | 23 | 4862 | 29,31,53 | 2,3,1 | 16,26,14 |
| \(E_8\) | 42 | 17342 | 43,47,53,59,83,89 | 2,5,9,14,2,6 | 17,27,27,6,41,18 |

Every count, \(k,s,u,v\), unscaled sum and top coefficient is recorded in [ORACLE.txt](ORACLE.txt) under the heading beginning `q k s alcove_count`. A second check compares the count times \(\#W\) to \(d_L\prod_i(h+s-b_i)\) in each case. The argument needs only the enumeration, not a general point-count formula. For \(G_2\) a direct full-grid computation gives top coefficient 5 at both 7 and 11. At \(E_8,q=31\) there is a single term at \(x=\mathbf1\), giving top coefficient 12. At \(E_8,q=59\), the 17,342 terms with \((u,v)=(56,14)\) sum to 52 modulo 59, giving top coefficient 6. The finite computations and §6.1 prove the theorem.

**Simultaneous choice.** For each removed prime choose a surviving monomial of \(F\), for example the lexicographically first, and take the associated axis labels. Every \(a_i\ge2\) because \(\prod_i x_i^2\mid F\). For each axis rescale the copies by nonzero residues summing to zero, using pairs \(1,-1\) and, for odd multiplicity, one triple \(1,1,-2\). The entry remains nonzero by multilinearity. The sum of the labels is zero modulo \(q\), so the Weyl dimension product for the highest constituent is 1 modulo \(q\) since \(H\) is a unit there. The Chinese remainder theorem in \(L\), independently in each slot, realizes all these choices simultaneously. Adding sufficiently large multiples of \(2\rho^\vee\prod_{q\mid U} q\) makes the lifts dominant. This proves simultaneous avoidance of the specified primes and keeps the top dimension a unit there. A single lifted integer can have other primes. Taking its gcd with the source value prevents any enlargement of support. The explicit \(G_2\) tuple avoids this concern directly.

## 7. Integer sharpening and the precise limits of the classification

Here \(L_0\mid M\mid C\mid E\). The number \(C\) is an explicit element of the ideal of mixed scalar values with **optimal radical**. For \(G_2,F_4\) it is the exact generator. For the three \(E\)-types, the ratio \(E/C\) is exact for this certificate and the optimum \(E/M\) could be greater. \(U\) is the entire row from §1. The table gives a prime-by-prime separation between established lower bounds and achieved exponents.

| Type | \(L_0\) | \(C\) | Exact \(E/C\) |
|---|---|---|---|
| \(G_2\) | \(2^9 3^3 5^2\) | \(2^9 3^3 5^2\) | \(2^{19}3^4 5^2 U\) |
| \(F_4\) | \(2^{38}3^{16}5^8 7^4 11^2\) | \(2^{38}3^{16}5^8 7^4 11^2\) | \(2^{86}3^{20}5^{10}7^6 11^4 U\) |
| \(E_6\) | \(2^{51}3^{23}5^{10}7^6 11^2\) | \(2^{58}3^{29}5^{12}7^7 11^3\) | \(2^{134}3^{25}5^{14}7^{10}11^5 U\) |
| \(E_7\) | \(2^{101}3^{46}5^{20}7^{12}11^6 13^4 17^2\) | \(2^{114}3^{50}5^{23}7^{14}11^7 13^6 17^4\) | \(2^{226}3^{55}5^{28}7^{18}11^{11}13^7 17^5 U\) |
| \(E_8\) | \(2^{201}3^{97}5^{44}7^{28}11^{16}13^{12}17^8 19^6 23^4 29^2\) | \(2^{218}3^{105}5^{49}7^{32}11^{17}13^{14}17^{10}19^8 23^6 29^4\) | \(2^{452}3^{105}5^{51}7^{34}11^{21}13^{17}17^{12}19^{10}23^8 29^6 U\) |

### 7.1. Lower and upper bounds for the exceptional \(E\)-types

**Lower.** Define \(f_1(n)=n!\) and \(f_{j+1}(n)=\gcd_{0\le i\le n}i!\,f_j(n-i)\). Induction on the first coordinate gives the gcd of all products of \(j+1\) factorials with arguments summing to \(n\). Thus the basis formula and §6.1 give \(L_0=\operatorname{lcm}(f_r(m),2B^2)\) as a divisor of \(M\). For the first two groups we replace this general bound by the full-enumeration value.

**Upper.** The following construction explains the program's `block_bound` recurrence and why it gives actual integer combinations. Take ordered partitions of the simple coordinates into blocks of size one or two. Assign each positive root to its first block with nonzero coefficient. For a block with \(j\) assigned roots use exactly \(2j\) labels supported in that block and the preceding blocks. Then the first block's labels can be consumed only by its assigned root factors and there are exactly enough to fill them. Inductively all blocks are forced. The full mixed coefficient factors as the product of the block polarizations. There is no binomial factor, since the slots for the blocks were fixed in advance.

The lattice in simple coordinates has full rank. For \(E_6\) its one congruence has coefficient vector \((1,0,2,0,1,2)\) modulo 3, and for \(E_7\) it has \((0,1,0,0,1,0,1)\) modulo 2. The Cartan rows lie in each kernel and their determinant is respectively 3 and 2. In \(E_8\) there is no congruence. If an earlier coordinate has nonzero congruence coefficient, use it to correct any new label without changing its current block restriction. Otherwise use the kernel of the congruence on this block. For one constrained axis multiply the axis by the modulus \(d_L\). For two constrained axes \(i,j\) with coefficients \(c_i,c_j\), take \(d_L e_i\) and \(e_j+a e_i\) with \(a\equiv-c_j/c_i\bmod d_L\). The determinant confirms that these span the kernel. Unconstrained axes are unchanged. All lifts may be made nonnegative.

For each assigned root take its pairings \((b,c)\) with the chosen axes, setting \(c=0\) in a unary block. Multiply \(\prod (bX+cY)^2\) and take the gcd of its coefficients weighted by the two factorials as in §5.3. This is computed by the three updates \(b^2,2bc,c^2\) per factor. For a fixed partition the gcd of the products equals the product of block gcds, since the choices are independent. Take the gcd over possible first blocks times the recursively computed value on the remaining coordinates. The empty set has value 1. The residual roots are exactly those supported on the remaining coordinates, so caching by subset is sufficient. This proves that the computed integer \(J\) belongs to the ideal generated by the polar values.

Set \(C_0=\gcd(J,R)\). For the three \(E\)-types use
\[
 C=C_0\bigg/\prod_{q\mid U}q^{v_q(C_0)}.
\]
This is exact integer arithmetic. Since \(M\mid C_0\) and \(\gcd(M,U)=1\) by §6, \(M\mid C\). Equivalently at each such prime a certified prime-to-\(q\) entry can be combined with \(C_0\) by Bézout to remove its \(q\)-part. If this also removes other powers one may multiply back to the specified \(C\). One use of this integer combination is entirely formal. If an element \(z\) of a common abelian group satisfies \(T(\lambda_1,\ldots,\lambda_m) z=0\) for every tuple, then \(Cz=0\). This follows by applying the integer combination to those equalities. Obtaining such a common scalar annihilation statement for torsion complexes would require an additional argument. The computation makes no assertion of divisibility of a full cohomological morphism.

### 7.2. How the three classifications apply

The requested trichotomy cannot classify *excluded characteristics* here. That set is empty. The following disjoint rule classifies every prime power for the **localization problem**, with exponents understood as copies of primes in the original factorization.

| Class | Exact assignment | Proof and limit |
|---|---|---|
| `ELIMINABLE_BY_TIGHTENING` | For every \(q\mid E\), all \(v_q(E)-1\) copies beyond the first when specifying a localization | §2 proves equality of rings. No numerical coefficient of (10.3) changes. |
| `REDUCIBLE_BY_METHOD_SWAP` | The last copy for every \(h<q\le m\) | The repeated-label factorial forces these primes. §§5–6 remove them with mixed labels. For actual integer savings see \(E/C\) above, without adding the localization savings twice. |
| `STRUCTURALLY_FORCED_OBSTRUCTION` | One copy at each \(q\le h\) for mixed localization | §§5–6 prove necessity and sufficiency for this detector. The obstruction concerns the universal integral invariant polynomial with full polarization. It has no implication of failure of Langlands in characteristic \(q\). |

For **integer** copies the full fixed formula has no coarse bound to tighten. The method change removes at least \(v_q(E/C)\) copies and forces at least \(v_q(L_0)\) in the mixed gcd. For the three \(E\)-types the intermediate copies amount precisely to the gap \(C/L_0\). Their optimality is open in this audit. Requiring one of the three labels for those copies as a fact about an optimal integer would overstate the evidence. No assertion is made about minimal integral coefficients for an unrelated proof of reciprocity.

## 8. Doors 8A, 9 and 14

[Door 8A §6](../door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md) uses two simultaneous upper caps whose sum is the attained total and a subadditive complement inequality. The complementary subsets in §6.1 above have equal contributions by symmetry of the product. There are no caps or attained extremum. The factor 2 comes directly from a fixed-point-free involution on \(N\)-subsets. The saturation theorem plays no role.

[Door 9 §3](../door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md) concerns a compact rational three-form. [Door 14 §1](../door14_split_g2_shtuka_tomography/DOOR14_SPLIT_G2_SHTUKA_TOMOGRAPHY_REPORT.md) gives a useful independent check in the split model. In its characters \(A,B\), choose simple roots \(A,B-A\). Its nonzero adjoint weights are exactly
\[
 \pm A,\quad\pm B,\quad\pm(A+B),\quad\pm(A-B),\quad\pm(2A+B),\quad\pm(A+2B).
\]
The simple evaluation coordinates \((x,y)\) correspond to Door 14 torus exponents \((x,x+y)\), with determinant 1. The oracle verifies this substitution on all twelve roots and every label of §5.3. It recovers the same polynomial up to the harmless choice of positive roots when squared. This is a consistency check. Neither three-form removes an ambient prime. The operator is intrinsic to the adjoint root lines from the outset. A seven-dimensional representation in place of the adjoint bundle would have \(c_{12}=0\) even on the detecting chain. A seven-dimensional choice for *leg labels* is a different operation and the mixed calculation already allows individual singular labels.

The rational stabilizer computation does not by itself determine a group scheme over \(\mathbb Z[1/2]\) or \(\mathbb Z[1/6]\). Even over an algebraically closed characteristic-zero field, a nontrivial scalar cube root of unity fixes every three-form but has determinant \(\zeta^7=\zeta\ne1\). Any claim about the full \(\mathrm{GL}_7\) stabilizer needs this distinction. No such integral identification is assumed here.

## 9. Reproduction and scope

Run `./verify.sh` in this directory. The [verifier](verify_door17_exceptional_denominators.py) is self-contained. The [wrapper](verify.sh) lints its AST, tests a standard-library import allowlist, rejects assertions, non-integer numeric literals, floating-point constructors and true division, and runs the following commands with GPU visibility disabled.

```bash
python3 -I -B verify_door17_exceptional_denominators.py
python3 -I -O -B verify_door17_exceptional_denominators.py
python3 -I -B -W error verify_door17_exceptional_denominators.py
```

**R4 passed 3/3 on Python 3.14.8.** All three exit statuses were zero. Both bytewise comparisons passed, 19,688 bytes per run. [VERIFICATION.txt](VERIFICATION.txt) records the commands and hashes. [ORACLE.txt](ORACLE.txt) is the unmodified reference stdout. The script uses integer arithmetic and exact fractions. No Lean or GPU computation was used.

| File | SHA-256 |
|---|---|
| Liu full text | `23825328496962aa35da4318274a97732f3a5342993135a5f48988f5d85440a2` |
| Door 12 numbered Liu extract | `9c4b0d907d919af54a998c5eb7dfecfd2e9b21cda7141529e5683243d193a5eb` |
| Door 12 oracle | `5e8eeb597e966f0d3feb4e25b3a19dab836d53b254b05cb0dc08b0720794e193` |
| Door 17 verifier | `428fb154a5ed803376741409e0efa1598fdebe80860ec7640013bf59da309fda` |
| verify.sh | `e98f9655b36994fa7049126e39eba1908244b456e2c19d7a2cef1ec1b1c6027b` |
| ORACLE.txt, each run | `d765c761d30d3d7af7a0956a0493834a0affa7de9992f33f49a22ed0b6c90b39` |
| VERIFICATION.txt | `a8f49cc05683c2ed3ff536f02140aae203f1bef8fbdf220d08d9ae68482e2f16` |

The finite oracle verifies integer identities, the two small-rank full polarizations, the larger-rank divisibility bounds, and all modular witness computations. The geometric reasoning uses the cited results and Liu's input hypotheses. The audit does not certify all of Liu's manuscript, integral Satake, reduction of the ULA argument modulo \(\ell\), or a Langlands correspondence with torsion coefficients. It proves no restriction on residue characteristic arising from the scalar. The optimal mixed **radical** is determined for every type. Exact minimum mixed **exponents** for \(E_6,E_7,E_8\) beyond the displayed bounds remain undetermined. The verdict below counts newly admitted residue characteristics, of which there are zero.

# VERDICT: DOOR17_DENOMINATORS_SHARP_OR_OBSTRUCTED
