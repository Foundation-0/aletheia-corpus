# OPUS V22 — Pure-Mathematics Unification of the Blitz-1 Results

**Scope.** Pure mathematics only: chain complexes over group algebras, finite incidence geometry, association-scheme linear programming, difference families, Ramsey colourings, self-distributive algebra, integer matrix arithmetic, bilinear tensor rank. No machine learning appears anywhere in this report.

**Date.** 27 December 2026. **Inputs.** `PROMPT_OPUS_V22_CLEAN_PURE_MATH.md` (specification), `OPUS55_V22_EXTRACTED_COMPUTATIONS.md` (notes from the earlier 62-turn pass), the five code witnesses in `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/`, and two exact scripts in `opus_v22_checks/`. I re-ran both scripts for this pass. Appendix A reproduces them verbatim, together with their standard output and SHA-256 receipts.

### Status labels used throughout

| Label | Meaning |
|---|---|
| **[T]** | Theorem with a complete proof in this report |
| **[K]** | Known in the literature (cited); restated for unification |
| **[C]** | Computed exactly in this pass; receipt in Appendix A |
| **[R]** | Reported by a Blitz-1 deliverable; **not** re-verified in this pass |
| **[O]** | Open; stated as a conjecture or target |
| **[M]** | Method-relative obstruction: it limits a stated proof technique, not the underlying extremal number |

### Executive summary (five exact findings)

1. **One rate law covers all 126 CSS complexes [T+C].** Every certified template has $N = m_X + m_Z + 2$ column blocks. The group-ring complex therefore has Euler characteristic $\chi = 2$ per group element, and $k = 2p + \delta$, where $\delta$ is a rank defect. The defect is $\delta = 4$ exactly for the all-ones $3\times 8$ weight-8 protograph, because of the trivial character, and $\delta = 0$ for every other template. Hence $kd^2/n = 2d^2/N + \delta d^2/n$.
2. **The weight-8 family has a hard distance wall [T+C].** Over any abelian group, a Cramer (cofactor) syzygy of the $3\times 8$ all-ones protograph has weight at most $(m+1)\,m! = 24$. The exact run confirms that this syzygy is a **nontrivial logical** in both sectors of $[[800,204,20]]$ and $[[952,242,20]]$. So $d \le 24$, and in the rank-generic stratum $kd^2/n \le 144 + 288/p$. Exceeding 125 requires $d \ge 23$ once $p \ge 61$. **No comparable wall exists at 50 for weight 6.** The proved ceiling for the weight-6 template is $28^2/9 \approx 87.1$ for the certified shifts, so "weight 6 cannot pass 50" is a false bedrock.
3. **Lucas return grids are Smith normal forms [T+C].** $g_n(m) = \gcd(U_n, U_{n-1}-1)$ equals the first invariant factor $d_1(A^n - I)$ for $A = \left(\begin{smallmatrix} m & 1\\ 1 & 0\end{smallmatrix}\right)$, and $\operatorname{coker}(A^n - I) \cong \operatorname{Fix}(A^n \curvearrowright \mathbb T^2)$. A complete four-branch closed form holds for **all** $m\in\mathbb Z$ and $n \ge 1$; Section 2.4 proves it. For Fibonacci, $n = 24$ gives Smith form $(144, 720)$.
4. **One lemma drives four record families [T].** Permutation arrays, girth-5 graphs, the Shearer-type difference-triangle-set lifts and the Paley/Peisert colourings all rest on the same fact. In the dilatation group $F_q^2 \rtimes F_q^\*$ of $AG(2,q)$, every nonidentity element fixes at most one point, and every element fixes all $q+1$ directions. The restriction $r \le q/2$ in $M(q^2+r, q^2+r-1) \ge (q-1)(q^2-1)+r$ is **exactly** the number of non-vertical directions divided by two. Insertion works in dimension $e=2$ and fails in every other dimension $e$.
5. **The rigidity/repair boundary is the 2-point vs 4-point boundary [T+C].** All 70 direction colourings of $AG(2,7)$ are $SRG(49,24,11,12)$, so they share a spectrum, and every one has maximum triple codegree 7. Their maximum 4-set codegree nevertheless splits 28 ways at 4 (this class contains Peisert(49)) and 42 ways at 5 (this class contains Paley(49)). Algebraic rigidity controls the invariants that the Bose–Mesner algebra sees. Orbit repair wins on 4-point invariants, which that algebra does not see.

---

## Part 1 — Domain-stripped structural cartography

### 1.1 The nine operators

Once domain names are removed, the 11 result families reduce to nine operators. Each is defined below as an explicit mathematical object.

**O1. Group-ring chain complex [T].** Let $G$ be a finite group and $R = \mathbb F_2[G]$ with involution $g \mapsto g^{-1}$, written $^\*$. A CSS code over $G$ is a pair $B_X \in R^{m_X\times N}$, $B_Z \in R^{m_Z \times N}$ with $B_X B_Z^\* = 0$. It defines the complex

$$
R^{m_Z} \xrightarrow{\;B_Z^{\*T}\;} R^{N} \xrightarrow{\;B_X\;} R^{m_X},\qquad k = \dim_{\mathbb F_2} H_1 = N|G| - \operatorname{rk} H_X - \operatorname{rk} H_Z .
$$

*Euler bound.* $k \ge \chi\,|G|$ with $\chi := N - m_X - m_Z$.
*Character decomposition* (valid for $G = \mathbb Z_p$ with $p$ odd, where Maschke applies in characteristic 2). Here $\mathbb F_2[\mathbb Z_p] \cong \bigoplus_{f \mid t^p-1} \mathbb F_2[t]/(f)$, and therefore

$$
k = \sum_{f} \deg f\cdot\bigl(N - \operatorname{rk}_f B_X - \operatorname{rk}_f B_Z\bigr).
$$

For all templates the numbers are [C]:

| Weight | $N$ | $m_X=m_Z$ | $\chi$ | $k - 2p$ observed | Instances |
|---|---|---|---|---|---|
| 8 | 8 | 3 | 2 | 4 | 800, 952, 608, 616, 456 |
| 7 | 10 | 4 | 2 | 0 | 640, 810 |
| 6 | 18 | 8 | 2 | 0 | 792, 612, 432 |
| 5 | 24 | 11 | 2 | 0 | 720, 768 |

*Why $\delta = 4$ at weight 8 [T].* The protograph is the all-ones $3\times 8$ pattern of monomials. Under the augmentation $\varepsilon : R \to \mathbb F_2$ (the trivial character, $t \mapsto 1$) it becomes the all-ones matrix $J_{3\times 8}$, of rank 1, where the generic rank is 3. Hence each side loses 2 in rank: summing all copies of one row gives the all-ones vector. The trivial factor contributes $8 - 1 - 1 = 6$ to $k$, where generic factors contribute 2, and the surplus is $+4$. For $p = 100$, where $t^{100} - 1 = (t^{25}-1)^4$ is not semisimple, the same two row relations per side still give $\operatorname{rk} \le 3p - 2$. The exact ranks 298 ($p=100$) and 355 ($p=119$) show equality.

**O2. Cramer / Buchsbaum–Rim syzygies [T].** Let $R$ be any commutative ring of characteristic 2 and $B \in R^{m\times N}$. For each $(m+1)$-subset $J \subseteq [N]$ set $(u_J)_j = \det B_{[m],\,J\setminus\{j\}}$ for $j\in J$ and $(u_J)_j = 0$ otherwise. Then $B u_J = 0$. *Proof.* Row $i$ of $Bu_J$ is the Laplace expansion along a repeated row of the $(m+1)\times(m+1)$ matrix obtained by stacking row $i$ of $B_J$ on top of $B_J$. $\square$
If the entries are monomials, each determinant has at most $\operatorname{perm}(|B|_{J\setminus j})$ terms. So

$$
\operatorname{wt}(u_J) \;\le\; \sum_{j\in J}\operatorname{perm}\bigl(|B|_{[m],J\setminus\{j\}}\bigr),
$$

and for the all-ones $m\times N$ support this is $(m+1)\,m!$. Over $\mathbb F_2[\mathbb Z_p]$ these are the first syzygies of the Buchsbaum–Rim complex attached to $B$. **Commutativity is essential**: without it, $\det$ is undefined (see H1).

**O3. Dilatation (Frobenius) group of the affine plane [T/K].** Let $\mathcal F_q = \{x \mapsto ax + b : a\in \mathbb F_q^\*,\ b \in \mathbb F_q^2\}$ act on $AG(2,q)$. It is a Frobenius group with kernel $\mathbb F_q^2$ and complement $\mathbb F_q^\*$.
*Lemma P.* Two distinct elements of $\mathcal F_q$ agree on at most one point. If $a\neq a'$, then $(a-a')x = b'-b$ has a unique solution. If $a = a'$ and $b\ne b'$, they agree nowhere. Every element maps each line to a parallel line, so it fixes all $q+1$ directions. $\square$
The same lemma, in the one-dimensional form "$(t-u)(a_j - a_i) = 0 \Rightarrow t = u$ in a field", is the injectivity step in three further places: the biaffine incidence graph ($y = ax+b$, fibre matchings $b\mapsto b+ax$), the Shearer-type lift of difference triangle sets (marks $b_j + v((c a_j^2 + t a_j) \bmod p)$), and the direction colourings of $AG(2,q)$.

**O4. Pair-counting inequality [K].** Let $\mathcal B$ be a family of $k$-subsets of an $N$-set in which every pair lies in at most $\lambda$ members (packing). Then $|\mathcal B|\binom k2 \le \lambda\binom N2$. The covering version reverses the inequality and iterates it, which gives the Schönheim bound. This one inequality specialises to:
* $M(n,n-1) \le n(n-1)$ (rows restricted to two fixed columns give distinct ordered pairs);
* the Reiman bound for $C_4$-free graphs, and the Moore bound $n \ge k^2+1$ for girth 5;
* the counting floor for difference triangle sets, scope $\ge n\binom{k+1}{2}$ (for DTS(8,8) the floor is 288 [C], against the historical lower bound 327 and the new upper bound 392 [R]);
* the Schönheim bounds $L(20,8,6) = 1385$, $L(21,8,6) = 2237$, $L(44,5,3) = 1329$, $L(45,5,3) = 1485$ [C], which match the deliverable's table [R].

**O5. Delsarte linear programming on association schemes [K].** The covering-code lower bounds (Hamming scheme $H(n,q)$), the unrestricted and constant-weight upper bounds (Johnson scheme $J(n,w)$; the "Spectral" theorems of local18 [R]) and the spherical-code bounds (Gegenbauer polynomials on $S^{d-1}$) are all optima of one LP over the inner distribution, with positivity given by the dual eigenvalues of a Q-polynomial scheme. Exact rational dual vectors are the kernel-checkable certificates.

**O6. Cyclotomic and direction colourings [T/K].** Assign each of the $q+1$ parallel classes of $AG(2,q)$ one of two colours, $m$ classes to red. Red is then a Latin-square-type strongly regular graph $L_m(q)$ with parameters $(q^2,\, m(q-1),\, q-2+(m-1)(m-2),\, m(m-1))$. Take $q = 7$, $m = 4$. Because $\mathbb F_7^\* = \langle \omega^8\rangle \le \mathbb F_{49}^\*$, the Paley set (even powers of $\omega$, directions $\{0,2,4,6\}$ mod 8) and the Peisert set ($\omega^j$ with $j \equiv 0,1 \pmod 4$, directions $\{0,1,4,5\}$) are both unions of directions. So Paley(49), Peisert(49) and the other 68 choices are all $SRG(49,24,11,12)$ and all cospectral [C].

**O7. Smith normal form of $A^n - I$ (return grids) [T].** $g_n(m) = d_1(A^n - I)$ and $\operatorname{coker}(A^n - I) \cong \operatorname{Fix}(A^n \curvearrowright \mathbb R^2/\mathbb Z^2)$ (Section 2.4).

**O8. Projective tower of left-distributive systems [K+C].** Laver tables $A_n$ on $\{1,\dots,2^n\}$ are defined by $a\star 1 = a+1 \bmod 2^n$ and $a\star(b\star c) = (a\star b)\star(a\star c)$. Reduction modulo $2^{n-1}$ is a homomorphism $A_n \to A_{n-1}$ (verified for $n \le 10$ [C]). The period of row 1 for $n = 0,\dots,10$ is $1,1,2,4,4,8,8,8,8,16,16$ [C].

**O9. Symmetric bilinear tensor [R+C].** $T_{\mathrm{sym}} : S^2(F^3)\times S^2(F^3) \to M_3(F)$, $(A,B) \mapsto AB$. The products of pairs of symmetric matrices span all of $M_3(F)$, so the output flattening has rank 9 and $R_F(T_{\mathrm{sym}}) \ge 9$ [C]. The reported circuits [R] give $R_{\mathbb F_3} \le 14$, $R_{\mathbb Z}\le 15$ and $R_{\mathbb F_2}\le 15$. Reducing a $\mathbb Z$-decomposition mod $p$ gives $R_{\mathbb F_p} \le R_{\mathbb Z}$ (field monotonicity). The symmetry group contains $GL_3(F)$, acting by $(A,B,C)\mapsto (PAP^T, P^{-T}BP^{-1}, PCP^{-1})$, together with the transpose swap $(A,B,C)\mapsto(B,A,C^T)$.

### 1.2 Genuine transfers (each a stated map with what it preserves)

| # | Source → target | Explicit map | What is preserved | Status |
|---|---|---|---|---|
| T1 | $\mathcal F_q$ (O3) → permutation arrays | element $\mapsto$ its permutation of the $q^2$ points | at most 1 agreement, i.e. distance $\ge q^2 - 1$ | [T] |
| T2 | $\mathcal F_q$ point–line incidence → girth-5 graphs | Levi graph of the biaffine plane plus Cayley graphs on fibres with **complementary** distance sets $\{1,3\}\sqcup\{2,4,5\}$ of $\mathbb Z_{11}$ | no $C_3$ or $C_4$; the fibre matchings preserve differences | [T]; counts [R]/[C] |
| T3 | $AGL(1,p)$ evaluation → modular DTS lift | row $t \mapsto \{b_j + v((ca_j^2 + ta_j)\bmod p)\}$ | distinct directed differences mod $pv$ (Lemma P in dimension 1) | [T] |
| T4 | Even-multiplicity difference multisets → CSS orthogonality | supports $S_X, S_Z \subset [N]\times\mathbb Z_p$; $B_XB_Z^\* = 0 \iff$ every difference $s_{Xj} - s_{Zj}$ occurs an even number of times | commutation of all translates | [T] |
| T5 | Distinct-difference (Sidon) condition → Tanner girth $\ge 6$ | $s_{rj} - s_{rj'} + s_{r'j'} - s_{r'j} \not\equiv 0 \pmod p$ (Fossorier 2004) | absence of 4-cycles; the weight-8 search cost $\lfloor\sum h(h-1)/4\rfloor$ is a DTS collision count | [K] |
| T6 | Pair counting (O4) → PA, $C_4$-free, DTS, covering | one double-counting inequality | upper/lower bounds in four domains | [K] |
| T7 | Bose–Mesner LP (O5) → covering codes, $A(n,d,w)$, spherical codes | Delsarte dual certificate | rational optimality certificates | [K] |
| T8 | Singer cyclic planes → Golomb/Sidon | $PG(2,q)$ with a Singer cycle gives a $(q^2+q+1, q+1, 1)$ difference set | the same incidence object as T1/T2, viewed cyclically | [K] |
| T9 | 4-GDD of type $2^{19}$ → covering design $C(44,5,3)$ and its neighbours | each special point's 114 blocks form $K_{38}$ minus a perfect matching, decomposed into $K_4$'s | $114\cdot 6 = 684 = \binom{38}{2} - 19$; together with 570 interior 5-sets, $570\cdot 10 + 684\cdot 4 = 8436 = \binom{38}{3}$, so every triple is covered **exactly once** (a 3-wise balanced design with block sizes $\{4,5\}$) | [T] arithmetic; files [R] |

T9 explains the shared structure of the five designs on 43 to 47 points. A 4-GDD of type $2^u$ exists if and only if $u\equiv 1 \pmod 3$, $u\ge 4$ (Brouwer–Schrijver–Hanani), and $19 \equiv 1$.

### 1.3 Where apparent analogies fail (explicit counterexamples)

* **X1. A shared spectrum does not give the same Ramsey behaviour [C].** Paley(49) and Peisert(49) are both $SRG(49,24,11,12)$ and both have maximum triple codegree 7. Their maximum 4-set codegrees are **5 and 4** respectively. Of the 70 ordered direction choices, 42 give 5 and 28 give 4.
* **X2. Prime-power constructions do not extend through nearfields or MOLS [K].** Finite sharply 2-transitive *groups* exist only in prime-power degree (Zassenhaus). Sharply 2-transitive *sets* on $n$ letters are equivalent to projective planes of order $n$. There is none of order 6 (Tarry) or 10 (Lam–Thiel–Swiercz), so $M(6,5) < 30$ (the known value is 18) and $M(10,9) < 90$.
* **X3. The cofactor ceiling is not a qLDPC law [K].** It needs a commutative coefficient ring. Constant-weight families with linear distance exist (Panteleev–Kalachev 2022, using non-abelian lifts), and for them $kd^2/n = \Theta(n)$. "$kd^2/n$ bounded" is the Bravyi–Poulin–Terhal theorem for **2D-local** codes and does not apply here.
* **X4. Laver period growth is not analogous to Pisano growth [K].** That the row-1 period in $A_n$ tends to infinity is known only under the rank-into-rank axiom I3 (Laver 1995). Its ZFC status is open (Dougherty). Lucas periods are provably unbounded.
* **X5. No Lucas–Laver transfer exists [T/K].** The Lucas tower lives in $GL_2(\mathbb Z/M)$ over all $M$, and its periods satisfy $\pi(\operatorname{lcm}(a,b)) = \operatorname{lcm}(\pi(a),\pi(b))$. The Laver tower exists only at moduli $2^n$, is non-associative, and has no lcm-multiplicativity. Both are period functions on a projective tower of finite quotients, and that is all they share.
* **X6. Delsarte LP is not tight in general [K].** For kissing numbers the LP gives about 13.16 in $d=3$ and about 25.56 in $d=4$, against the true values 12 and 24. Musin's modification and the Bachoc–Vallentin SDP are needed.
* **X7. Odd $n$ return grids behave differently from even $n$ [T].** $\det A^n = (-1)^n$, so $A^n\equiv I \pmod g$ forces $g \mid 2$ for odd $n$. The even-$n$ growth formulas do not apply to odd $n$.

---

## Part 2 — SOP-27 recursive "Why?" peel to certified bedrock

Format: **W0** observation → **W1** algebraic mechanism → **W2** deeper invariant → **W3** bedrock (a theorem, a proven obstruction or an exact computation). Each peel ends with the false-bedrock traps it rejects.

### 2.1 Peel 1 — CSS chain complexes

**W0.** Weight-8 complexes reach $kd^2/n = 102.00$ ($[[800,204,20]]$) and $101.68$ ($[[952,242,20]]$). Weight 6 reaches $40.11$ ($[[792,88,19]]$, which is $3.343\times$ the $[[144,12,12]]$ benchmark at 12) [C arithmetic].

**W1. The rate law is the Euler characteristic [T].** By O1, $k = \chi p + \delta = 2p + \delta$ with $N = 2m+2$. So

$$
\frac{kd^2}{n} = \frac{2d^2}{N} + \frac{\delta d^2}{Np}.
$$

The figure of merit is governed by $d^2/N$. Weight 8 uses the shortest possible template ($N = 8$, $m = 3$), which gives the coefficient $d^2/4$. Weight 6 needs $N = 18$, coefficient $d^2/9$. So the jump to about 100 at weight 8 is "$d = 20$ at $N = 8$": $400/4\cdot(1 + 2/100) = 102$.

**W2. Distance is capped by Cramer syzygies [T+C].** By O2, every $(m+1)$-subset $J$ gives $u_J \in \ker H$. If $u_J$ lies outside the row space of the other check matrix, then $d \le \operatorname{wt}(u_J)$. The exact scan (Appendix A, [C]):

| Code | Template | Max SV permanent bound (shift-free) | Min **nontrivial** cofactor weight, X / Z | Certified $d$ |
|---|---|---|---|---|
| $[[800,204,20]]$ | $3\times 8$ all-ones | 24 | 24 / 24 | 20 |
| $[[952,242,20]]$ | $3\times 8$ all-ones | 24 | 24 / 24 | 20 |
| $[[810,162,17]]$ | $4\times 10$, row weight 7 | 22 | 19 / 19 | 17 |
| $[[792,88,19]]$ | $8\times 18$, row weight 6 | 30 | 28 / 28 | 19 |

Each cofactor vector was checked to have zero syndrome against **every** row of the same-type check matrix. The script aborts with "convention bug" otherwise. The earlier sign error, recorded in the extracted notes as weights 20 and 12, is fixed.

**W3. Bedrock.**

*Theorem 1 (weight-8 wall) [T + C].* Let $G$ be abelian and let $B_X$, $B_Z$ be $3\times 8$ matrices of monomials in $\mathbb F_2[G]$ with $B_XB_Z^\*=0$. Suppose some cofactor $u_J$ is a nontrivial logical in each sector (true for $p = 100, 119$ [C]). Then $d \le 4\cdot 3! = 24$. In the rank-generic stratum $k = 2p+4$,

$$
\frac{kd^2}{n} \le \frac{(2p+4)\cdot 576}{8p} = 144 + \frac{288}{p}\qquad(146.88 \text{ at } p=100,\ 146.42 \text{ at } p = 119).
$$

*Exact threshold table for passing 125 [T].* $kd^2/n > 125 \iff d^2 > 500p/(p+2)$, which gives:

| $d$ | passes 125 for |
|---|---|
| 24, 23 | every $p$ |
| 22 | $p \le 60$ |
| 21 | $p \le 14$ |
| 20 | $p \le 7$ |

So for $p \ge 61$ (all $n \ge 488$) passing 125 at weight 8 requires $d \in \{23, 24\}$, within one of the wall. At $p = 100$ the least sufficient $d$ is 23 [C].

*Proposition 2 (weight-6, -7 and -5 templates) [T+C].* For the $8\times 18$ weight-6 template with the certified shifts, $d \le 28$, and $kd^2/n \le 784/9 \approx 87.11$ while $k = 2p$. The shift-independent support bound is 30, giving $\le 100$. Passing 50 requires $d\ge 22$. For the $4\times 10$ weight-7 template, $d\le 19$ gives $kd^2/n \le 72.2$. The $11\times 24$ weight-5 template ($\binom{24}{12} \approx 2.7\times 10^6$ subsets) was **not** scanned in this pass.

**False-bedrock traps rejected.**
1. *"Weight 6 cannot exceed 50."* **Rejected.** No theorem says so. The provable template ceiling is about 87.1, and $d = 22$ at $N = 18$ would give $53.8$. The gap from 19 to 22 is a finite-$p$ phenomenon. Distance in a fixed template grows with $p$ until it saturates the syzygy ceiling, and nothing proved here locates the saturation point.
2. *"$kd^2/n$ is bounded for qLDPC."* **Rejected** (X3). BPT is a theorem about 2D locality.
3. *"The cofactor bound gives a quantum distance bound automatically."* **Rejected.** A cofactor might lie in the stabilizer row space. Nontriviality must be checked; it was checked here (Theorem 1 hypothesis).
4. *"The $+4$ is an accident of $p$."* **Rejected.** It is forced by the trivial character (O1), for every $p$.

*Prior art.* For classical quasi-cyclic LDPC codes built from circulant permutation matrices, MacKay–Davey (2004) proved $d \le (m+1)!$, which is 24 at column weight 3, and Smarandache–Vontobel (2012) gave the permanent refinement. **What is new here** is the quantum nontriviality check on the certified codes and the exact $kd^2/n$ wall table.

### 2.2 Peel 2 — Permutation arrays

**W0.** $M(534,533) \ge 11621$ (gain $+5111$ over 6510), $M(363,362)\ge 6482$ and $M(85,84) \ge 644$ all match $(q-1)(q^2-1) + r$ with $(q,r) = (23,5), (19,2), (9,4)$ [C].
*Discrepancy flag [C].* For $n = 291,\dots,297$ ($q = 17$, $r = 2..8$) the formula gives $4608 + r$, that is $4610,\dots,4616$. The headline "$\ge 4608$" is therefore weaker than the construction supports. Either the headline understates the result or those cells use a different variant. The deliverable should be checked.

**W1. Mechanism [T].** Start from $\mathcal F_q$ (O3): $q^2(q-1)$ permutations of $q^2$ letters, pairwise agreeing at most once (Lemma P). For each block $a \in \mathbb F_q^\*$ and offset $b\neq 0$, move $r$ chosen points $P_j$ into extra columns, with $P_j$ on the line of slope $s_j$ through the centre $(0,a)$ and $f(P_j)$ on the line of slope $t_j$. The offset-zero rows are lost ($q-1$ of them), because all their chosen points coincide at the centre. Then $r$ of them are restored, using a cyclic Latin square on the extra letters. Net count: $q^2(q-1) - (q-1) + r$.

**W2. Invariant: the direction spread [T].** For two rows with the same scalar and offset difference $(U,V)\neq 0$, an extra agreement at letter $j$ forces $V = t_jU$ (same inserted column) or $V = s_jU$ (same extra column). The $q+1$ lines through the origin **partition** $\mathbb F_q^2\setminus\{0\}$, so a nonzero difference satisfies at most one of the $2r$ equations when the $2r$ slopes are distinct. That gives at most one agreement. For different scalars, the input lines for a fixed $j$ are parallel lines with distinct intercepts. This is where the centres $(0,a)$ lying on a common vertical line matter.

**W3. Bedrock.**

*Proposition 3 (exact origin and sharpness of $r \le q/2$) [T, M].* Under the design rule (different blocks never put letter $j$ in a common old column), the input lines for letter $j$ across blocks must be pairwise disjoint, hence parallel with one global slope $s_j$, and no such line may contain two centres; likewise the output lines with slope $t_j$. So all $2r$ slopes are distinct and avoid the set $D(C)$ of directions determined by the centre set $C$. With at least two blocks, $|D(C)|\ge 1$, so $2r \le q+1-|D(C)| \le q$. Collinear centres, the vertical line $x=0$ with $D(C)$ = {vertical}, attain this. **So $r\le\lfloor q/2\rfloor$ is exactly sharp for the method**, and moving the centres to any non-collinear set only enlarges $D(C)$. A set of $q$ affine points that is not a line determines at least $(q+3)/2$ directions (Rédei; Blokhuis–Ball–Brouwer–Storme–Szőnyi).

*Proposition 4 (dimension rigidity of insertion) [T, M].* Run the scheme in $AG(e,q)$ with homothety blocks. Inserting along a line pair needs $a\lambda d_s - \mu d_t = c - f(c)$ to be solvable. That is $e$ equations in 2 unknowns, solvable for every offset if and only if $e \le 2$. For $e = 1$ there is a single direction, so $2r \le 1$ forces $r = 0$. **So $e = 2$ is the unique dimension where the method yields $r \ge 1$**, and its size exponent is $1 + 1/2 = 3/2$.

*Proposition 5 (block cap) [M].* Every row must contain every extra letter $j$. If no two blocks may place letter $j$ in a common old column, the input lines $\{\ell_B(j)\}_B$ must be pairwise disjoint, hence lie in one parallel class, hence number at most $q$. The dilatations that fix every direction are exactly $\mathcal F_q$, which has $q-1$ scalar blocks. So the method cannot use $AGL(1,q^2)$ (which has $q^2-1$ scalars, acting on the $q+1$ directions through its Singer quotient) to reach the $n^2$ regime.

*Obstruction for non-prime-power $q$ [K].* The data the method needs is an abelian regular kernel of order $q^2$, a fixed-point-free complement, and a partition into $q+1$ complement-invariant subgroups of order $q$. That is a translation plane of order $q$. Its kernel is a division ring and the plane is a vector space over it, so $q$ is a prime power. For $q = 6$ no affine plane exists at all (X2).

*Obstruction for $d = n-2$ [M].* The natural base would be a sharply 3-transitive family, $PGL(2,q)$ on $q+1$ letters. For $q \ge 4$ it has no regular normal subgroup, since its socle $PSL(2,q)$ is simple and not regular. So there is no offset group in which agreement conditions become linear equations "difference $\in$ direction", and the W2 spread argument has nothing to act on. Generalising to $d = n-2$ therefore needs a different linearisation. One candidate is the 2-point stabiliser $\mathbb F_q^\*$ acting on the cosets of a Singer subgroup. This remains open [O].

**False-bedrock traps rejected.** *"Monotonicity $M(n+1,n)\ge M(n,n-1)$ makes insertion trivial."* **Rejected.** Appending a common fixed letter keeps the distance at $n-1 < n$. If this were trivial, the prior table at 534 would read $q^2(q^2-1) = 279312$, not 6510. The restoration step does real work.

### 2.3 Peel 3 — Algebraic rigidity vs orbit repair

**W0.** In girth-5 Turán, covering designs, multicolour Ramsey and mixed van der Waerden numbers, the records share one recipe: a finite-field seed (affine plane, Paley/Peisert colouring, cyclotomic residues) followed by local search over orbits.

**W1. Mechanism [T].** The seed fixes the leading-order term. Repair moves only lower-order terms.
* *Girth 5.* Take $q = 11$. The biaffine Levi graph has $2q^2 = 242$ vertices and $q^3 = 1331$ edges. The internal Cayley graphs add $11(15+16) = 341$ edges, for 1672 in total [C arithmetic]. Deleting a set $D$ leaves $1331 - 11|D| + I(D)$ incidences [T]. At $n = 200$ ($|D|=42$, $I(D) = 90$) that is 959, and the internal edges bring it to 1226 [C arithmetic].
* *Covering designs.* An exact 3-wise balanced core (T9) on 38 points, with $\mathbb Z_{19}$-orbit families added on top.
* *Ramsey.* Search moves are simultaneous shifts inside equal blocks, that is orbits of a subgroup of the seed's automorphism group.

**W2. The exact repair budget is spectral [T].** The biaffine incidence matrix $A$ ($q^2$ points by $q^2$ lines) satisfies $AA^T = qI + J - I_q\otimes J_q$, with singular values $q$, $\sqrt q$ and $0$. The expander mixing lemma then gives, for $P$ removed points and $L$ removed lines,

$$
I(D) \le \frac{|P||L|}{q} + \sqrt q\sqrt{|P||L|}.
$$

The 200-vertex instance has $|L| = 121 - 98 = 23$ and $|P| = 121-102 = 19$, so the bound is $437/11 + \sqrt{11\cdot 437} \approx 39.7 + 69.3 = 109.1$. The search achieved 90, which is 82% of the spectral ceiling. **The orbit repair is optimising inside a window fixed by the seed's second eigenvalue.**

**W3. Bedrock: the boundary theorem.**

*Principle 6 (2-point vs 4-point) [T for the examples, O as a general law].* Call an invariant **rigid** if it is a function of the Bose–Mesner algebra of the seed: degrees, pair codegrees, the spectrum, and for strongly regular graphs the triangle counts. Pure finite-field seeds are near-extremal on rigid invariants. Call an invariant **flexible** if it depends on configurations of four or more points that the 2-point algebra does not determine: 4-set codegrees ($K_4$, $J_m$ and multi-$C_4$ Ramsey targets), $t \ge 3$ coverings, and 4- and 5-term progressions (van der Waerden). On flexible invariants, symmetry breaking dominates.
*Certified instance [C].* All 70 colourings in O6 share every rigid invariant (they are $SRG(49,24,11,12)$, triple codegree 7), yet the flexible 4-set codegree takes two values, 4 and 5.
*Fourier form [K].* Paley colourings are the quadratic character $\eta(x-y)$, which is Gowers-$U^2$ uniform but carries quadratic structure. 3-point counts are controlled by $U^2$ and 4-point counts need $U^3$; the quadratic-phase example $e(x^2/N)$ is the classical $U^2$-uniform, $U^3$-biased witness. A quadratic-character seed is therefore near-optimal for 3-term and 2-point quantities and **predictably suboptimal** for 4-term quantities. This is exactly where the Peisert direction change and the vdW orbit repairs gain.

*Leading-order wall (girth 5) [K/O].* The seed attains $(1/(2\sqrt2))\,n^{3/2}$. Erdős conjectured $\mathrm{ex}(n;\{C_3,C_4\}) = (1+o(1))\, n^{3/2}/(2\sqrt2)$, which is open. The Moore bound gives only $\tfrac12 n^{3/2}$. Repair gains are $\Theta(n)$ (T2 internal edges) plus the spectral window, so they can never change the leading constant.

**False-bedrock traps rejected.** *"Equal SRG parameters imply equal Ramsey performance"* (rejected by X1). *"Annealing found the optimum deletion set"* (rejected: the deliverable itself states there is no optimality proof; only the spectral ceiling 109.1 is proved here).

### 2.4 Bedrock theorem for Lucas return grids (complete proof) [T + C]

Let $m\in\mathbb Z$, $A = \left(\begin{smallmatrix} m&1\\1&0\end{smallmatrix}\right)$, $U_0 = 0$, $U_1 = 1$, $V_0 = 2$, $V_1 = m$, and $X_{n+1} = mX_n + X_{n-1}$. Then $A^n = \left(\begin{smallmatrix} U_{n+1}&U_n\\U_n&U_{n-1}\end{smallmatrix}\right)$, $\operatorname{tr} A^n = V_n$ and $D := m^2+4$. Set $g_n(m) = \gcd(U_n, U_{n-1}-1)$, with $\gcd(0,0)=0$.

**Theorem 7.** For all $m\in\mathbb Z$ and $n\ge 1$:
1. $g_n = d_1(A^n - I)$, the gcd of the entries. Whenever $\det(A^n - I) = 1 - V_n + (-1)^n \neq 0$, which fails only for $m = 0$ with $n$ even,
$$\operatorname{coker}(A^n - I) \cong \mathbb Z/g_n \oplus \mathbb Z/\tfrac{|\det|}{g_n} \cong \operatorname{Fix}(A^n\curvearrowright \mathbb T^2).$$
2. $n \equiv 0 \pmod 4$: $g_n = \gcd(2,m)\,|U_{n/2}|$, $|\det| = D\,U_{n/2}^2$.
3. $n \equiv 2 \pmod 4$: $g_n = |V_{n/2}|$, $|\det| = V_{n/2}^2$, and $\operatorname{coker} \cong (\mathbb Z/V_{n/2})^2$.
4. $n$ odd: $g_n = 2$ if $m$ is odd and $3 \mid n$, and $g_n = 1$ otherwise; $|\det| = |V_n|$.

*Proof.*
(1) The entries of $A^n - I$ are $U_{n+1}-1 = mU_n + (U_{n-1}-1)$, $U_n$, $U_n$ and $U_{n-1}-1$, so their gcd is $g_n$. Over a PID the first invariant factor is the gcd of the entries, and $d_1 d_2 = |\det|$. The fixed points of $A^n$ on $\mathbb R^2/\mathbb Z^2$ are $(A^n-I)^{-1}\mathbb Z^2/\mathbb Z^2 \cong \operatorname{coker}(A^n-I)$.
Binet's formulas with $\alpha\beta = -1$ give, for $s > r$, $U_sV_r = U_{r+s} + (-1)^rU_{s-r}$, and for $r > s$, $U_sV_r = U_{r+s} - (-1)^sU_{r-s}$. Hence:
* (I1) $U_{4k-1} - 1 = U_{2k}V_{2k-1}$, taking $s = 2k$, $r = 2k-1$;
* (I2) $U_{4k} = U_{2k}V_{2k}$;
* (I3) $U_{4k+1} - 1 = U_{2k}V_{2k+1}$, taking $r = 2k+1$, $s = 2k$;
* (I4) $U_{4k+2} = U_{2k+1}V_{2k+1}$.

(2) $g = |U_{2k}|\gcd(V_{2k}, V_{2k-1})$. Euclid on $V_{j+1} = mV_j + V_{j-1}$ gives $\gcd(V_{j+1},V_j) = \gcd(V_1,V_0) = \gcd(m,2)$. Further, $V_j^2 - DU_j^2 = 4(-1)^j$ and $V_{2j} = V_j^2 - 2(-1)^j$ give $V_{4k} - 2 = DU_{2k}^2$.
(3) $g = |V_{2k+1}|\gcd(U_{2k+1},U_{2k}) = |V_{2k+1}|$, because consecutive terms of $U$ are coprime. Also $V_{4k+2} - 2 = V_{2k+1}^2$.
(4) $\det A^n = -1$, so $A^n \equiv I \pmod g$ forces $g \mid 2$. Modulo 2, if $m$ is even then $U_n \equiv n$, so $U_n$ is odd and $g = 1$. If $m$ is odd, $U$ is the Fibonacci sequence mod 2 (period 3), so $U_n$ is even iff $3 \mid n$, and then $U_{n-1}$ is odd and $g = 2$. $\square$

*Checks [C].* All four branches and $d_1(A^n-I) = g_n$ agree on 24,300 pairs ($|m|\le 40$, $1\le n\le 300$) with zero mismatches. Fibonacci: $F_{24} = 46368$, $F_{23} = 28657$, $g_{24} = 144 = F_{12}$, $\det = -103680$, Smith form $(144, 720) = (F_{12}, 5F_{12})$, and $L_{24} - 2 - 5F_{12}^2 = 0$. Brute-force fixed-point counts match $|\det|$ in six cases, including $(m,n) = (3,6)$, which gives $1296 = V_3^2 = 36^2$. The return-grid spacing $1/g_n$ is the mesh of the $\mathbb Z/g_n$ factor of the fixed-point group.
*Novelty boundary.* The identities (I1)–(I4) are classical (Lucas, 1878). The packaging is a standard exercise, but I found no source that states it this way: the return grid as the Smith form of $A^n - I$ and the fixed-point group of a toral automorphism, for all integers $m$, including the $\gcd(2,m)$ factor and the $m=0$ degeneracy.
*Not addressed here.* The threshold constant $\gamma_3 < 26/27$ from the earlier brief; its defining data were not among this pass's inputs.

---

## Part 3 — Hidden-assumption audit

**H1. The coefficient group algebra is commutative.**
*Formal.* $G$ is abelian, so $\mathbb F_2[G]$ is commutative and the cofactors $u_J$ of O2 exist.
*Replacement.* Non-abelian $G$ with two-sided actions: $H_X = [\,L_a \mid R_b\,]$ and $H_Z = [\,R_b^\* \mid L_a^\*\,]$ commute because left and right multiplications commute, as in two-block group-algebra codes and lifted products. No determinant exists, so the abelian ceiling of Theorem 1 does not apply.
*Smallest test.* Lift the $3\times 8$ all-ones weight-8 protograph over a non-abelian group of order 100 (for example $\mathbb Z_{25}\rtimes\mathbb Z_4$, giving $n = 800$, the same length as the record). Question: does any such lift have $d\ge 25$? A yes would be a theorem-level separation between abelian and non-abelian lifts at fixed protograph and length. The exact check is a branch-and-bound minimum-distance computation, the same verifier as local36.

**H2. The weight-8 protograph is complete (all ones).**
*Formal.* At $w=8$ the support is $J_{3\times 8}$, which forces the permanent ceiling $(m+1)m! = 24$.
*Replacement.* Sparse supports with the same $\chi = 2$, for instance a $4\times 10$ support with row weight 8 (two zeros per row). Theorem 1 then no longer applies, and the ceiling is $\min_J \sum_j\operatorname{perm}$, which depends only on the support.
*Smallest test.* Enumerate the $4\times 10$ supports with row weight 8, up to row and column permutation, and compute the support ceiling with `cofactor.py`'s `perm01`. With $N = 10$, beating the weight-8 wall of 144 needs $d^2/5 > 144$, so $d \ge 27$. **Falsifier:** every such support has ceiling $\le 26$.

**H3. Coordinates come from fields (Desarguesian planes).**
*Formal.* Every incidence seed is $AG(2,\mathbb F_q)$ or $PG(2,\mathbb F_q)$, or a cyclotomic class in $\mathbb F_q$.
*Replacement.* Translation planes over quasifields and nearfields, the smallest being the four planes of order 9 (Desarguesian, Hall, nearfield, Hughes). Their biaffine incidence graphs are $C_4$-free with the same counts but different deletion landscapes $I(D)$ and different 4-point structure.
*Predicted split.* For permutation arrays the replacement should be **worse**: the homothety group shrinks to the kernel's multiplicative group (2 elements for the Hall plane), so Proposition 5 gives fewer blocks. For girth 5 and Ramsey it is **open** whether it helps.
*Smallest test.* Compare the best deletion counts for $n \in [137,162]$ starting from the Hall plane of order 9 ($2\cdot 81 = 162$ vertices) with those from $AG(2,9)$ under the identical search, checked exactly for girth.

**H4. Coverings are repaired inside one fixed small symmetry group.**
*Formal.* Coverings are searched as unions of orbits under one cyclic or semiregular group (for example $\mathbb Z_{19}$ with two orbits on 38 points), then repaired one block at a time.
*Replacement.* Kramer–Mesner orbit matrices for larger, highly homogeneous groups, mixed with a residual repair. $PSL(2,19)$ acts 3-homogeneously on the 20 points of $PG(1,19)$, since $19 \equiv 3 \pmod 4$.
*Smallest test.* Is there a $PSL(2,19)$-invariant (or $PGL(2,19)$-invariant) union of 8-set orbits that covers all $\binom{20}{6}$ 6-sets with fewer than 1644 blocks? Orbit sizes divide $|PSL(2,19)| = 3420$. Any full-size orbit has 3420 blocks and is already too large, so only orbits with nontrivial stabilisers can occur, and the ILP is tiny and exactly solvable. Either answer is a clean statement about $C(20,8,6)$.

**H5. Tensor decompositions are searched in fixed coordinates, and rank is treated as field-free.**
*Formal.* Bilinear decompositions of $T_{\mathrm{sym}}$ are sought as monomial-basis coefficient vectors without quotienting by $GL_3(F)\times\mathbb Z_2$. The results over $\mathbb F_3$ (14), $\mathbb Z$ (15) and $\mathbb F_2$ (15) are compared as if rank did not depend on the field.
*Replacement.* Search on $GL_3(F)$-orbit representatives, and lift between characteristics.
*Smallest test.* Compute the Jacobian of the 14-term parametrisation at the $\mathbb F_3$ solution. If it has full rank modulo 3, Hensel's lemma lifts the solution to $\mathbb Z_3$, so $R_{\mathbb Q_3}(T_{\mathrm{sym}}) \le 14$. That would be a characteristic-0 local improvement, and it leaves open whether $R_{\mathbb Q} = 14$. If the Jacobian is rank-deficient, that is the exact obstruction to lifting.

---

## Part 4 — Five frontier targets

### F1. Smith-form classification of toral return grids for all of $M_2(\mathbb Z)$

*Statement [O, partly T].* Let $A\in M_2(\mathbb Z)$ with $\operatorname{tr} A = P$ and $\det A = Q$, and let $\gamma(A) = \gcd(b, c, a-d)$. Then $A^n = U_nA - QU_{n-1}I$, and

$$
d_1(A^n - I) = \gcd\bigl(\gamma(A)\,U_n,\; aU_n - QU_{n-1} - 1\bigr).
$$

For $Q = \pm 1$ there is an explicit four-branch formula extending Theorem 7, with $\operatorname{coker}(A^n-I)$ described for every $n$. Theorem 7 is the case $A = \left(\begin{smallmatrix} m&1\\1&0\end{smallmatrix}\right)$, where $\gamma = \gcd(1,1,m) = 1$.
*Construction.* Lucas sequences $U_n(P,Q)$ and the identities (I1)–(I4) with $Q^{s}$ factors.
*Falsification.* All $A$ with entries in $[-6,6]$ and all $n\le 60$, in exact integers.
*Lean (Init only).* `Int.gcd`, structural recursion on $n$, and `decide` on finite instances. Use no `decide` over rationals.
*Novelty.* The identities are classical. The uniform Smith-form statement, together with the fixed-point group interpretation over all of $M_2(\mathbb Z)$, is at most a modest N1-level packaging. It is valuable as a formal artefact rather than as research.

### F2. Quantum cofactor-ceiling theorem with a nontriviality criterion

*Statement [O].* For every abelian $G$ and every CSS pair of $3\times 8$ all-ones monomial protographs over $\mathbb F_2[G]$ in the rank-generic stratum, some cofactor $u_J$ is a nontrivial logical. Consequently $d\le 24$ and $kd^2/n < 144 + 288/|G|$. More generally, for $p$ odd, $u_J$ is nontrivial if and only if there is an irreducible $f \mid t^p-1$ such that $u_J \bmod f \notin \operatorname{rowspace}_f(B_X)$.
*Construction.* O1 character decomposition plus O2.
*Falsification.* For all odd $p\le 151$ and $10^3$ random CSS-orthogonal shift sets per $p$, using the exact bitset rank test (`cofactor.py`, $\binom 84 = 70$ subsets). One trivial-for-all-$J$ instance in the generic stratum refutes the statement.
*Novelty.* The classical bound $d \le (m+1)!$ is MacKay–Davey (2004). Quantum versions for quasi-cyclic CSS codes appear in scattered forms. The nontriviality theorem and the resulting exact $kd^2/n$ wall would be new.

### F3. Non-abelian escape at fixed protograph

*Statement [O].* There is a non-abelian group $G$ of order at most 128 and a weight-8 $3\times 8$ two-sided group-algebra CSS code over $G$ with $d \ge 25$. Such a code beats every abelian lift of the same protograph, by Theorem 1, at comparable length.
*Construction.* $H_X = [L_{a_1},\dots \mid R_{b_1},\dots]$-type blocks over $\mathbb Z_{25}\rtimes \mathbb Z_4$, $D_{50}$ or $SL(2,3)\times\mathbb Z_4$.
*Falsification.* An exact minimum-distance certificate (local36 verifier style). A negative result for all groups of order at most 128 would show the abelian wall is robust at this length.
*Novelty.* Asymptotic separation is known (Panteleev–Kalachev). An explicit finite-length separation at the same protograph appears to be new.

### F4. Affine insertion: sharp range and the $r = 1$ question

*Statements.*
1. [T] Propositions 3–5 above: $r\le\lfloor q/2\rfloor$ is sharp, insertion works only in dimension $e=2$, and there are at most $q$ blocks.
2. [O] Replace line insertion by **conic insertion**: choose $P_j$ on a fixed conic through the centre, so that the agreement conditions become quadratic in the offset difference $(U,V)$ instead of linear. Can $r$ then exceed $q/2$, up to $q-1$, while keeping at most one agreement?
3. [O] Decide whether $M(q^2+1, q^2) \ge c\,q^4$, that is, whether adding a **single** letter to $AGL(1,q^2)$ can preserve $\Theta(n^2)$ rows. Proposition 5 shows the line method cannot.

*Falsification.* Exact agreement checks for $q\in\{3,4,5,7\}$ ($n\le 53$). For statement 2, a single explicit array for $q = 5$, $r=3$ on 28 letters with $4\cdot 24 + 3 = 99$ rows settles the first open case.
*Lean.* Follow `PA.bound534`: explicit finite numberings and an agreement bound, Init only.
*Novelty.* $M(n,n-1)\le n(n-1)$ and the prime-power equality are classical. The insertion family is new from Blitz-1. Statement 1 and any resolution of statements 2–3 would be new.

### F5. The quadratic-phase boundary for direction colourings

*Statement [O].* For $q = p^{2t}$, among the $\binom{q+1}{(q+1)/2}$ direction colourings of $AG(2,q)$, all of them $SRG$ with Paley parameters, the minimum of the maximum 4-set codegree is attained by Peisert-type choices (cyclotomic index 4 with a twist), and Paley is never optimal for $q\ge 49$. Equivalently, the minimiser is the choice of directions least correlated with the quadratic character on $PG(1,q)$.
*Evidence [C].* For $q = 7$: 28 choices give 4 (including Peisert) and 42 give 5 (including Paley).
*Falsification.* $q = 9$ (252 choices) and $q = 25$ (choices up to $P\Gamma L(2,25)$ on $PG(1,25)$), computing exact maximum 4-set codegrees with bitsets.
*Lean.* A finite colouring plus `decide`-style codegree enumeration, as in local38.
*Novelty.* Peisert graphs and their clique numbers are known (Peisert 2001; Mullin's thesis). The 4-point codegree split among cospectral direction colourings, and its role as the rigidity/repair boundary (Principle 6), appear to be new.

---

## Limits of this pass

* Re-verified exactly here: everything marked [C]. Every count marked [R] (covering-design sizes, Ramsey colourings, van der Waerden witnesses, matrix-multiplication circuits, permutation-array files, girth-5 edge lists) was taken from the deliverables and was **not** replayed.
* The weight-5 template (768, 720) was not scanned: $2.7\times 10^6$ subsets. The weight-7 code $[[640,128,17]]$ and the weight-6 codes 612 and 432 have no local witness file among the inputs, so the scans cover 800, 952, 810 and 792 only.
* Two discrepancies between specification and deliverable: the spec lists $R(C_4,C_4,C_4,K_4)\ge 36$ while local38 certifies **37** (edge split $3\cdot 84+378 = 630 = \binom{36}{2}$ [C]); and $M(291..297)$ is listed as $\ge 4608$ while the formula gives $4608+r$.
* No new Lean proofs were written in this pass. The targets come with Init-only formalisation plans.

---

## Appendix A — Verbatim reproducibility package

### A.1 Commands (run from `scratch/sprint_dec24/`, CPU only, standard library only)

```sh
D=astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/
for a in "800-204-20 8" "952-242-20 8" "810-162-17 10"; do set -- $a
  python3 -I -B opus_v22_checks/cofactor.py $D $1 $2; done        > fast.txt   # ~5 s
time python3 -I -B opus_v22_checks/cofactor.py $D 792-88-19 18     > w6.txt     # 2m16s
python3 -I -B opus_v22_checks/aux_checks.py                        > aux.txt    # ~3 s
```

Arguments of `cofactor.py`: witness directory, code name, number of column blocks $N$ (so $p = n/N$), and an optional cap on subsets. The script rebuilds the protograph, checks that the layout is quasi-cyclic, recomputes both ranks, forms every cofactor $u_J$, aborts if any cofactor fails the explicit syndrome check against the same-type checks, and reports the lightest cofactor outside the other type's row space.

### A.2 SHA-256 receipts

| File | SHA-256 |
|---|---|
| `opus_v22_checks/cofactor.py` | `9dfe8f0661e4b97e01f8c794fe19b38fac062a73c672ccb4582d3dc3fc1b357b` |
| `opus_v22_checks/aux_checks.py` | `e3ef4a9234b26cfc919c5952455c419037de534362488eb4c6f713febacaa291` |
| `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/800-204-20.json` | `493ffc54d5e670d932f4c21734ac24e1e32bf40820da428ba5a6f39e00f5b227` |
| `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/952-242-20.json` | `865a7429e44497e5fa8cc89814ab7a09ed44c2aeeebcc0863185de0399179efc` |
| `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/810-162-17.json` | `dff0b1968cf43fa02e63ad3fc6ba37d1853bd5a4fd12459f7e2de9b3e25bf6cb` |
| `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/792-88-19.json` | `1f8ba2969e8e63f21dd1aa5acbd5a7229ca53c13cf72839a1e7f999d3d40a788` |
| `astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes/768-64-13.json` | `0bdd7b02f0dfc0696623a4c94cc983dc58a6f7a4643bb88c6a8e8bd1d36de118` |
| stdout `fast.txt` | `ff113355f0bfee7aa9ec82ba24ae706cf2976c072dc613126d3a13b696adab19` |
| stdout `w6.txt` | `8dc60f32defc9b1c7a021b19e39300bbeaa2c3cfc1fbc14a8c5d1f7f6eae7d73` |
| stdout `aux.txt` | `149ce7556ced0c4af454bb3b929ac04021b358cc63bf6805745339675c74e4df` |

### A.3 Verbatim `opus_v22_checks/cofactor.py`

```python
"""Cofactor (Cramer) cycle bound for quasi-cyclic CSS codes.

For each code: recover the protograph (row block r, column block j) -> shift,
then for (m+1)-subsets J of columns build the cofactor vector of H (H u = 0
over F2[t]/(t^p-1)), and test whether it is a nontrivial logical (outside the
row space of the other check matrix). Reports the smallest nontrivial weight.
Exact integer/bitset arithmetic only.
"""
import itertools
import json
import sys

D = sys.argv[1]
NAME = sys.argv[2]
NCOL = int(sys.argv[3])
MAXJ = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9

c = json.load(open(D + NAME + ".json"))
n, k = c["n"], c["k"]
p = n // NCOL
assert p * NCOL == n


def proto(rows):
    blocks = []
    for b in range(len(rows) // p):
        r0 = rows[b * p]
        ent = {}
        for col in r0:
            j, s = divmod(col, p)
            ent[j] = s  # row i=0 -> column j*p + s
        blocks.append(ent)
    # sanity: row i of block b is translate
    for b, ent in enumerate(blocks):
        for i in range(p):
            exp = sorted(j * p + (i + s) % p for j, s in ent.items())
            if sorted(rows[b * p + i]) != exp:
                raise SystemExit("not quasi-cyclic in assumed layout")
    return blocks


PX = proto(c["checks"]["X"])
PZ = proto(c["checks"]["Z"])


def rowspace_basis(rows):
    basis = {}
    for r in rows:
        v = 0
        for col in r:
            v ^= 1 << col
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return basis


def reduce(v, basis):
    while v:
        h = v.bit_length() - 1
        if h in basis:
            v ^= basis[h]
        else:
            return v
    return 0


BX = rowspace_basis(c["checks"]["X"])
BZ = rowspace_basis(c["checks"]["Z"])
print(NAME, "p=", p, "rank X", len(BX), "rank Z", len(BZ), "k=", n - len(BX) - len(BZ), "claimed", k)


def det_poly(P, rows, cols):
    """determinant over F2[Z_p] of monomial submatrix: dict exponent->coef mod 2"""
    acc = {}

    def rec(i, used, e):
        if i == len(rows):
            acc[(-e) % p] = acc.get((-e) % p, 0) ^ 1
            return
        ent = P[rows[i]]
        for cc in cols:
            if cc in used or cc not in ent:
                continue
            used.add(cc)
            rec(i + 1, used, e + ent[cc])
            used.discard(cc)

    rec(0, set(), 0)
    return [e for e, v in acc.items() if v]


def perm01(P, rows, cols):
    cnt = 0

    def rec(i, used):
        nonlocal cnt
        if i == len(rows):
            cnt += 1
            return
        ent = P[rows[i]]
        for cc in cols:
            if cc in used or cc not in ent:
                continue
            used.add(cc)
            rec(i + 1, used)
            used.discard(cc)

    rec(0, set())
    return cnt


def scan(P, Bother, label):
    m = len(P)
    rows = list(range(m))
    best = None
    best_sv = None
    tested = 0
    for J in itertools.combinations(range(NCOL), m + 1):
        tested += 1
        if tested > MAXJ:
            break
        sv = sum(perm01(P, rows, [x for x in J if x != j]) for j in J)
        if sv == 0:
            continue
        if best_sv is None or sv < best_sv[0]:
            best_sv = (sv, J)
        vec = 0
        w = 0
        for j in J:
            exps = det_poly(P, rows, [x for x in J if x != j])
            for e in exps:
                vec ^= 1 << (j * p + e)
            w += len(exps)
        if w == 0:
            continue
        for rr in SAME[label[0]]:
            rv = 0
            for col in rr:
                rv ^= 1 << col
            if bin(rv & vec).count('1') % 2:
                raise SystemExit('cofactor is not a cycle: convention bug')
        # u is a cycle for P's matrix by Laplace; nontrivial iff outside rowspace of other type
        if reduce(vec, Bother):
            if best is None or w < best[0]:
                best = (w, J)
    print(label, "min SV permanent bound", best_sv, "| min nontrivial cofactor logical weight", best, "| subsets", min(tested, MAXJ))


SAME={'X': c['checks']['Z'], 'Z': c['checks']['X']}
# X-logicals: in ker H_Z, outside rowspace(H_X)
scan(PZ, BX, "X-sector (cofactors of H_Z):")
scan(PX, BZ, "Z-sector (cofactors of H_X):")
```

### A.4 Exact output of `cofactor.py` (`fast.txt`, then `w6.txt` including `time`)

```text
800-204-20 p= 100 rank X 298 rank Z 298 k= 204 claimed 204
X-sector (cofactors of H_Z): min SV permanent bound (24, (0, 1, 2, 3)) | min nontrivial cofactor logical weight (24, (0, 1, 2, 3)) | subsets 70
Z-sector (cofactors of H_X): min SV permanent bound (24, (0, 1, 2, 3)) | min nontrivial cofactor logical weight (24, (0, 1, 2, 3)) | subsets 70
952-242-20 p= 119 rank X 355 rank Z 355 k= 242 claimed 242
X-sector (cofactors of H_Z): min SV permanent bound (24, (0, 1, 2, 3)) | min nontrivial cofactor logical weight (24, (0, 1, 2, 3)) | subsets 70
Z-sector (cofactors of H_X): min SV permanent bound (24, (0, 1, 2, 3)) | min nontrivial cofactor logical weight (24, (0, 1, 2, 3)) | subsets 70
810-162-17 p= 81 rank X 324 rank Z 324 k= 162 claimed 162
X-sector (cofactors of H_Z): min SV permanent bound (22, (0, 1, 2, 3, 4)) | min nontrivial cofactor logical weight (19, (0, 1, 3, 5, 6)) | subsets 252
Z-sector (cofactors of H_X): min SV permanent bound (22, (0, 1, 2, 3, 4)) | min nontrivial cofactor logical weight (19, (0, 1, 2, 5, 6)) | subsets 252
792-88-19 p= 44 rank X 352 rank Z 352 k= 88 claimed 88
X-sector (cofactors of H_Z): min SV permanent bound (30, (0, 1, 3, 4, 7, 10, 11, 13, 14)) | min nontrivial cofactor logical weight (28, (0, 1, 2, 3, 4, 7, 11, 13, 14)) | subsets 48620
Z-sector (cofactors of H_X): min SV permanent bound (30, (0, 1, 2, 3, 4, 5, 9, 12, 16)) | min nontrivial cofactor logical weight (28, (0, 1, 2, 3, 4, 5, 6, 7, 9)) | subsets 48620

real	2m15.867s
user	2m15.144s
sys	0m0.045s
```

### A.5 Verbatim `opus_v22_checks/aux_checks.py`

```python
"""Auxiliary exact checks for OPUS_V22_PURE_MATH_UNIFICATION.md.

Pure integer arithmetic (Python ints, fractions.Fraction); standard library only.
Sections:
  [A] kd^2/n arithmetic, rate law k = 2p (+4), MacKay-Davey permanent ceiling
  [B] Lucas return grid: 4-branch closed form for g_n(m), Smith normal form of A^n - I
  [C] Laver tables A_n: left self-distributivity and period of row 1
  [D] AG(2,7) direction colourings: Paley(49), Peisert(49), 70 choices
  [E] Permutation-array formula, DTS scope identity, Schonheim bounds, misc.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, comb

print("[A] CSS arithmetic")
codes = [(800, 204, 20, 8, 8), (952, 242, 20, 8, 8), (608, 156, 18, 8, 8), (616, 158, 18, 8, 8),
         (456, 118, 16, 8, 8), (640, 128, 17, 7, 10), (810, 162, 17, 7, 10), (792, 88, 19, 6, 18),
         (612, 68, 18, 6, 18), (432, 48, 16, 6, 18), (720, 60, 13, 5, 24), (768, 64, 13, 5, 24)]
for n, k, d, w, N in codes:
    p = n // N
    extra = k - 2 * p
    r = Fraction(k * d * d, n)
    print(f"  [[{n},{k},{d}]] w={w} N={N} p={p} k-2p={extra} kd^2/n={float(r):.4f}")
print("  [[144,12,12]] kd^2/n =", Fraction(12 * 144, 144), "; 792 ratio / 12 =", f"{float(Fraction(88*361,792)/12):.4f}")
# MacKay-Davey: all-ones m x N protograph, (m+1)-subset of columns, each cofactor weight <= m!
for m in (2, 3, 4):
    print(f"  all-ones {m}-row protograph cofactor ceiling (m+1)*m! =", (m + 1) * len(list(permutations(range(m)))))
# thresholds
def min_d(target, k, n):
    d = 1
    while Fraction(k * d * d, n) <= target:
        d += 1
    return d
print("  w=8, p=100 (k=204,n=800): least d with kd^2/n>125 :", min_d(125, 204, 800), "; at d=24:", float(Fraction(204 * 576, 800)))
print("  w=8 asymptotic ceiling 144+288/p at p=100,119:", float(144 + Fraction(288, 100)), float(144 + Fraction(288, 119)))
print("  w=6 template k/n=1/9: least d with kd^2/n>50 :", min_d(50, 88, 792), "; cofactor ceiling d<=28 gives", float(Fraction(28 * 28, 9)))
print("  w=7 template k/n=1/5: cofactor ceiling d<=19 gives", float(Fraction(19 * 19, 5)))

print("[B] Lucas return grids, A=[[m,1],[1,0]], U_0=0,U_1=1,U_{n+1}=mU_n+U_{n-1}, V_0=2,V_1=m")
def UV(m, N):
    U, V = [0, 1], [2, m]
    for _ in range(N):
        U.append(m * U[-1] + U[-2]); V.append(m * V[-1] + V[-2])
    return U, V
def closed(m, n, U, V):
    if n % 4 == 0:
        return gcd(2, m) * abs(U[n // 2])
    if n % 4 == 2:
        return abs(V[n // 2])
    return 2 if (m % 2 and n % 3 == 0) else 1
bad = 0; cnt = 0
for m in range(-40, 41):
    U, V = UV(m, 305)
    for n in range(1, 301):
        g = gcd(U[n], U[n - 1] - 1)
        # matrix A^n - I entries: [[U_{n+1}-1, U_n],[U_n, U_{n-1}-1]]
        a, b, c, d = U[n + 1] - 1, U[n], U[n], U[n - 1] - 1
        d1 = gcd(gcd(a, b), gcd(c, d))
        det = a * d - b * c
        assert det == 1 - V[n] + (-1) ** n, (m, n)
        if d1 != g or closed(m, n, U, V) != g:
            bad += 1
        if det != 0:
            assert abs(det) % (g * g) == 0, (m, n)  # d1 | d2
        cnt += 1
print(f"  4-branch closed form and d1(A^n-I)=g_n checked on {cnt} pairs (|m|<=40, 1<=n<=300): mismatches = {bad}")
U, V = UV(1, 30)
g24 = gcd(U[24], U[23] - 1); det24 = 1 - V[24] + 1
print(f"  Fibonacci: F_24={U[24]} F_23={U[23]} g_24={g24} det(A^24-I)={det24} SNF=({g24},{abs(det24)//g24}) L_24-2-5F_12^2={V[24]-2-5*U[12]**2}")
print("  Fibonacci g_n, n=1..30:", [gcd(U[n], U[n-1]-1) for n in range(1, 31)])
# fixed points of A^n on the torus: brute force count of x in (Z/M)^2 ... equivalently |coker|
def fix_count_brute(m, n):
    U, V = UV(m, n + 2)
    a, b, c, d = U[n + 1] - 1, U[n], U[n], U[n - 1] - 1
    D = abs(a * d - b * c)
    # points x in [0,1)^2 with (A^n - I)x in Z^2  <=> x in (A^n-I)^{-1} Z^2 / Z^2 ; count lattice points
    cntp = 0
    for u in range(D):
        for v in range(D):
            # x = (u/D, v/D); need (a u + b v)/D, (c u + d v)/D integers
            if (a * u + b * v) % D == 0 and (c * u + d * v) % D == 0:
                cntp += 1
    return cntp, D
for (m, n) in [(1, 4), (1, 6), (1, 8), (2, 4), (3, 6), (1, 9)]:
    print(f"  torus Fix(A^{n}), m={m}: brute count, |det| =", fix_count_brute(m, n))

print("[C] Laver tables")
def laver(n):
    N = 1 << n
    T = [[0] * (N + 1) for _ in range(N + 1)]
    for b in range(1, N + 1):
        T[N][b] = b
    for a in range(N - 1, 0, -1):
        T[a][1] = a + 1
        for b in range(1, N):
            T[a][b + 1] = T[T[a][b]][a + 1]
    return T
periods = []
for n in range(0, 11):
    T = laver(n); N = 1 << n
    row = T[1][1:]
    per = next(q for q in range(1, N + 1) if all(row[i] == row[i % q] for i in range(N)))
    periods.append(per)
    if n <= 5:
        ok = all(T[a][T[b][c]] == T[T[a][b]][T[a][c]] for a in range(1, N + 1) for b in range(1, N + 1) for c in range(1, N + 1))
        assert ok
    if n >= 1:  # projection A_n -> A_{n-1}, x -> x mod 2^{n-1} (rep in 1..2^{n-1}) is a homomorphism
        Tp = laver(n - 1); M = N // 2
        pr = lambda x: (x - 1) % M + 1
        assert all(pr(T[a][b]) == Tp[pr(a)][pr(b)] for a in range(1, N + 1) for b in range(1, N + 1))
print("  LD identity verified n<=5; projections A_n->A_{n-1} homomorphisms verified n<=10")
print("  period of row 1 in A_n, n=0..10:", periods)

print("[D] AG(2,7) direction colourings on 49 vertices")
P = 7
def mul(x, y):  # F_49 = F_7[i], i^2=-1
    return ((x[0] * y[0] - x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)
def order(x):
    y, k = x, 1
    while y != (1, 0):
        y = mul(y, x); k += 1
    return k
omega = next((a, b) for a in range(P) for b in range(P) if (a, b) != (0, 0) and order((a, b)) == 48)
powers = [(1, 0)]
for _ in range(47):
    powers.append(mul(powers[-1], omega))
dlog = {x: j for j, x in enumerate(powers)}
# direction class of nonzero vector = dlog mod 8 (F_7^* = <omega^8>)
pts = [(a, b) for a in range(P) for b in range(P)]
idx = {x: i for i, x in enumerate(pts)}
def dirclass(x, y):
    return dlog[((y[0] - x[0]) % P, (y[1] - x[1]) % P)] % 8
DC = [[None if i == j else dirclass(pts[i], pts[j]) for j in range(49)] for i in range(49)]
def stats(S):
    out = []
    for colour in (S, set(range(8)) - S):
        nb = [sum(1 << j for j in range(49) if j != i and DC[i][j] in colour) for i in range(49)]
        deg = {bin(x).count("1") for x in nb}
        t3 = max(bin(nb[a] & nb[b] & nb[c]).count("1") for a, b, c in combinations(range(49), 3))
        t4 = 0
        for a, b in combinations(range(49), 2):
            ab = nb[a] & nb[b]
            for c in range(b + 1, 49):
                abc = ab & nb[c]
                if bin(abc).count("1") <= t4:
                    continue
                for d in range(c + 1, 49):
                    v = bin(abc & nb[d]).count("1")
                    if v > t4:
                        t4 = v
        out.append((deg, t3, t4))
    return out
hist = {}
paley = frozenset({0, 2, 4, 6}); peisert = frozenset({0, 1, 4, 5})
special = {}
for S in combinations(range(8), 4):
    S = frozenset(S)
    if 0 not in S:  # complement pair counted via its representative containing class 0
        continue
    st = stats(S)
    key = max(st[0][2], st[1][2])
    t3 = max(st[0][1], st[1][1])
    hist[(t3, key)] = hist.get((t3, key), 0) + 2  # S and its complement
    if S in (paley, peisert):
        special["Paley" if S == paley else "Peisert"] = st
print("  omega =", omega, "; histogram {(max triple codeg, max 4-set codeg): #ordered choices}:", hist)
print("  Paley(49) [deg,t3,t4] per colour:", special.get("Paley"))
print("  Peisert(49) [deg,t3,t4] per colour:", special.get("Peisert"))

print("[E] Misc identities")
def pa(q, r):
    return (q - 1) * (q * q - 1) + r
for q, r in [(23, 5), (19, 2), (9, 4)] + [(17, r) for r in range(2, 9)]:
    print(f"  q={q} r={r} n={q*q+r}: (q-1)(q^2-1)+r = {pa(q, r)}  (r<=q/2: {2*r <= q})")
print("  DTS(8,8) scope 392: sum_{361..392} d =", sum(range(361, 393)), "; (12048+2*174)/4 =", Fraction(12048 + 348, 4),
      "; counting floor n*k(k+1)/2 =", 8 * 36)
def schonheim(v, k, t):
    if t == 0:
        return 1
    x = schonheim(v - 1, k - 1, t - 1)
    return -((-v * x) // k)
for v, k, t in [(19, 7, 5), (20, 7, 5), (20, 8, 6), (21, 8, 6), (43, 5, 3), (44, 5, 3), (45, 5, 3), (35, 6, 4)]:
    print(f"  Schonheim L({v},{k},{t}) = {schonheim(v, k, t)}; C(v,t) = {comb(v, t)}")
print("  R(C4,C4,C4,K4)>=37 edge split 3*84+378 =", 3 * 84 + 378, "= C(36,2) =", comb(36, 2))
print("  girth-5 base: 11^3 + 11*(15+16) =", 11 ** 3 + 11 * 31, "; 1331-11*42+90 =", 1331 - 462 + 90, "; +267 =", 1331 - 462 + 90 + 267)
# symmetric 3x3 product: span of A*B over symmetric A,B is all of M_3 -> output flattening rank 9
basis = []
sym = []
for i in range(3):
    for j in range(i, 3):
        E = [[0] * 3 for _ in range(3)]; E[i][j] = 1; E[j][i] = 1; sym.append(E)
vecs = []
for A in sym:
    for B in sym:
        C = [[sum(A[i][l] * B[l][j] for l in range(3)) for j in range(3)] for i in range(3)]
        vecs.append([Fraction(C[i][j]) for i in range(3) for j in range(3)])
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
print("  symmetric 3x3 product tensor: output flattening rank over Q =", rank(vecs), "(trivial lower bound on bilinear rank)")
```

### A.6 Exact output of `aux_checks.py` (`aux.txt`)

```text
[A] CSS arithmetic
  [[800,204,20]] w=8 N=8 p=100 k-2p=4 kd^2/n=102.0000
  [[952,242,20]] w=8 N=8 p=119 k-2p=4 kd^2/n=101.6807
  [[608,156,18]] w=8 N=8 p=76 k-2p=4 kd^2/n=83.1316
  [[616,158,18]] w=8 N=8 p=77 k-2p=4 kd^2/n=83.1039
  [[456,118,16]] w=8 N=8 p=57 k-2p=4 kd^2/n=66.2456
  [[640,128,17]] w=7 N=10 p=64 k-2p=0 kd^2/n=57.8000
  [[810,162,17]] w=7 N=10 p=81 k-2p=0 kd^2/n=57.8000
  [[792,88,19]] w=6 N=18 p=44 k-2p=0 kd^2/n=40.1111
  [[612,68,18]] w=6 N=18 p=34 k-2p=0 kd^2/n=36.0000
  [[432,48,16]] w=6 N=18 p=24 k-2p=0 kd^2/n=28.4444
  [[720,60,13]] w=5 N=24 p=30 k-2p=0 kd^2/n=14.0833
  [[768,64,13]] w=5 N=24 p=32 k-2p=0 kd^2/n=14.0833
  [[144,12,12]] kd^2/n = 12 ; 792 ratio / 12 = 3.3426
  all-ones 2-row protograph cofactor ceiling (m+1)*m! = 6
  all-ones 3-row protograph cofactor ceiling (m+1)*m! = 24
  all-ones 4-row protograph cofactor ceiling (m+1)*m! = 120
  w=8, p=100 (k=204,n=800): least d with kd^2/n>125 : 23 ; at d=24: 146.88
  w=8 asymptotic ceiling 144+288/p at p=100,119: 146.88 146.42016806722688
  w=6 template k/n=1/9: least d with kd^2/n>50 : 22 ; cofactor ceiling d<=28 gives 87.11111111111111
  w=7 template k/n=1/5: cofactor ceiling d<=19 gives 72.2
[B] Lucas return grids, A=[[m,1],[1,0]], U_0=0,U_1=1,U_{n+1}=mU_n+U_{n-1}, V_0=2,V_1=m
  4-branch closed form and d1(A^n-I)=g_n checked on 24300 pairs (|m|<=40, 1<=n<=300): mismatches = 0
  Fibonacci: F_24=46368 F_23=28657 g_24=144 det(A^24-I)=-103680 SNF=(144,720) L_24-2-5F_12^2=0
  Fibonacci g_n, n=1..30: [1, 1, 2, 1, 1, 4, 1, 3, 2, 11, 1, 8, 1, 29, 2, 21, 1, 76, 1, 55, 2, 199, 1, 144, 1, 521, 2, 377, 1, 1364]
  torus Fix(A^4), m=1: brute count, |det| = (5, 5)
  torus Fix(A^6), m=1: brute count, |det| = (16, 16)
  torus Fix(A^8), m=1: brute count, |det| = (45, 45)
  torus Fix(A^4), m=2: brute count, |det| = (32, 32)
  torus Fix(A^6), m=3: brute count, |det| = (1296, 1296)
  torus Fix(A^9), m=1: brute count, |det| = (76, 76)
[C] Laver tables
  LD identity verified n<=5; projections A_n->A_{n-1} homomorphisms verified n<=10
  period of row 1 in A_n, n=0..10: [1, 1, 2, 4, 4, 8, 8, 8, 8, 16, 16]
[D] AG(2,7) direction colourings on 49 vertices
  omega = (1, 2) ; histogram {(max triple codeg, max 4-set codeg): #ordered choices}: {(7, 4): 28, (7, 5): 42}
  Paley(49) [deg,t3,t4] per colour: [({24}, 7, 5), ({24}, 7, 5)]
  Peisert(49) [deg,t3,t4] per colour: [({24}, 7, 4), ({24}, 7, 4)]
[E] Misc identities
  q=23 r=5 n=534: (q-1)(q^2-1)+r = 11621  (r<=q/2: True)
  q=19 r=2 n=363: (q-1)(q^2-1)+r = 6482  (r<=q/2: True)
  q=9 r=4 n=85: (q-1)(q^2-1)+r = 644  (r<=q/2: True)
  q=17 r=2 n=291: (q-1)(q^2-1)+r = 4610  (r<=q/2: True)
  q=17 r=3 n=292: (q-1)(q^2-1)+r = 4611  (r<=q/2: True)
  q=17 r=4 n=293: (q-1)(q^2-1)+r = 4612  (r<=q/2: True)
  q=17 r=5 n=294: (q-1)(q^2-1)+r = 4613  (r<=q/2: True)
  q=17 r=6 n=295: (q-1)(q^2-1)+r = 4614  (r<=q/2: True)
  q=17 r=7 n=296: (q-1)(q^2-1)+r = 4615  (r<=q/2: True)
  q=17 r=8 n=297: (q-1)(q^2-1)+r = 4616  (r<=q/2: True)
  DTS(8,8) scope 392: sum_{361..392} d = 12048 ; (12048+2*174)/4 = 3099 ; counting floor n*k(k+1)/2 = 288
  Schonheim L(19,7,5) = 554; C(v,t) = 11628
  Schonheim L(20,7,5) = 852; C(v,t) = 15504
  Schonheim L(20,8,6) = 1385; C(v,t) = 38760
  Schonheim L(21,8,6) = 2237; C(v,t) = 54264
  Schonheim L(43,5,3) = 1265; C(v,t) = 12341
  Schonheim L(44,5,3) = 1329; C(v,t) = 13244
  Schonheim L(45,5,3) = 1485; C(v,t) = 14190
  Schonheim L(35,6,4) = 3611; C(v,t) = 52360
  R(C4,C4,C4,K4)>=37 edge split 3*84+378 = 630 = C(36,2) = 630
  girth-5 base: 11^3 + 11*(15+16) = 1672 ; 1331-11*42+90 = 959 ; +267 = 1226
  symmetric 3x3 product tensor: output flattening rank over Q = 9 (trivial lower bound on bilinear rank)
```

### A.7 Reading the receipts

* `rank X 298 rank Z 298 k= 204 claimed 204`: the rank law of O1 ($3p-2$ per side at $p=100$).
* `min nontrivial cofactor logical weight (24, ...)` in **both** sectors of 800 and 952: the hypothesis of Theorem 1 holds, so $d\le 24$.
* 810: 19/19 means $d\le 19$. 792: 28/28 means $d \le 28$, against the shift-free support bound 30.
* `[B] ... mismatches = 0`: Theorem 7 on 24,300 pairs. `SNF=(144,720)`: the Fibonacci $n=24$ return grid.
* `[D] ... {(7, 4): 28, (7, 5): 42}`: Principle 6 / X1. Paley gives $t_4=5$ and Peisert gives $t_4 = 4$.
* `[E]`: the permutation-array formula instances (including the $4608+r$ discrepancy), the DTS identity $4S = 12048 + 2\cdot 174$ so $S = 3099$, the Schönheim values, the Ramsey edge split, the girth-5 arithmetic, and the output-flattening rank 9.
