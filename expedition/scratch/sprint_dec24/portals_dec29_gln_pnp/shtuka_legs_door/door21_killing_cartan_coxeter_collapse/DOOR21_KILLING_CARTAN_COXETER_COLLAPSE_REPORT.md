# Door 21 · Killing–Cartan classification of integral Cartan scalars

**[PROVED]** For every reduced irreducible crystallographic type in the question, on the **coroot lattice**, the fixed and repeated supports are the primes through the number of roots. The mixed support is exactly the primes through the **ordinary Coxeter number**. Dualizing preserves that support. For the 42 requested rows, 586 classical and 92 exceptional group–prime pairs disappear, **678 in total**. Repeated occurrences of the same prime in different rows are counted separately.

**[SCOPE]** These are integer ideals of a particular Cartan-constituent calculation. There are **zero** newly admitted residue characteristics. The mixed detector and its integer gcd are the Door 17 variation. Liu's \(e\) is an endomorphism. The arithmetic is conditional on using that detector and does not extend geometric Satake or the vanishing-cycle proof to torsion coefficients.

**[NUMERICAL STATUS]** The three supports and the fixed and repeated integers are exact in all 42 rows. The mixed generator is evaluated fully in 41 rows. For \(E_8\) all odd valuations are exact and \(v_2(M)\) is 212 or 213. Section 5.5 gives the finite test for the remaining bit. The R4 run and the additional calculation have separate records.

## 1. Definition and three distinct integers

**[SOURCE]** The local [Liu v2 text](../../../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt) has Theorem 1.2 at LF 209–249, especially 244–246. See also the [numbered extract](../door12_liu_exceptional_sheaf_audit/LIU_V2_LF_EXTRACT.txt), [Door 17 §§3, 5–7](../door17_liu_exceptional_denominators/DOOR17_LIU_EXCEPTIONAL_DENOMINATORS_REPORT.md) and [its oracle source](../door17_liu_exceptional_denominators/verify_door17_exceptional_denominators.py). Set-ups 10.7–8 give the simply connected derived group and ordered sites. Lemmas 10.11–12, LF 10024–10427, give the moving root lines, the \(m\) moving sites plus a separate marker, the fold projection and the top constituent. Theorem 10.13 and Corollary 10.14, LF 10428–10505, use the given hypotheses on eigenisomorphisms, extension, the Borel and descent. Step 5 at 10707–10730 needs the scalar and dimension to be nonzero over the characteristic-zero field. Theorem 12.9 invokes this branch. Here \(q\) always denotes an arithmetic test prime, independent of \(p\) and of the auxiliary \(\ell\ne p\).

Let \(L=Q^\vee\), \(r=\operatorname{rank}G\), \(N=|\Phi^+|\), \(m=2N=rh\), \(H=\prod_{\beta>0}\operatorname{ht}(\beta)\) and
\[
 D(x)=\prod_{\beta>0}\langle\beta,x\rangle,\quad F=D^2,\quad
 T(w)=[t_1\cdots t_m]F\left(\sum_j t_j\lambda_j\right).
\]
Here \(w=(\lambda_j)\) consists of dominant elements of \(L\), including singular labels. Use \(E_G(w)=|T(w)|\). The signed eigenvalue is \((-1)^NT(w)\) since each opposite pair contributes a minus sign. The common divisor-class convention disappears in even degree. Each root-line factor is linear in the moving classes and the fold projector retains exactly the monomials using every site. This gives the coefficient above under [Door 17 §5.2](../door17_liu_exceptional_denominators/DOOR17_LIU_EXCEPTIONAL_DENOMINATORS_REPORT.md). The next calculations only require that integer definition.

**[PROVED]** Write \(E\) for the source magnitude at \(2\rho^\vee\) on every leg, \(R\) for the gcd over one common varying label, and \(M\) for the all-tuples gcd. Then
\[
 E=m!2^mH^2,\qquad R=m!H^2 f^2,\qquad M\mid R\mid E.
\]
Repeated labels give \(m!D(\lambda)^2\) because all \(m!\) words survive. For \(2\rho^\vee\) the simple pairings are 2. The reduced denominator of the inverse of the signed scalar is \(E\). Writing \(P_s=\prod_{q\le s,\ q\ \mathrm{prime}}q\), the least positive localization parameters for \(E,R,M\) are respectively \(P_m,P_m,P_h\). In \(\mathbb Z_\ell\) the mixed ideal becomes \(\ell^{v_\ell(M)}\mathbb Z_\ell\). Over \(\mathbb F_\ell\) it is zero iff \(\ell\le h\). A Bézout combination is a combination of integers, with no assumption that the different tensor products share an endomorphism ring.

## 2. Root data and the repeated-label correction

The height partition is encoded by the multiset \(b\) below. Height \(j\) occurs \(\#\{b_i\ge j\}\) times, so \(H=\prod_i b_i!\). Set \(a_q(s)=\sum_{k\ge1}\lfloor s/q^k\rfloor\). Counting multiples gives the exact fixed and repeated valuations
\[
 v_q(E)=a_q(m)+2\sum_i a_q(b_i)+m[q=2],\qquad
 v_q(R)=a_q(m)+2\sum_i a_q(b_i)+2v_q(f).
\]

| Type | \(m\) | \(h\) | \(h^\vee\) | \(b\) | \(f\) |
|---|---:|---:|---:|---|---|
| \(A_n\), \(n\ge1\) | \(n(n+1)\) | \(n+1\) | \(n+1\) | \(1,2,\ldots,n\) | 2 for odd \(n\), else 1 |
| \(B_n\), \(n\ge2\) | \(2n^2\) | \(2n\) | \(2n-1\) | \(1,3,\ldots,2n-1\) | \(2^{v_2(2n)}\) if \(n(n+1)/2\) odd, else 1 |
| \(C_n\), \(n\ge2\) | \(2n^2\) | \(2n\) | \(n+1\) | \(1,3,\ldots,2n-1\) | \(2^n\) |
| \(D_n\), \(n\ge4\) | \(2n(n-1)\) | \(2n-2\) | \(2n-2\) | \(1,3,\ldots,2n-3\) and \(n-1\) | \(2^{v_2(2n)}\) if \(n(n-1)/2\) odd, else 1 |
| \(G_2\) | 12 | 6 | 4 | 1,5 | 1 |
| \(F_4\) | 48 | 12 | 9 | 1,5,7,11 | 1 |
| \(E_6\) | 72 | 12 | 12 | 1,4,5,7,8,11 | 1 |
| \(E_7\) | 126 | 18 | 18 | 1,5,7,9,11,13,17 | 8 |
| \(E_8\) | 240 | 30 | 30 | 1,7,11,13,17,19,23,29 | 1 |

**[DERIVATION]** Use \(e_i-e_j\) in \(A\), \(e_i\pm e_j\) for \(i<j\) in \(B,C,D\), and add \(e_i\) or \(2e_i\) in \(B,C\). In \(A\) the differences have height \(j-i\). In \(B,C\), roots beginning at index 1 contribute the interval 1 through \(2n-1\) once, by pairing with \(\rho^\vee=(n,\ldots,1)\) or \((n-1/2,\ldots,1/2)\). In \(D\), \(\rho^\vee=(n-1,\ldots,0)\) gives 1 through \(2n-3\) and another \(n-1\). Removing the first index proves the partition by induction, using the same lists at the small endpoints. Summing gives \(m\). The exceptional rows are finite reflection closures verified in the [script](verify_door21_killing_cartan_collapse.py).

Here \(h=1+\operatorname{ht}(\theta)=1+\operatorname{ht}(\theta_{\Phi^\vee})\). The dual Coxeter number uses \(1+\operatorname{ht}(\theta^\vee)\) for the coroot of the highest root. In \(B,D\) the highest root is \(e_1+e_2\), in \(C\) it is \(2e_1\). If the highest root has marks \(m_i\), its coroot has marks \(m_i(\alpha_i,\alpha_i)/(\theta,\theta)\). This gives the displayed values. The verifier also computes the maxima in the transposed root system. The low-rank aliases \(B_1,C_1=A_1\) and \(D_3=A_3\) add no simple types. \(D_2\) is reducible.

### Why these are exactly the factors \(f\)

**[PROVED]** Here is a lattice argument giving both divisibilities without needing a list of representation dimensions. Use the group ring of \(P^\vee\) with basis \(e^x\), and put \(A_x=\sum_{w\in W}\det(w)e^{wx}\). Take \(\delta=e^{\rho^\vee}\prod_{\alpha>0}(1-e^{-\alpha^\vee})\). Simple reflections change its sign. Each alternating polynomial is divisible by every binomial in this product by pairing terms across that reflection. Binomials in linearly independent directions are coprime in the Laurent polynomial UFD. Indeed over the complex numbers each splits into linear factors in a primitive character, and distinct directions have no common such factor. The binomials are primitive over the integers. Thus \(A_x/\delta\) is an integral invariant.

The support of \(\delta\) lies below \(\rho^\vee\) in positive-coroot order and its leading coefficient is one. The only regular dominant weight below \(\rho^\vee\) is itself, since a regular dominant integral weight differs from \(\rho^\vee\) by a dominant weight. A nonzero dominant weight pairs positively with the sum of positive roots. Alternating coefficients vanish on walls, proving \(\delta=A_{\rho^\vee}\). The same proof on the dual root system gives the denominator identity used below.

At \(e^x\mapsto\exp(t\langle u,x\rangle)\) the leading degree of \(\delta\) is \(N\) for regular \(u\). At degree \(N\) the coefficient of \(A_x\) as a polynomial in \(x\) is alternating and divisible by every root linear form. Its degree forces proportionality to \(D(x)\), and evaluation at \(\rho^\vee\) determines the constant. Thus the augmentation of \(A_x/\delta\) equals \(D(x)/H\). All terms of this quotient for \(x\in L\) have class \(-\rho^\vee\bmod L\), by the grading and absence of zero divisors. Conversely multiply any orbit sum in that class by \(\delta\). Its support is in \(L\), and decomposition into regular signed orbits expresses it as an integer combination of \(A_x\) with \(x\in L\). Dividing and augmenting proves that \(f\) is exactly the gcd of orbit sizes in the specified class. Singular \(x\) contribute zero. Dominant representatives suffice. Moreover \(f\mid2^N\) by the source evaluation, so only the 2-part remains.

* In the trivial class use the zero orbit. For \(A_n\) put \(d=n+1\). A nontrivial class here has coordinate sum \(d/2\bmod d\) using integral representatives modulo a common translation. For multiplicities \(m_j\) the orbit has size \(d!/\prod m_j!\). Multiplying it by each \(m_j/d\) gives an integer, so an odd orbit size would force every \(m_j\) divisible by \(2^{v_2(d)}\), impossible. Take \(s=2^{v_2(d)-1}\) entries equal to \(d/(2s)\), the rest zero. The orbit size \({d\choose s}\) has valuation 1 by the factorial formula.
* In \(B,D\) the coroot lattice is the even-sum integer lattice. The nontrivial class in question consists of odd-sum integer vectors. If \(k\) entries are odd then \(k\) is odd. There are at least the factors \({n\choose k}\) and \(2^k\) in the orbit size, except in \(D\) when all entries are odd, where \(2^{n-1}\) suffices. Indeed signs on the odd entries can be changed freely using one other coordinate for parity, and the sets of odd positions occur equally often. Now \(k{n\choose k}=n{n-1\choose k-1}\). The orbit of \(e_1\) has size \(2n\), attaining the minimum valuation.
* In \(C\) the coroot lattice is \(\mathbb Z^n\) and all entries in the indicated coset are half-odd-integral. Sign changes force \(2^n\), attained on the all-halves vector.
* The sums of positive coroots are even in every exceptional row except \(E_7\). In \(E_7\) the Cartan row lattice has index two and is the kernel of \(x_2+x_5+x_7\bmod2\) in simple pairings. A dominant odd weight has a positive coordinate among 2,5,7. Its stabilizer is contained in the corresponding fundamental-weight stabilizer by the chamber walls. The three orbit sizes are \(576,4032,56\), with gcd 8. These indices follow by deleting the indicated node and dividing the Weyl orders. The script also verifies the fundamental dimensions \(912,27664,56\) independently.


## 3. The all-rank theorem

**[PROVED] Polar content.** The set of dominant labels spans \(L\) over \(\mathbb Z\). For \(x\in L\) both \(x+k(2\rho^\vee)\) and \(k(2\rho^\vee)\) are dominant once \(k\) is large. The coefficient defining \(T\) is symmetric and multilinear, as every slot occurs once. In any lattice basis \(v_i\) write \(F(\sum x_i v_i)=\sum c_a x^a\). For an \(r\)-tuple of nonnegative integers \(a\) write \(a!=\prod_i a_i!\) and \(|a|=\sum_i a_i\). Then
\[
 M=\gcd_{|a|=m} |a!c_a|,\qquad v_q(M)=\min_{|a|=m}\left(v_q(c_a)+\sum_i a_q(a_i)\right)
 \quad (v_q(0)=+\infty).
\]
Indeed \(a_i\) copies of \(v_i\) give exactly \(a!c_a\). All evaluations are integer sums of these. A frame of index prime to \(q\) computes the same \(q\)-valuation since the adjugate clears that index. To turn an axis witness into a dominant witness preserving its residues at **all** primes through \(m\), add \(E(2\rho^\vee)\) to every axis. Each simple pairing increases by \(2E\), which exceeds the absolute values here. The change in \(T\) is divisible by \(E\). This also preserves a minimum valuation strictly below \(v_q(E)\). When equality holds the source tuple already attains it.

**[PROVED] Sharp lower support.** Since \(m=rh\), at least one \(a_i\ge h\). Thus \(h!\mid M\). This includes the endpoint when \(h\) is prime, even in \(A_1\). Another independent divisor is \(2(Hf)^2\). Inclusion–exclusion over subsets of \(N\) slots writes the polarization of \(D\) as a signed sum of values of \(D\), each divisible by \(Hf\). In the polarization of \(D^2\) complementary choices of the slots of the two factors are different and give identical products.

### 3.1. A single classical witness per type and rank

Put \(r=n\). Use coordinates \(y_i=x_i-x_{n+1}\) in the sum-zero model for \(A_n\), and ordinary Euclidean coordinates \(y_i\) otherwise. The following table specifies the **entire** polynomial and lattice. Write \(V(y)=\det(y_i^{e_j})_{1\le i,j\le n}\). Then \(D=\pm K V\), and the lattice consists of all integer \(y\) satisfying \(\sum_i y_i\equiv0\pmod d\).

| Family | \(e_j\) for \(1\le j\le n\) | \(K\) | \(d\) |
|---|---:|---:|---:|
| \(A_n\) | \(j\) | 1 | \(n+1\) |
| \(B_n\) | \(2j-1\) | 1 | 2 |
| \(C_n\) | \(2j-1\) | \(2^n\) | 1 |
| \(D_n\) | \(2j-2\) | 1 | 2 |

For \(A\), invert by \(x_{n+1}=-\sum y_i/(n+1)\). The differences to the last coordinate supply \(\prod y_i\) and the others give the Vandermonde. In \(B,C,D\), pairing \(e_i\pm e_j\) gives the Vandermonde in squares. The additional roots give the stated powers and \(K\). The classical simple coroots consist of adjacent differences with a final generator \(2e_n,e_n\) or \(e_{n-1}+e_n\), respectively, proving the lattice description.

The exponents are distinct and satisfy \(e_j+e_{n+1-j}=h\). Each permutation in the first determinant has **exactly one** partner in the second yielding \(y_1^h\cdots y_n^h\). All \(n!\) pairs have the sign of reversal. Taking \(h\) copies of each axis multiplied by \(d\) therefore gives
\[
 |T|=K^2d^{nh} n!(h!)^n .
\]
Every prime factor is at most \(h\). This one explicit tuple, shifted as above, disposes of the entire interval \(h<q\le m\). For \(q>m\) the source tuple suffices. The degree bound and this witness give the complete classical support for every admissible rank.

### 3.2. Closed finite valuation formula with the index correction

**[PROVED]** The following formula uses only \(n,q\) and the three columns of §3.1. It involves a finite signed sum and a finite minimum. It retains cancellations between terms.

For \(a\in\mathbb N^n\) of sum \(nh\) put \(m_j(a)=\#\{i:a_i=j\}\), \(u(a)=\prod_j m_j(a)!\). Let \(\sim\) mean equality up to sorting. Define
\[
 C(a)=K^2 a!\,u(a)
   \sum_{\substack{\pi\in S_n\\(e_i+e_{\pi(i)})_i\sim a}}\operatorname{sgn}(\pi).
\]
Fix the first permutation as the ordering of axes. The second permutation relative to it has the indicated sign. For each matching multiset exactly \(u(a)\) reorderings give **this ordered** \(a\), proving the formula for the ambient polar entries.

* If \(q\nmid d\), \(v_q(M)=\min_{|a|=nh}v_q(C(a))\).
* If \(q\mid d\), range over \(s\in\mathbb N^{n-1},z\in\mathbb N\) with \(|s|+z=nh\). Then
\[
 v_q(M)=\min_{s,z}v_q\!\left[
 d^z\sum_{0\le b\le s}(-1)^{|s-b|}
   \left(\prod_{i<n}{s_i\choose b_i}\right)
   C\big(b_1,\ldots,b_{n-1},nh-|b|\big)\right].
\]
Indeed use the basis \(e_i^{\rm std}-e_n^{\rm std}\) for \(i<n\) and \(d e_n^{\rm std}\). Choose which of the \(s_i\) slots retain the \(i\)-th vector. This proves the index correction, including the empty sum of coordinates for \(A_1\). In particular \(B_n,C_n\) have identical **odd valuations** for every \(n\). At 2 put \(U_n=\gcd_a C_{B_n}(a)\) on the ambient lattice. Then \(v_2(M_C)=2n+v_2(U_n)\), while \(v_2(M_B)\) is the second formula with \(d=2\). For example the two 2-valuations at rank six are 59 and 70.

**[CHECKED algorithm]** The verifier avoids a full enumeration of \(S_n\) by working modulo one more prime power than the trial exponent. The base for \(K=1\) is \(2\sum_i a_q(e_i)\). Matching \(e_i,e_j\) adds \(a_q(e_i+e_j)-a_q(e_i)-a_q(e_j)\), the valuation of a binomial coefficient. Repeating a sum for the \(k\)-th time adds \(v_q(k)\). These costs are nonnegative. The minimum remaining matching cost, ignoring repetitions, is computed by recursion on unused columns. Dropping a branch when this lower bound exceeds the remaining budget discards only multiples of the test modulus. The signs include the permutation used to visit the rows. The algorithm groups the surviving signed contributions before testing the residue.

For a constrained prime the change of basis is applied one axis at a time. Moving \(j\) slots from the last axis to a coordinate of current size \(i\) contributes \((-1)^j{i+j\choose j}\). The last \(z\) slots give \(d^z\). Completed coordinates and unprocessed coordinates are separately symmetric. Retain one sorted representative and choose each distinct next input size once. The next output must be at least the last completed size and cannot exceed the smallest unprocessed size plus the remaining slots. Every sorted output has sorted prefixes, so this pruning loses none. First nonzero residue gives the exact exponent.

### 3.3. Verdict and counts

**[PROVED, with finite exceptional certificates below]**
\[
 \operatorname{rad}(M)=P_h,\qquad
 \#\{\text{removed primes}\}=\pi(rh)-\pi(h).
\]
If the cutoff itself is required to be prime, it is the largest prime \(\le h\). The ordinary Coxeter number is invariant under transposition. The dual Coxeter number of \(B_n\) cannot be distinguished by prime supports alone because \(2n\) is composite. On \(C_6\) the prime 11 occurs with exponent 2 and on \(C_8\) the primes 11 and 13 occur with exponents 4 and 2. For the two orientations of \(G_2\) the prime 5 has exponent 2. For both orientations of \(F_4\) the prime 11 has exponent 2. Transposing these latter two matrices reverses the node ordering. In \(G_2\), \(5\nmid |W|=12\). The prime 5 is also absent from the marks \(3,2\) and from the torsion-prime list for \(G_2\) (only 2). Thus Weyl-order primes, bad primes and torsion primes each fail as general rules. For \(B,C\) even the Weyl orders agree while the 2-valuations can differ.

For \(A,B,C,D\) substitute respectively \((n(n+1),n+1),(2n^2,2n),(2n^2,2n),(2n(n-1),2n-2)\) into the difference of prime counts. If \(h\sim cn\), the prime number theorem gives \(\pi(nh)\sim cn^2/(2\log n)\), \(\pi(h)\sim cn/\log n\). The ratio is asymptotic to \(n/2\) and the difference to \(cn^2/(2\log n)\). This asymptotic uses the prime number theorem. The exact counts and support proof do not require it.

## 4. Numerical classification

**[CHECKED]** The last column lists \(v_q(M)\) in increasing prime order starting at 2, with no gaps through \(h\). Thus each row specifies the integer by a prime factorization. The column \(f\) specifies \(R\) by §1. Full decimal values of \(E,R\), signed hashes, divisibility certificates, explicit lifted tuples and valuations are in [verify_stdout.txt](verify_stdout.txt).

| Type | \(m\) | \(h\) | \(f\) | Fixed count | Mixed count | Removed | Mixed exponents |
|---|---:|---:|---:|---:|---:|---:|---|
| A1 | 2 | 2 | 2 | 1 | 1 | 0 | 3 |
| A2 | 6 | 3 | 1 | 3 | 2 | 1 | 3, 2 |
| A3 | 12 | 4 | 2 | 5 | 2 | 3 | 9, 2 |
| A4 | 20 | 5 | 1 | 8 | 3 | 5 | 12, 4, 2 |
| A5 | 30 | 6 | 2 | 10 | 3 | 7 | 22, 9, 2 |
| A6 | 42 | 7 | 1 | 13 | 4 | 9 | 28, 11, 4, 2 |
| A7 | 56 | 8 | 2 | 16 | 4 | 12 | 42, 16, 6, 2 |
| A8 | 72 | 9 | 1 | 20 | 4 | 16 | 51, 23, 8, 4 |
| A9 | 90 | 10 | 2 | 24 | 4 | 20 | 69, 28, 12, 6 |
| A10 | 110 | 11 | 1 | 29 | 5 | 24 | 82, 36, 14, 8, 2 |
| A11 | 132 | 12 | 2 | 32 | 5 | 27 | 103, 46, 18, 10, 2 |
| A12 | 156 | 13 | 1 | 36 | 6 | 30 | 120, 54, 22, 12, 4, 2 |
| B2 | 8 | 4 | 4 | 4 | 2 | 2 | 9, 2 |
| B3 | 18 | 6 | 1 | 7 | 3 | 4 | 13, 4, 2 |
| B4 | 32 | 8 | 1 | 11 | 4 | 7 | 25, 9, 4, 2 |
| B5 | 50 | 10 | 2 | 15 | 4 | 11 | 40, 16, 6, 4 |
| B6 | 72 | 12 | 4 | 20 | 5 | 15 | 59, 25, 10, 6, 2 |
| B7 | 98 | 14 | 1 | 25 | 6 | 19 | 81, 35, 14, 8, 4, 2 |
| B8 | 128 | 16 | 1 | 31 | 6 | 25 | 108, 47, 20, 12, 6, 4 |
| B9 | 162 | 18 | 2 | 37 | 7 | 30 | 137, 60, 26, 16, 8, 6, 2 |
| B10 | 200 | 20 | 4 | 46 | 8 | 38 | 172, 76, 33, 20, 10, 8, 4, 2 |
| C2 | 8 | 4 | 4 | 4 | 2 | 2 | 9, 2 |
| C3 | 18 | 6 | 8 | 7 | 3 | 4 | 19, 4, 2 |
| C4 | 32 | 8 | 16 | 11 | 4 | 7 | 32, 9, 4, 2 |
| C5 | 50 | 10 | 32 | 15 | 4 | 11 | 49, 16, 6, 4 |
| C6 | 72 | 12 | 64 | 20 | 5 | 15 | 70, 25, 10, 6, 2 |
| C7 | 98 | 14 | 128 | 25 | 6 | 19 | 95, 35, 14, 8, 4, 2 |
| C8 | 128 | 16 | 256 | 31 | 6 | 25 | 123, 47, 20, 12, 6, 4 |
| C9 | 162 | 18 | 512 | 37 | 7 | 30 | 155, 60, 26, 16, 8, 6, 2 |
| C10 | 200 | 20 | 1024 | 46 | 8 | 38 | 192, 76, 33, 20, 10, 8, 4, 2 |
| D4 | 24 | 6 | 1 | 9 | 3 | 6 | 20, 6, 2 |
| D5 | 40 | 8 | 1 | 12 | 4 | 8 | 32, 11, 4, 2 |
| D6 | 60 | 10 | 4 | 17 | 4 | 13 | 50, 19, 8, 4 |
| D7 | 84 | 12 | 2 | 23 | 5 | 18 | 70, 29, 12, 6, 2 |
| D8 | 112 | 14 | 1 | 29 | 6 | 23 | 96, 39, 16, 10, 4, 2 |
| D9 | 144 | 16 | 1 | 34 | 6 | 28 | 123, 52, 22, 14, 6, 4 |
| D10 | 180 | 18 | 4 | 41 | 7 | 34 | 157, 67, 29, 18, 8, 6, 2 |
| G2 | 12 | 6 | 1 | 5 | 3 | 2 | 9, 3, 2 |
| F4 | 48 | 12 | 1 | 15 | 5 | 10 | 38, 16, 8, 4, 2 |
| E6 | 72 | 12 | 1 | 20 | 5 | 15 | 56, 27, 10, 6, 2 |
| E7 | 126 | 18 | 8 | 30 | 7 | 23 | 109, 47, 20, 12, 6, 4, 2 |
| E8 | 240 | 30 | 1 | 52 | 10 | 42 | 212–213, 99, 45, 28, 16, 12, 8, 6, 4, 2 |

The removal totals for \(A,B,C,D\) are 154, 151, 151, 130. For \(G_2\) the full expansion recovers \(M=345600\). For \(F_4\) it recovers \(M=1342818994461121865318400000000\). In both cases the verifier uses the fundamental basis (index one) and expands every factor twice. The total of the ordinary coefficients must be \(H^2\). It repeats the computation on the transposed Cartan matrix.

## 5. Exceptional proof certificates

**[PROVED reduction, CHECKED arithmetic]** Each tuple below specifies how many copies of each named axis to take. Add \(E(2\rho^\vee)\) to each axis for the regular dominant version. The certificate in the transcript gives the simple pairings of each axis before the shift. Within each embedded positive system use the indecomposable roots in generator order. A different ordering of the simple roots only permutes the coordinates.

### 5.1. Frames for the three E types

Start in eight Euclidean coordinates. The script stores twice each root and twice each axis.

* For \(E_8\) use \(\pm e_i\pm e_j\), \(i<j\), and half-sign vectors of odd minus parity. The choice of odd parity is one coordinate sign change of the even model. Take the lex-positive half. The main axes are \(2e_i\), of index 256. For the binary prime use \(y_i=e_i-\mathbf1/2\), of index 3. The Gram matrix of the latter has diagonal 2 and other entries 1.
* For \(E_7\) take the even model perpendicular to \(\mathbf1\), with roots \(e_i-e_j\) and half-sign vectors with four minus signs. Write \(w_i=e_i-e_8\) for \(1\le i\le7\). The main axes \(y_i=w_i-\tfrac12\sum w_j\) have index 5. Use the \(w_i\) themselves at 5, of index 2. The Gram matrix of the main axes has diagonal 8 and other entries 7.
* For \(E_6\) impose additionally that the first six coordinates sum to zero. Use \(e_i-e_6\) for \(1\le i\le5\), and \((1,1,1,1,1,-5,1,-1)/2\). This is a basis.

For each system the program recovers its simple roots as the indecomposable positive roots. It verifies equality with their Cartan reflection closure, the determinant, lattice membership by integral Cramer coordinates, and the index by the determinant of pairings divided by the Cartan determinant. The rank, root count, simple bonds and connected exceptional diagram identify the type.

**Small explicit prime cover.** For \(E_6\) use both \((14,14,14,14,14,2)\) and \((12,12,12,12,12,12)\) along with the other listed polar entries in the transcript. For \(E_7\) try \((18,\ldots,18)\) and for \(E_8\) try \((30,\ldots,30)\). The exact program greedily selects from the full finite certificate list. It records a nonzero residue for every prime in the required intervals, including any prime dividing a frame index. The checks use ordinary integers before reduction. In the two smaller exceptional types the analogous list comes directly from the full expansion. Above \(m\) the source alone suffices. Together with \(h!\mid M\) this finishes the exceptional support proof.

### 5.2. Recovering the alternating product

For a frame \(Y=(y_i)\) write \(D_Y(x)=D(\sum x_i y_i)\), and \(d_a=[x^a]D_Y\). The denominator identity proved in §2 with roots and coroots exchanged gives
\[
 a!\,d_a=\sum_{w\in W}\det(w)\prod_i\langle w\rho,y_i\rangle^{a_i},
 \qquad |a|=N .
\]
Indeed the degree-\(N\) term in \(e^\rho\prod_{\alpha>0}(1-e^{-\alpha})\) is the product of the root linear forms. This identity is also a finite valuation formula for any exceptional type. With a lattice basis \(Y\), use
\[
 v_q(M)=\min_{|t|=2N}\left\{\sum_i a_q(t_i)+
    v_q\!\left(\sum_{a+b=t}d_a d_b\right)\right\}.
\]
A local frame of index prime to \(q\) is enough.

To compute the sums, sort in \(S_5,S_7,W(D_8)\) respectively. Reflection followed by canonical sorting tracks a sign. Enumerating from \(4\rho\) visits 432, 576 and 135 canonical states respectively. All root reflections are used, so paths project to paths in the quotient after conjugation. Regularity ensures there is no stabilizer ambiguity. These counts multiplied by the subgroup orders give the Weyl orders. The sum over permutations is a determinant of powers. For \(E_6\) the last power is separate. For \(E_7\), negating and reversing seven sorted coordinates contributes \((-1)^{63+21}=1\). For \(E_8\), summing the 128 even sign changes gives zero unless the exponents all have the same parity, when it gives 128 times the original term. Sorting absolute values leaves the sign of the product on the first coordinate. Vanishing coordinates cause no problem with the convention \(0^0=1\).

The program enumerates strictly increasing exponents on the permuted coordinates. Repeated exponents vanish by alternation. The cutoff 78 is automatic at degrees 36 and 63. For \(E_8\), at most \(14+64=78\) positive factors see a given \(2e_i\). The resulting numbers of nonzero sorted coefficients are 2,476, 8,033 and 5,120.

For the \(E_7\) basis change substitute \(x_i\mapsto x_i-\sum_j x_j/5\). For the \(E_8\) binary frame first divide the main polynomial by \(2^{120}\), then substitute \(x_i\mapsto x_i-\sum_j x_j/2\). For the latter calculation the code removes \(2^{56}\) initially and \(2^{156}\) at the end, since the Taylor substitution also clears \(2^{92}\). Compute the Taylor layers by applying \(\sum_i\partial_i\) and dividing by the layer number. Evaluate by Horner multiplication by the negative coordinate sum with the denominator cleared. Translation preserves alternation, so a layer whose degree is less than \({r\choose 2}\) vanishes. This explains the depths 42 and 92. A unit increment or decrement that creates equal exponents contributes zero. Other unit changes preserve strict order. The \(E_8\) binary frame has 930,912 possible sorted exponent vectors including zeros of the coefficient, and every nonzero exponent is at most 57 on a single axis. The code checks the needed bound \(<64\) for every nonzero term.

### 5.3. Lower and upper certificates for valuations

Put \(U_a=d_a a!\). An ordered pair \(a,b\) contributes
\[
 U_aU_b \prod_i {a_i+b_i\choose a_i}
\]
to the polar entry at \(t=a+b\). The gcd of the \(U_a\)'s therefore gives a squared divisor. All pair terms can be grouped under simultaneous permutation within the equal coordinates of \(t\) on the alternating axes. This action is free because \(a\) has distinct entries there and the two signs cancel. Multiply by the stabilizer order \(u(t)\) on those axes. If a value of odd size occurs an odd number of times among these coordinates, interchanging the factors has no fixed orbit. A fixed orbit would pair distinct complementary exponents in that block, impossible with odd cardinality. This gives another factor 2 in that case.

The function orbit_lower enumerates the pairs potentially visible modulo \(q^{b+1}\) where \(b\) is the tested upper limit on a term valuation. For each base-\(q\) digit column, if two digit sums on the permuted axes and the incoming carry count total \(s\), at least \(\max(0,\lceil(s-r'(q-1))/q\rceil)\) carries go out, with \(r'\) the number of these axes. Each carry costs one in the binomial valuation, by the factorial formula. The nonpermuted axis is charged directly. The recursion then assigns the relative permutation, charging exact binomial costs and new multiplicities. It sums signed ordinary products, multiplies by the output factorial and stabilizer and tests divisibility. Omitted terms are individually zero at the tested precision after grouping. This proves the additional lower bounds at \((E_6,2),(E_6,3),(E_7,3),(E_8,3),(E_8,5)\) of 56, 27, 47, 99, 45 respectively.

For upper certificates, target fixes the desired output exponents, enumerates just one ordering of the first exponent vector on each equal block and looks up the complementary vector. Both permutation signs and the full multiplicity factorial are included. For example \((7,7,17,17,26,26,26)\) attains 47 at 3 in \(E_7\). The \(E_8\) vectors \((8,24,26,26,26,26,52,52)\) and \((24,24,24,24,24,24,48,48)\) attain 99 at 3 and 45 at 5. The minimum across the displayed witnesses matches all the odd lower bounds. Each is an integer substitution on the allowed lattice.

### 5.4. Reproducible binary elimination

**[PROVED method]** Here the whole frame is alternating, and its index is odd. Use \(\sigma(t)\) for the sum of the binary digit counts of its entries and \(H_j(t)\) for the count of ones in bit position \(j\). The valuation of \(t!\) is \(|t|-\sigma(t)\).

1. To test all valuations through \(b\), record the values \(v_2(U_a)\) and digit columns of each sorted input. The least valuations are 50 for \(E_7\) and 103 for \(E_8\). Discard an input only when even pairing it with a minimum exceeds \(b\). If a pair of columns and an incoming carry count total \(s\), enumerate all outgoing counts \(c\) with \(0\le s-2c\le r\) and \(0\le c\le\lfloor s/2\rfloor\). Charge \(c\) and emit \(s-2c\) ones. The final extra column records the last carries. Split equal binary prefixes into zeros followed by ones, from high to low. This generates every sorted output of those digit counts. Charge \(v_2(u(t))\) and the swap factor of §5.3. The survivors form a superset of possible nonzero entries.
2. Suppose the minimum valuation is \(k\le b\). Divide **the whole multilinear tensor** by \(2^k\) and reduce modulo 2. It is Weyl invariant because \(F\) is invariant. The odd-index frame permits this calculation over the localization at 2. Choose a nonzero entry of *least* \(\sigma(t)\). In the reflection of an input, copies indexed by each set bit move as one group. This follows from \((X+Y)^{2^j}=X^{2^j}+Y^{2^j}\) modulo 2, or the identical multinomial parity calculation in the slots. A collision of two equal bits lowers \(\sigma\) and vanishes by minimality. All remaining terms preserve every \(H_j\).
3. In frame coordinates the checked root reflections reduce to the following operation modulo 2. Choose a block \(I\) of size 3 in \(E_7\), or size 1 or 5 in \(E_8\). Keep its axes fixed and add the sum of its axes to every outside axis. The script verifies a root with coroot coordinates supported on the block and root pairings supported on its complement, each reduced modulo 2. Permutation gives every such block. In a given bit column, two or more moves to distinct vacant positions cancel by swapping two destinations. Thus retain only no move or one move from an occupied outside position to a vacant inside position. Multiply these choices across the columns. Equating the result to the original component gives a homogeneous binary equation within this one digit pattern. Terms outside the candidate set are zero. The algorithm may omit any number of equations. Every row it does use is necessary.
4. Eliminate by xor on integer bit sets, using the highest set bit as pivot. For every free coordinate compute the signed convolution modulo \(2^{b+1}\) directly. Within equal output blocks assign the first exponents in increasing order. Distinct complementary exponents are stored as a bit set, and inversion parity is counted on insertion. For different input groups the reversed pairing has equal sum, hence the factor two. The carry budget is used only for pruning. The result omits the odd units of the output and multiplicity factorials, which has no effect on the zero test. If every free coordinate is zero there can be no nonzero entry of least digit count, contradicting the supposition. This argument needs no assumption of exactness of a truncated sum beyond its tested modulus.

**[CHECKED]** At \(b=108\) for \(E_7\), 26,969 candidates in 66 patterns give rank 26,629 and 340 direct zero tests. The tuple \((1,7,15,15,26,31,31)\) has valuation 109, so equality holds. At \(b=210\) for \(E_8\), 10,080 candidates in 67 patterns give rank 10,059 and 21 direct zero tests. The binary-frame tuple \((23,31,31,31,31,31,31,31)\) has valuation 213. These are the bounds in the baseline R4 transcript.

**[SUPPLEMENTARY EXACT CHECK]** Raising the tested limit to 211 for \(E_8\) gives 75,303 candidates in 148 digit patterns. Eliminating 75,074 pivots leaves 229 free coordinates. All 229 vanish modulo \(2^{212}\). The [extended audit](E8_BINARY_AUDIT.txt) records per-pattern ranks and each free-coordinate calculation. I ran this extension in separate batches. It is outside the baseline three-run receipt. The extra audit uses the same signed contraction and two safe input cuts specific to these 229 coordinates. Every cost from the block stabilizer and swap together is at least one, so \(v_2(U_a)\le 211-103-1=107\) is necessary. The largest budget for the ordinary product after the factorials is five bits, so discarding \(v_2(d_a)>7\) is also safe. The sorted candidate sets and ranks are independent of these contraction cuts. Different tie choices between equal-size input groups can change visited matching counts.

**[STATUS]** Every requested numerical generator is resolved except for one factor of 2 in the mixed \(E_8\) integer. Let
\[
 L_8=2^{212}3^{99}5^{45}7^{28}11^{16}13^{12}17^8 19^6 23^4 29^2.
\]
The certificates give \(M_{E_8}\in\{L_8,2L_8\}\). Both possibilities have the same support. The next formula specifies the remaining bit exactly, but its numerical evaluation is incomplete.

### 5.5. Finite formula for the final binary test

Use the \(E_8\) binary frame of §5.1. Let \(S_b\) be the sorted candidate set in §5.4 and \(B_b\) the nonpivot subset given by the stated elimination, including all its digit patterns. For \(t\in B_b\) define
\[
 J_b(t)=\left[\;2^{b+1}\mid t!\sum_{a+c=t} d_a d_c\;\right],\qquad
 \epsilon_b=\prod_{t\in B_b} J_b(t).
\]
This is a finite expression in the roots, signed determinants and integer arithmetic. The least-digit argument proves \(\epsilon_b=1\) iff \(2^{b+1}\mid M\). In particular the exact remaining decision reduces to \(v_2(M_{E_8})=212+\epsilon_{212}\). At this limit the preliminary filter gives 397,285 sorted candidate entries across 267 digit patterns. A valuation of a truncated sum beyond the modulus used to form it cannot decide this bit. The extended branch of the verifier contains the full finite test. Its cost is much higher than the baseline.

## 6. Reproduction, limits and novelty

**[REPRODUCED]** Run ./verify.sh in this directory. It sets CUDA_VISIBLE_DEVICES to the empty string, checks the Python AST and runs the three isolated configurations at reduced CPU scheduling priority. The output files are replaced only after all exit codes and both byte comparisons succeed. See [receipt](verify_receipt.txt) and [stdout](verify_stdout.txt). Python 3.14.8 returned exit code 0 under each of -I -B, -I -O -B and -I -B -W error. Both cmp calls passed on 93,089 bytes. The SHA-256 digest of each stream is 23616eaa575ddddc330932054c5ec2af65e92774e26c3b45cccbce639c2af139. No Lean or Lake process was started. The [pure Init blueprint](LEAN_PROOF_BLUEPRINT.md) is uncompiled.

The baseline prints a lower and upper exponent separately, even when they coincide. The extended setting DOOR21_REFINE=1 requests both higher binary tests in the Python verifier. The [manifest](SHA256SUMS) covers the delivered files other than itself. The pre-existing workspace execution log is external to the deliverable.

| Law 4 level | Claim and boundary |
|---|---|
| N0 · established input | Classical root lists, Weyl actions and denominator identity, orbit stabilizers, Vandermonde, factorial valuations, multilinearity, the prime number theorem, Liu's rational scalar, Door 17's mixed definition and its exceptional support and two smallest exact gcds. |
| N1 · local proof and computation | The all-rank balanced tuple, finite signed valuation formula with its lattice correction, repeated-class orbit argument, the requested tables and explicit witnesses, and the larger exceptional valuation certificates. This level concerns progress relative to Door 17. |
| N2 · independent priority | None claimed. No exhaustive priority search, new Langlands result, integral Satake equivalence, universal torsion obstruction outside this scalar, or compiled Lean theorem is asserted. |

The report's proof applies to the indicated simple simply connected root datum. Other isogeny lattices can change exponents. All ideal operations take place on the signed Cartan scalars. A gcd need not be attained by a single dominant tuple.
