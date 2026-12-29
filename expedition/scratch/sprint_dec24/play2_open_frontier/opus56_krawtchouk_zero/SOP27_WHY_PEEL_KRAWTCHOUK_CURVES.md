# Krawtchouk zeros by fixed offset · SOP-27
**Results.** All parity branches factor through \(m=20\). The only ordered \(m=7\) zeros are \((2,47,21)\) and \((3,14,5)\). The observed chains are Pell families. The \(m=9,\ldots,20\) and \(A=8\) searches found no counterexample within the bounds below. [MO 515696](https://mathoverflow.net/questions/515696/if-2f-1-k-a-ab2-0-for-integers-a-b-k-must-min-a-ab-2k-le8) · [FC #12691](https://github.com/google-deepmind/formal-conjectures/pull/12691).

## Exact reduction and irreducible factors over \(\mathbb Q[A,B]\)

Put \(N=A+B,\ m=N-2k\ge0,\ p=A\bmod2\). For \(m\ge p\), write \(m-p=2q+r,\ r\in\{0,1\}\), \(A=2a+p,\ B=2b+r\), so \(k=a+b-q\). With \(T^{\underline j}=T(T-1)\cdots(T-j+1)\), define
$$F_{m,p}=2^q\sum_{j=0}^q(-1)^j\binom m{p+2j}\,a^{\underline j}\,b^{\underline{q-j}},\qquad a=(A-p)/2,\quad b=(B-r)/2.$$
Termwise binomial duality gives \(\binom NA\,\mathrm{coeff}(A,B,k)=\binom Nk R_{A,m}(k)\) by counting two subsets of sizes \(A,k\) by intersection size. Expand \((1-z^2)^k(1+z)^m\) and reindex \(i=a-j\) to get \(R_{A,m}(k)=(-1)^ak!F_{m,p}/(2^qa!b!)\). Thus the coefficient vanishes exactly on the applicable parity branch. For \(m=0,p=1\) the entire branch vanishes by the even generating function.
Swapping \(A,B\) multiplies the coefficient by \((-1)^k\) and permutes the parity branches. The parity condition matters even for a symmetric equation formed by taking the union of branches. At \(m>0\) the diagonal \(D=A-B\) is outside \(A\le k\), which is equivalent to \(B-A\ge m\). After dropping \(D\), the product of the branches gives a symmetric envelope up to a rational unit.
In the table \(F=F_{m,p}\), \(G=F_{m,p}/D\), \(S=A+B,\ d=B-A\), and \(C_5^\tau(A,B)=C_5(B,A)\). Entries give factors up to nonzero rational scalars. Each \([e,g,\ell]\) gives degree, geometric genus, and a prime certifying smoothness. All multiplicities are one.
Define \(C_4=(S+1)^2-2d^2-1\), \(C_5=5A^2-10AB+B^2-4B+3\), \(C_6=3(S+1)^2-4d^2-11\), \(C'_6=(S+1)^2-4d^2-9\), \(C_8=(S+1)^2-2d^2-17\).

| \(m\) | \(p=0\) | \(p=1\) |
|---:|:---|:---|
| 0 | \(1\) | \(0\) |
| 1 | \(1\) | \(1\) |
| 2 | \(D[1,0,11]\) | \(1\) |
| 3 | \((B-3A-1)[1,0,11]\) | \((A-3B-1)[1,0,11]\) |
| 4 | \(C_4[2,0,11]\) | \(D[1,0,11]\) |
| 5 | \(C_5[2,0,11]\) | \(C_5^\tau[2,0,11]\) |
| 6 | \(D[1,0,11]\,C_6[2,0,13]\) | \(C'_6[2,0,11]\) |
| 7 | \(F[3,1,11]\) | \(F[3,1,11]\) |
| 8 | \(F[4,3,11]\) | \(D[1,0,11]\,C_8[2,0,11]\) |
| 9 | \(F[4,3,11]\) | \(F[4,3,11]\) |
| 10 | \(D[1,0,11]\,G[4,3,11]\) | \(F[4,3,11]\) |
| 11 | \(F[5,6,13]\) | \(F[5,6,13]\) |
| 12 | \(F[6,10,11]\) | \(D[1,0,11]\,G[4,3,11]\) |
| 13 | \(F[6,10,11]\) | \(F[6,10,11]\) |
| 14 | \(D[1,0,11]\,G[6,10,11]\) | \(F[6,10,13]\) |
| 15 | \(F[7,15,13]\) | \(F[7,15,13]\) |
| 16 | \(F[8,21,17]\) | \(D[1,0,11]\,G[6,10,13]\) |
| 17 | \(F[8,21,13]\) | \(F[8,21,13]\) |
| 18 | \(D[1,0,11]\,G[8,21,11]\) | \(F[8,21,17]\) |
| 19 | \(F[9,28,17]\) | \(F[9,28,17]\) |
| 20 | \(F[10,36,19]\) | \(D[1,0,11]\,G[8,21,11]\) |

For each factor \(f\), the affine ideal \((f,f_A,f_B)\) has Gröbner basis \([1]\) modulo the listed prime. Its top form \(h(A,B)\) has \(h(1,0)\ne0\) and \(h(A,1)\) squarefree there. The smooth projective reduction implies smoothness in characteristic zero. Bézout gives geometric irreducibility, hence genus \((e-1)(e-2)/2\). [Exact checker](work/curve_factor.py).

## Why the chains advance

- \(m=3\) gives \((A,3A+1,2A-1)\) for even \(A\ge2\). The swapped line has \(B<A\) on the odd branch in the nonnegative quadrant.
- \(m=4,6,8\) on \(C_4,C_6,C_8\) use the second quadratic root and then swap. With \((t,u)=(6,2),(14,6),(6,2)\), respectively, \((X_j,X_{j+1})\mapsto(X_{j+1},tX_{j+1}+u-X_j)\). For \(\lambda=(t+\sqrt{t^2-4})/2,\ Y_i=X_i+1/2\), the closed form is \(X_j=((Y_1-\lambda^{-1}Y_0)\lambda^j+(\lambda Y_0-Y_1)\lambda^{-j})/(\lambda-\lambda^{-1})-1/2\).
- Seeds \((14,84)\), \((34,480),(62,870)\), and \((19,113),(31,183)\) stay in their required parities and have increasing gaps above \(m\). The next triples are \((84,492,286)\), \((480,6692,3583),(870,12124,6494)\), and \((113,661,383),(183,1069,622)\), respectively. All were verified by the original sum. The \(m=6\) odd conic gives \((S+1-2d)(S+1+2d)=9\). For nonnegative \(A,B\) the factor pairs give only \(S=2,4\), which rules out \(k\ge A\). The \(m=8\) even branch is a genus-three quartic.
- \(m=5\) alternates parity. From consecutive \((O,E)\) with \(O\) odd and \(E\) even, the two Vieta steps give \(O'=10E+4-O,\ E'=2O'-E\). For \(U=2E+1,\ X=5E+2-O\), \(C_5(E,O)=0\) is \(X^2-5U^2=-4\). Thus \(X_j+U_j\sqrt5=(X_0+U_0\sqrt5)(9+4\sqrt5)^j\), \(E_j=(U_j-1)/2,\ O_j=5E_j+2-X_j\). The seeds \((23,44),(61,116)\) give first new odd values \(421,1103\). Both alternating sequences increase, preserve parity and give \(k=(A+B-5)/2\ge A\).
- The small-offset reduction and Pell families appear in the literature. The \((A,B)\) recurrences show directly why the adjacent observed pairs share a coordinate. [Habsieger–Stanton, §2](https://www-users.cse.umn.edu/~stant001/PAPERS/krhab.pdf) · [Krasikov–Litsyn, §3](https://www.sciencedirect.com/science/article/pii/S0097316596900382).

## Nonvanishing and remaining integral-point problems

- \(m=1\) has unit branches. \(m=2\) has only the even diagonal \(k=A-1\).
- \(m=7\) suffices on the even-\(A\) branch and its swap. Set \(x=2A+1,\ y=2B+1\). Its equation is \(H(y,x)=32(7x-3y)\), where \(H(Y,X)=Y^3-21Y^2X+35YX^2-7X^3\). Write \((x,y)=g(X,Y)\), with \(g>0,\ \gcd(X,Y)=1\), and \(t=3Y-7X,\ s=2X-Y\). The change is unimodular and \(H(Y,X)\equiv728s^3\pmod t\). Since \(g^2H(Y,X)=-32t\) and \(\gcd(s,t)=1\), the nonzero Thue value divides \(32\cdot728=23296\).
- The checker uses unconditional PARI/GP 2.19.1 `thueinit(z^3-21*z^2+35*z-7,1)` and `thue` at each positive divisor of \(23296\). Negating both variables supplies the negative values. It restores \(g\) by the exact square test and applies parity, swap and \(B-A\ge7\). This yields exactly the two ordered triples above, both verified by the original sum. [PARI/GP Thue specification](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.17.1/users.pdf#page=272).
- \(m=9,\ldots,20\) has six diagonal factors, with \(B-A<m\) on each. Every other factor has genus at least three. No zeros for \(9\le A\le10{,}000\) and **all** \(k\ge A\) in these twelve offsets. This bound leaves larger \(A\) open.
- \(A=8\) has one absolutely irreducible component. With \(V=m^2,\ N=2k+m\), the exact polynomial \(8!R_{8,m}(k)\) is
$$Q(N,V)=V^4+(112-28N)V^3+(210N^2-1540N+2464)V^2+(-420N^3+4200N^2-11872N+8448)V+105N(N-2)(N-4)(N-6).$$
- The quartic \(Q=0\) is smooth modulo \(13\) and has genus three. Adding \(m^2=V\) branches at the four simple zeros and four simple poles of \(V\). Riemann–Hurwitz gives genus nine for the normalization in \((m,k)\). No zero for \(9\le m\le10{,}000{,}000\) and **all** \(k\ge8\). The larger-\(m\) integral points remain unresolved, so lowering the conjecture's \(A\)-side bound to \(8\) is unproved. [Degree-eight modular prior work](https://scitecresearch.com/journals/index.php/jprm/article/download/1001/697/#page=3).
- The searches first sieve parameter residues modulo small integers. Surviving specializations use exact root isolation and a Cauchy bound, or for \(A=8\) four disjoint sign-change brackets that exhaust the roots of the quartic. The checker verifies any candidate with the direct coefficient sum.

## False-bedrock sieve and Lean plan

- **T1 · Prototype and tooling.** Opus's single-root Descartes shortcut can drop an open root when an endpoint is also a root. On \([0,14]\), \(x(x-13)\) returns only \(0\) there. The checker bisects every surviving open interval and tests endpoints. Treat the original search's completeness as pending a repaired replay.
- **T2 · Representation.** Use the binomial normalization and parity-specific falling-factorial coordinates in place of raw coefficient interpolation. The repeated \(A_{j+1}=B_j\) is a Vieta root exchange on the conics. The projective genus certificates survive the coordinate change.
- **T3 · Duality and quotient.** Swap subset sizes to expose \(R_{A,m}\), and swap \(A,B\) with its parity change. On the \(A=8\) slice \(V=m^2\) lowers the genus from nine to three, and integer points downstairs must still pass the square and \(N-m=2k\) conditions.
- **T4 · Certificates and open boundaries.** Zero equivalence, smooth factors, Pell orbits and the certified \(m=7\) Thue solve support their stated claims. `FALSE_BEDROCK_SUSPECT` marks a global conclusion from finite scans. The \(m=8\) families settle sharpness on the offset side.
- Before shipping to `Foundation-0/math0`, add `choose_mul_coeff_dual`, `coeff_swap`, `coeff_reflect`, and `coeff_eq_scaled_offset` using cleared factorial factors. Derive `coeff_midpoint_eq_zero_iff`, the \(m=1,2\) exclusions, and the \(m=3,4,5,6,8\) recurrence families by integer identities and induction. Add Lucas and state bounded slice results with explicit bounds. Formalize the \(m=7\) reduction first and require independently checkable Thue completeness before a Lean nonvanishing theorem. Rerun `lake build --wfail`, `leanchecker --fresh` and the axiom audit.
