# Algebraic orders in a residue tensor-core engine

Exact integer certificate for Gaussian, Eisenstein, Lipschitz, Hurwitz, Clifford, and cyclotomic orders reduced onto real GEMM channels. The executable is `algebraic_orders_rns_engine.py`. It uses only the Python standard library, raises on failure instead of using assertions, and prints a deterministic certificate.

Upstream contract. The Gaussian schedule reproduces `residue_product.choose_moduli` at the published 180-bit point: redundant need \(2^{189}+2^{169}\), 20 split moduli and 6 inert moduli, **58** channels against **100** naive four-real channels and **75** Karatsuba channels. The ratio is \(100/58 = 50/29\), whose milli-truncation is **1724**. Quaternion, Hurwitz, and Clifford blocks are the same Wedderburn image \(M_2(\mathbb{F}_p)\) or \(M_8(\mathbb{F}_p)\), reduced modulo \(p\) before any signed 32-bit lane is packed. That is the tensor-core primitive aimed at `kernels` `#123` / `#126` and at the `HoloSphere` \(SU(2)\) block.

## 1. Gaussian integers

A modulus carries a root of \(-1\) exactly when its prime factors congruent to \(3 \pmod 4\) are absent and the factor \(2\) occurs at most once. On \(1,\ldots,256\) this predicate matches a direct search. That root predicate is not the splitting law. \(\mathbb{Z}[i]/(m)\cong (\mathbb{Z}/m\mathbb{Z})^2\) only when \(m\) is odd and every prime factor satisfies \(p\equiv 1\pmod 4\). The engine records the second predicate as `is_gaussian_split`. Nineteen even moduli through 256 have a root \(s\) and fail the split predicate: \(2,10,26,34,50,58,74,82,106,122,130,146,170,178,194,202,218,226,250\). For each of them \(\gcd(2s,m)=2\), so the inverse formulas, which divide by \(2s\), have no solution, and \(2^{-1}\) does not exist. Those 19 moduli are ramified. The classical pools stay the coprime descending tables of `residue_product.py`: 40 real moduli, 22 odd split moduli, 18 inert moduli, all at most 256. None of the 19 ramified moduli enters the split pool.

| bits | channels | naive \(4\times\) | Karatsuba \(3\times\) | split | inert | ratio |
|---:|---:|---:|---:|---:|---:|---|
| 64 | 20 | 40 | 30 | 10 | 0 | \(2/1\) |
| 90 | 28 | 52 | — | 11 | 2 | \(13/7\) |
| 128 | 39 | 72 | 54 | 18 | 1 | \(24/13\) |
| 180 | 58 | 100 | 75 | 20 | 6 | \(50/29\) |
| 188 | 61 | 104 | — | 20 | 7 | \(104/61\) |
| 204 | 68 | 112 | — | 19 | 10 | \(28/17\) |
| 220 | 74 | 124 | — | 19 | 12 | \(62/37\) |
| 256 | 89 | 144 | 108 | 19 | 17 | \(144/89\) |

The production column `90 / 128 / 180 / 204` is `28 / 39 / 58 / 68`. The coprime split pool inside 255 is already the full descending set of 22 moduli, so there is no further Gaussian repacking inside the INT8 ceiling. The certificate prints `gaussian_repack_beats_180=0`. A prime-only unpacking of the 180-bit budget costs 61 channels, which is worse than 58. The 384-bit need is not covered by any product of the classical moduli at most 256 (`int8_384_covered=0`). Split channel cost is 2. Inert channel cost is 3. Schoolbook cost on a real modulus, counted four times, is the naive column.

Log-capacity is the half-up sum of \(\log_2\), reported in hundredths of a bit. The 22 split moduli sum to `15208` (152.08 bits), the 18 inert moduli to `13674` (136.74 bits), and the 40 real moduli to `29186` (291.86 bits).

Odd primes through 251 are 53. With \(p=2\) the curve has 54 rows: 24 split (\(p\equiv 1\pmod 4\), 2 channels), 29 inert (\(p\equiv 3\pmod 4\), 3 channels), and one ramified prime (\(p=2\), 4 channels, no diagonalization). Checksum `13524479522878799683`. Inside this prime pool the 180-bit plan costs 61 channels. The same prime pool does not cover 384 bits.

The split map, for \(s^2\equiv -1\), is
\[
a+bi\mapsto (a+bs,\ a-bs),\qquad
a=(u+v)\,2^{-1},\qquad
b=(u-v)\,2^{-1}\,s^{-1}.
\]
It is a two-sided ring isomorphism on every prime \(p\equiv 1\pmod 4\), \(p\le 251\). Karatsuba matches schoolbook on every odd prime. The product \((2^{100}-7i)(-5+9i)\) reconstructs with 0 bit error by centered CRT (22 primes).

## 2. Lipschitz order and the Hurwitz maximal order

For every odd prime there are \(x,y\) with \(x^2+y^2\equiv -1\), and \(2^{-1}=(p+1)/2\). The Lipschitz order maps by
\begin{align*}
m_{00}&=q_0+q_1 x+q_3 y, &
m_{01}&=q_1 y-q_2-q_3 x,\\
m_{10}&=q_1 y+q_2-q_3 x, &
m_{11}&=q_0-q_1 x-q_3 y.
\end{align*}
The inverse uses only \(2^{-1}\) and the same witness. On all 53 odd primes \(p\le 251\): round trip on both the quaternion basis and the four matrix units, multiplicative homomorphism, and \(\det\varphi(q)\equiv N(q)\). Also \(\varphi(q)\varphi(\bar q)=N(q)\,I\). Noncommutativity is the Hamilton identity \(ij=k\neq -k=ji\).

A quaternion matrix product is one real GEMM on the \(2\times 2\) blocks. For a \(2\times 3\) by \(3\times 1\) product that GEMM performs \(8\cdot 2\cdot 3\cdot 1=48\) multiplications. The Hamilton formula performs 96. The ratio against \(16N^3\) is \(2/1\). The ratio against the 8-multiplication formula is \(1/1\).

The explicit 8-multiplication formula is the order-4 Hadamard factorization. It matches the Hamilton product over \(\mathbb{Z}\) after an exact division by 4. Each of the four diagonal factors is a 4-term signed sum, so a component bound \(M\) becomes an input bound \(4M\) and a product bound \(16M^2\). At component \(250\) and prime \(251\) that sum is \(1000\), which does not fit a byte lane. The matrix image is reduced modulo \(251\) before packing, and every entry fits in a byte. One fused modular GEMM per prime replaces eight widened integer GEMMs.

Signed 32-bit packing is defined only after reduction. \(2^{100}\) has low word \(0\), while \(2^{100}\bmod 251=1\). Packing the unreduced integer drops the product. The engine packs the residue.

Hurwitz elements are integer 4-tuples of uniform parity, representing halves. The product is \(\mathrm{Hamilton}(q,r)/2\), which stays in the order, and the norm \((a^2+b^2+c^2+d^2)/4\) is an integer and multiplicative. The Lipschitz lattice \(\mathbb{Z}^4\) has index \(2\) in this order, the same minimal norm \(1\), and therefore twice the packing density. The Lipschitz covering radius squared is \(1\). The Hurwitz covering radius squared is \(1/2\): each coordinate satisfies
\[
\mathrm{dist}(f,\mathbb{Z})^2+\mathrm{dist}(f,\mathbb{Z}+\tfrac12)^2\le \tfrac14,
\]
so the nearer of the integer point and the all-half-integer point is at squared distance at most \(1/2\), and the hole \((0,0,1/2,1/2)\) meets \(1/2\). The squared-radius ratio is \(2\), which is the square of the \(\sqrt{2}\) gain. For odd \(p\), multiplication by \(2^{-1}\) identifies the two orders, and the same matrix GEMM multiplies Hurwitz elements. The mixed half-integer \(((2^{100}+1),-1,5,-3)\cdot\omega\) reconstructs with 0 bit error.

Cayley transform of the pure quaternion \((1,1,1)\) is \((-1,-1,-1,-1)/2\), an exact unit. Its Gaussian-rational matrix
\[
\begin{pmatrix}a+bi&c+di\\-c+di&a-bi\end{pmatrix}
\]
satisfies \(UU^{\dagger}=I\) over \(\mathbb{Q}(i)\). Modulo \(5,13,17,251\) the scaled matrix has determinant \(1\).

At the prime 2 the two orders do not agree, and modulus 256 stays outside both isomorphisms: \(2^{-1}\) is undefined, and `is_gaussian_split(256)` is false.

The Lipschitz residue ring modulo 2 has 16 elements. The norm is the linear form \(a+b+c+d\). Its kernel has 8 elements, is a two-sided ideal, and its cube is zero, so the nilpotency index is 3. Every odd-weight class equals the class of \(1\), and the quotient is \(\mathbb{F}_2\).

The Hurwitz residue ring modulo 2 also has 16 elements. Write coefficients in the basis \(1,i,j,w\) and pass to doubled coordinates \((2a+d,\ 2b+d,\ 2c+d,\ d)\). The element \(1+i\) is the coefficient vector \((1,1,0,0)\). Its square in doubled coordinates is \((0,4,0,0)=2i\), and \(N(i)=1\), so the principal ideal \((2)\) equals \((1+i)^2\). The ramification index is 2. Modulo 2, the two-sided ideal generated by \(1+i\) is exactly the set of four elements that square to zero: \((0,0,0,0)\), \((1,1,0,0)\), \((1,0,1,0)\), and \((0,1,1,0)\). Every product of two of them is zero, so the nilpotency index is 2. The quotient by this radical is the field of 4 elements. The cosets of \(1\), \(w\), and \(w+1\) satisfy \(w^2=w+1\) and \(w(w+1)=1\). In doubled coordinates the same \(w=(1,1,1,1)\) satisfies \(w^2-w+1=0\), and \(x^2-x+1\) has no root in \(\mathbb{F}_2\); that irreducible polynomial describes the quotient. The certificate line records `mod2_lipschitz order=16 radical=8 nil_index=3 quotient=F2`, `hurwitz_poly=0`, and `hurwitz_mod2 order=16 sq0=4 radical=4 nil_index=2 quotient=F4 generator=1+i ramification_index=2 even_excluded=256`.

## 3. Eisenstein integers

\(\omega^2+\omega+1=0\) and \(N(a+b\omega)=a^2-ab+b^2\), which is multiplicative. Karatsuba uses the three products \(ac\), \(bd\), \((a+b)(c+d)\) and recovers the \(\omega\) coefficient as that cross product minus \(ac\) minus \(2\,bd\).

| class | condition | channels |
|---|---|---:|
| split | \(p\equiv 1\pmod 3\) | 2 |
| inert | \(p\equiv 2\pmod 3\) | 3 |
| ramified | \(p=3\) | 4 |

The prime \(3\) has a double root of \(x^2+x+1\) and \(2\rho+1\equiv 0\). It is left out of the product. For a split prime the map is evaluation at the two roots \(\rho\) and \(\rho^2=-1-\rho\), inverted with \((2\rho+1)^{-1}\). It is a two-sided isomorphism on all 25 primes \(p\le 251\) with \(p\equiv 1\pmod 3\).

The INT8 channel plan is not the prime pool. It is the coprime descending set of odd moduli at most 255, not divisible by 3, on which \(x^2+x+1\) splits (23 moduli), together with a Karatsuba complement drawn from integers at most 256 that stay coprime to that set. A multiple of 3 is never charged the split cost 2. Karatsuba remains an identity modulo every such complement, including a multiple of 3.

| bits | channels | naive \(4\times\) | split | inert | ratio | milli |
|---:|---:|---:|---:|---:|---|---:|
| 90 | 27 | 52 | 12 | 1 | \(52/27\) | 1925 |
| 128 | 38 | 72 | 19 | 0 | \(36/19\) | 1894 |
| 180 | 57 | 100 | 21 | 5 | \(100/57\) | 1754 |
| 204 | 66 | 112 | 21 | 8 | \(56/33\) | 1696 |

At every one of these widths the channel count is strictly below the Gaussian count `28 / 39 / 58 / 68`. The 180-bit point is 57 against the same naive 100. Both the 23 composite split moduli and the 25 split primes \(p\le 251\), \(p\equiv 1\pmod 3\), have log-capacity `16088` (160.88 bits). The Gaussian split capacity is `15208`. The gain is `880` hundredths of a bit (8.80 bits).

The same composite pools at the four classical budgets, set beside the composite Gaussian plan, are the width comparison. The earlier prime-only Eisenstein column is a different pool.

| bits | Eisenstein | Gaussian | Eisenstein split/inert | Gaussian split/inert | product bits |
|---:|---:|---:|---|---|---|
| 64 | 20 | 20 | 10/0 | 10/0 | 78 against 77 |
| 128 | 38 | 39 | 19/0 | 18/1 | 139 against 139 |
| 180 | 57 | 58 | 21/5 | 20/6 | 191 against 190 |
| 256 | 88 | 89 | 20/16 | 19/17 | 266 against 267 |

At 64 bits the channel counts tie and the Eisenstein modulus product is strictly larger (`product_gt=1`). At 128, 180, and 256 bits the Eisenstein plan uses one fewer channel. The three-multiplication Karatsuba formula \((ac-bd)+((a+b)(c+d)-ac-2bd)\omega\) divides by nothing. It matches schoolbook multiplication modulo \(3,9,27,243,255,256\), including the two multiples of 3 that sit in an inert complement, with `errors=0` and `inverse3=0`.

Prime-only plans, primes through 251, are a separate and smaller pool. They are not the INT8 optimum:

| bits | channels | naive \(4\times\) | split | inert | ratio |
|---:|---:|---:|---:|---:|---|
| 64 | 20 | 40 | 10 | 0 | \(2/1\) |
| 128 | 40 | 72 | 17 | 2 | \(9/5\) |
| 180 | 59 | 104 | 22 | 5 | \(104/59\) |
| 256 | 91 | 152 | 23 | 15 | \(152/91\) |

The curve has 54 rows (25 split, 28 inert including \(p=2\), one ramified). Checksum `17557501899763919524`. Beside that table, the prime-only Gaussian budgets are 20, 40, 61, and 93 channels. The prime-only counts tie at 64 and at 128. At 180 and 256 the Eisenstein prime-only plans (59 and 91) are lower than those Gaussian prime-only plans and higher than the composite plans (57 and 88). The hexagonal lattice of \(\mathbb{Z}[\omega]\) has packing density \(2/\sqrt{3}\) times the square lattice of \(\mathbb{Z}[i]\); the squared density ratio is \(4/3\). The GEMM saving is the channel table above, not that density ratio. The product \((2^{100}-5\omega)(-3+7\omega)\) reconstructs with 0 bit error, skipping the ramified prime.

## 4. Clifford algebras

**\(\mathrm{Cl}_{2,0}\).** Generators square to \(+1\) and anticommute. The integer map
\[
a+be_1+ce_2+de_{12}\mapsto
\begin{pmatrix}a+c&b-d\\b+d&a-c\end{pmatrix}
\]
is a ring homomorphism over \(\mathbb{Z}\). The inverse divides by \(2\) only. No witness \(x^2+y^2\equiv -1\) is used. Round trip and homomorphism hold for all 53 odd primes \(p\le 251\) and for the odd composites \(9,15,21,25,35,49,105,255\) (61 moduli). One matrix product costs 8 multiplications against a naive 16.

**\(\mathrm{Cl}_{0,2}\).** This is the Hamilton quaternion algebra. The same Lipschitz matrix, with the Lagrange witness, is an isomorphism on all 53 odd primes.

**\(\mathrm{Cl}_{3,0}\).** For \(p\equiv 1\pmod 4\), \(-1\) is a square and the Pauli representation over \(\mathbb{Z}[i]\) splits into two copies of \(M_2(\mathbb{F}_p)\). Bitmask order is \(1,e_1,e_2,e_{12},e_3,e_{13},e_{23},e_{123}\), with
\begin{align*}
m_{00}&=(a_0+a_3)+(a_{12}+a_{123})i, &
m_{01}&=(a_1-a_{13})+(-a_2+a_{23})i,\\
m_{10}&=(a_1+a_{13})+(a_2+a_{23})i, &
m_{11}&=(a_0-a_3)+(-a_{12}+a_{123})i.
\end{align*}
Each complex entry then splits by the Gaussian root. The inverse uses \(2^{-1}\) and that root. All 24 such primes pass the two-sided round trip and the homomorphism against the geometric product. Two \(2\times 2\) products cost 16 multiplications. The naive pairwise count is \(8^2=64\). The collapse ratio is \(4/1\).

For the 29 primes \(p\equiv 3\pmod 4\), the same complex matrix entries take values in \(\mathbb{F}_{p^2}=\mathbb{F}_p[i]/(i^2+1)\). Multiplication of those entries is three real \(2\times 2\) products, 24 multiplications, with no square root of \(-1\) and no inverse of 3. The ratio against 64 is \(8/3\), and the milli-truncation of \(64/24\) is 2666. The geometric product matches this Karatsuba image on all 29 inert primes and on the 24 split primes. The split primes still use the two-channel Gaussian factorization, which costs 16.

**\(\mathrm{Cl}_{0,6}\).** Six integer \(8\times 8\) generators, built as triple Kronecker products of
\[
I,\ 
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\ 
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\ 
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\]
in the order \((I,I,J),\ (I,J,X),\ (J,I,Z),\ (J,X,X),\ (J,Z,X),\ (X,J,Z)\). Each squares to \(-I\) and distinct generators anticommute. The 64 ordered blade products are a \(\mathbb{Z}\)-basis of \(M_8\) whose change-of-basis determinant is a power of \(2\), hence invertible modulo every odd prime. Geometric product and matrix product agree over \(\mathbb{Z}\). Solving the basis recovers every matrix, so the inverse is two-sided; this is checked on primes \(3,5,7,11,17,19,251\), including a general matrix that did not come from a sparse multivector. An \(8\times 8\) product costs \(8^3=512\) multiplications. The naive pairwise product costs \(64^2=4096\). The ratio is \(8/1\). A 64-component multivector with leading entry \(2^{100}\) reconstructs by CRT with 0 bit error (22 primes).

**\(\mathrm{Cl}_{2,1}\).** Squares are \(+1,+1,-1\). The integer map sends the bitmask basis \(1,e_1,e_2,e_{12},e_3,e_{13},e_{23},e_{123}\) onto a pair of \(2\times 2\) matrices, with
\[
1\mapsto (I,I),\ 
e_1\mapsto (X,X),\ 
e_2\mapsto (Z,Z),\ 
e_3\mapsto (J,-J),
\]
and the higher blades the corresponding products. The change-of-basis determinant is \(256=2^8\). Every odd modulus inverts that determinant, so the two-sided inverse is a linear solve. Round trip and geometric product both hold on all 127 odd moduli from 3 through 255. No element \(a^2+b^2\equiv -1\) is required. Two \(2\times 2\) products cost 16 multiplications against a naive 64. The ratio is \(4/1\). There are \(g=2\) matrix factors of inner size \(r=2\), and \(4\cdot(1/2)=2\).

**\(\mathrm{Cl}_{3,1}\).** Majorana signature \((-1,+1,+1,+1)\), built by the block step from the integer matrices \(X\) and \(Z\) with no Lagrange witness. The four generators anticommute over \(\mathbb{Z}\). The 16 blades are a basis of \(M_4\) whose change-of-basis determinant is \(65536=2^{16}\). Inverse and geometric product hold on all 127 odd moduli from 3 through 255. A \(4\times 4\) product costs 64 multiplications against a naive 256. The ratio is \(4/1\). Dirac \(\mathrm{Cl}_{1,3}\) is the signature that still needs a fresh witness on every modulus. This Majorana order does not.

**Accumulator wall.** A centered residue for an odd prime \(p\le 251\) lies in \([-(p-1)/2,(p-1)/2]\), so the entry bound is 125. An unsigned byte lane in the same range uses bound 250. The largest inner dimension whose fused product fits a signed 32-bit accumulator is
\[
K_{\max}(B,r)=\lfloor(2^{31}-1)/(r\,B^2)\rfloor.
\]
For block size 8 the floors are 17179 (signed) and 4294 (unsigned); the first unsigned length that overflows is 4295. For block size 16 the floors are 8589 and 2147; the first unsigned overflow is 2148. Before the floor, the ratio of the two bounds is \((250/125)^2=4\). The signed floors at block sizes 1 and 2 satisfy the integer identity \(4\cdot 68719=2\cdot 137438\).

A commutative degree-\(d\) split has speedup \(d\) and Dirichlet density \(1/d\), so the product is 1. Here \(d=4\). A single matrix algebra \(M_r\) has arithmetic speedup \(r\) and inflates the inner dimension by \(r\), so that product is 1 as well (checked at \(r=8\)). The split center \(\mathrm{Cl}_{2,1}\) is the case where the same product equals the number of factors, \(g=2\).

**Hensel witness on every odd byte.** For every odd modulus \(m\) with \(3\le m\le 255\) there are \(a,b\) with \(a^2+b^2\equiv -1\pmod m\). That is 53 primes and 74 odd composites, each checked, not a sample. The matrices
\[
I_{a,b}=\begin{pmatrix}a&b\\b&-a\end{pmatrix},\qquad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
K=I_{a,b}J
\]
satisfy \(I^2=J^2=K^2=-I\) and \(IJ=K=-JI\). The four-entry Lipschitz map is a two-sided inverse on the same moduli, and \(\det=N\). Multiplication by \(2^{-1}=(m+1)/2\) sends the Hurwitz generator \(w\) to a unit. The coprime descending pool of 40 odd moduli at most 255 has log-capacity `28993` (289.93 bits) and meets the budgets `90 / 128 / 180 / 204` in `13 / 18 / 25 / 29` matrix blocks, with no inert block. Centered CRT on that pool is unique. The 53 odd primes have log-capacity `33388` (333.88 bits). The 289.93-bit figure is this 40-modulus pool. The witness itself is the larger 74-composite statement.

**\(\mathrm{Cl}_{1,3}\).** One positive generator and three negative generators, built by the block step
\[
\gamma_i=\begin{pmatrix}\rho(e_i)&0\\0&-\rho(e_i)\end{pmatrix},\quad
\gamma_+=\begin{pmatrix}0&I\\I&0\end{pmatrix},\quad
\gamma_-=\begin{pmatrix}0&-I\\I&0\end{pmatrix}
\]
from the \(2\times 2\) images of \(I_{a,b}\) and \(J\). Squares, anticommutators, a two-sided basis inverse, and the geometric product all hold on every odd modulus from 3 through 255 (127 moduli), including prime powers via a Hensel lift of the linear solve. An \(4\times 4\) product costs \(4^3=64\) multiplications against a naive \(16^2=256\). The ratio is \(4/1\).

**\(\mathrm{Cl}_{0,8}\).** Eight integer \(16\times 16\) generators, Kronecker quadruples
`IIIJ IIJX IJIZ IJXX IJZX IXJZ XZJZ ZZJZ`
of the same \(I,J,X,Z\). Each squares to \(-I\) and distinct generators anticommute over \(\mathbb{Z}\). The 256 blades are a basis modulo every odd prime \(p\le 251\) and modulo 255. The geometric product matches the matrix product on primes \(3,7,251\). A \(16\times 16\) product costs \(16^3=4096\) multiplications against \(256^2=65536\). The ratio is \(16/1\).

The even-degree identity \(2^{3k}\cdot 2^k=2^{4k}\) is the same count at \(k=1,2,3,4\): `8/16`, `64/256`, `512/4096`, `4096/65536`.

**Range against cyclotomic \(\mathbb{Z}[\zeta_8]\).** Full split of \(\mathbb{Z}[\zeta_8]\) needs \(p\equiv 1\pmod 8\). Ten such primes \(p\le 251\) sum to `6600` (66.00 bits). The odd-prime Clifford range is `33388`. The half-up ratio of those two integers, in hundredths, is `506` (5.06). The Dirichlet densities are 1 and \(1/\varphi(8)=1/4\).

## 5. Cyclotomic orders

For \(m\in\{5,8,12\}\), \(\varphi(m)=4\) and \(\Phi_m\) is the monic polynomial \(x^4+x^3+x^2+x+1\), \(x^4+1\), or \(x^4-x^2+1\). For \(p\nmid m\) every irreducible factor of \(\Phi_m\bmod p\) has degree \(f=\mathrm{ord}_m(p)\), and there are \(g=\varphi(m)/f\) of them. A full split (\(p\equiv 1\pmod m\), so \(f=1\)) is evaluation at the four roots and interpolation through the Vandermonde matrix: four independent scalar GEMMs. Naive power-basis multiplication costs \(\varphi(m)^2=16\). The speedup is \(\varphi(m)/f=g\), equal to \(4\) when the polynomial splits completely.

| \(m\) | full \(f=1\) | partial \(f=2\) | inert \(f=4\) | orders \(1/2/4\) |
|---:|---:|---:|---:|---|
| 5 | 13 | 12 | 27 | \(13/12/27\) |
| 8 | 10 | 43 | 0 | \(10/43/0\) |
| 12 | 11 | 41 | 0 | \(11/41/0\) |

No odd prime has order \(4\) modulo \(8\) or modulo \(12\), because those unit groups have exponent \(2\). The zero inert column is that fact, confirmed by factoring \(\Phi_m\) at every eligible prime \(p\le 251\). Every full-split prime passes the two-sided NTT check, including a coefficient \(2^{40}\). The integer product in \(\mathbb{Z}[\zeta_5]\) with leading coefficient \(2^{100}\) reconstructs from 16 primes congruent to \(1\pmod 5\), with 0 bit error.

Full-split log-capacity through 251, in hundredths of a bit and in tenths (`deci`), is the INT8 density wall:

| \(m\) | \(\varphi(m)\) | primes \(p\equiv 1\pmod m\) | centi | deci | naive |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 13 | 8546 | 855 | 16 |
| 7 | 6 | 8 | 5349 | 535 | 36 |
| 8 | 4 | 10 | 6600 | 660 | 16 |
| 12 | 4 | 11 | 7254 | 725 | 16 |
| 16 | 8 | 5 | 3301 | 330 | 64 |

The tenths are 85.5, 53.5, 66.0, 72.5, and 33.0 bits. None of these full-split pools reaches a 180-bit product.

## 6. Torture gate

Four oracles, all exact integers:

1. Gaussian product with a factor \(2^{100}\) and a negative part, centered CRT.
2. Hurwitz product of a mixed-parity-legal half-integer whose first coordinate is \(2^{100}+1\), norm identity and CRT.
3. Negative Lipschitz quaternion, matrix image modulo \(251\).
4. A 64-component \(\mathrm{Cl}_{0,6}\) multivector with one entry \(2^{100}\) and one entry \(-4\), matrix product versus geometric product modulo \(251\).

The certificate line is `torture cases=4 bit_errors=0`. The wider CRT reconstructions inside each family are the same statement at full integer height.

## 7. Shared definitions for the Lean development

Names and formulas the pure-`Init` development can mirror. Modulus \(p\) is odd. `inv2` means \((p+1)/2\), so \(2\cdot\mathrm{inv2}\equiv 1\).

- `GaussInt` is a pair \((a,b)\). Multiplication is \((ac-bd,\ ad+bc)\). Norm \(a^2+b^2\). `toSplit` and `fromSplit` are the formulas in §1, under the hypothesis \(s^2\equiv -1\) and \(m\) odd. `isGaussianSplit` is that oddness condition together with the root. `hasRootOfMinusOne` is the square-root predicate alone; it holds for 19 even moduli through 256, each with \(\gcd(2s,m)=2\). The capped composite table at 180 bits is 20 split and 6 inert, 58 channels. A repacking inside moduli at most 256 does not beat 58 at 180 bits. Production channels `90/128/180/204` are `28/39/58/68`. The classical budgets `64/128/180/256` are `20/39/58/89`.
- `EisInt` is a pair \((a,b)\). Multiplication is \((ac-bd,\ ad+bc-bd)\). Norm \(a^2-ab+b^2\). `toSplit` evaluates at a root of \(x^2+x+1\). The inverse divides by \(2\rho+1\). Composite channels `90/128/180/204` are `27/38/57/66`. At the classical budgets the composite counts are `20/38/57/88`, against Gaussian `20/39/58/89`. The channel wins are `38<39`, `57<58`, and `88<89`. At 64 bits both counts are 20 and the Eisenstein product is strictly larger. Karatsuba uses no inverse of 3 and matches schoolbook modulo 243 and modulo 255. Split capacity exceeds the Gaussian split capacity by 880 hundredths of a bit.
- `QuatInt` and `Mat2Int`. `quatToMat2` and `mat2ToQuat` are the four entries and the inverse in §2, under \(x^2+y^2+1\equiv 0\). The same witness builds \(I_{a,b}\), \(J\), and \(K=I_{a,b}J\) with \(I^2=J^2=K^2=-I\) and \(IJ=-JI\). Both inverse laws hold, and the determinant equals the reduced norm. This is for every odd modulus through 255, not only primes.
- Hurwitz elements are 4-tuples with all coordinates even or all odd. Closure of multiplication is division of the Hamilton product by \(2\). The norm divided by \(4\) is an integer. \(w=(1,1,1,1)\) satisfies \(w^2-w+1=0\). Modulo 2 the residue ring has 16 elements. \(1+i\) squares to \(2i\) with \(N(i)=1\), so \((2)=(1+i)^2\) and the ramification index is 2. The image of \(1+i\) is a two-sided ideal of 4 elements, nilpotency index 2, and the quotient is \(\mathbb{F}_4\), with \(w^2=w+1\). Modulus 256 is excluded. The Lipschitz residue ring modulo 2 has 16 elements; its norm kernel has 8 elements, cube zero, and quotient \(\mathbb{F}_2\).
- `Cl20` uses the matrix in §4 and only `inv2`. There is no hypothesis \(x^2+y^2\equiv -1\).
- `Cl21` is the witness-free pair of \(2\times 2\) matrices in §4. The basis determinant is \(2^8\). Both inverse laws hold on every odd modulus through 255. The blocked cost is 16 against 64. The conservation product is \(g=2\).
- `Cl30` on a prime \(p\equiv 3\pmod 4\) is three real \(2\times 2\) products, 24 against 64, ratio \(8/3\). The 24 primes \(p\equiv 1\pmod 4\) stay at 16 against 64.
- `Cl31` is the witness-free Majorana basis in §4, squares \((-1,+1,+1,+1)\), determinant \(2^{16}\), blocked cost 64 against 256, on every odd modulus through 255. Dirac `Cl13` keeps the per-modulus witness.
- `crtList` is centered CRT on a pairwise-coprime list. `centeredUnique` says two centered residues congruent modulo the product are equal. The odd coprime pool of length 40 is the list whose log-capacity is 28993 and whose block counts are `13/18/25/29`.
- Channel and MAC inequalities, as integers: Gaussian and Eisenstein split cost \(2\) against inert cost \(3\) against schoolbook cost \(4\); quaternion, Hurwitz, and \(\mathrm{Cl}_{2,0}\) cost \(8N^3\) against \(16N^3\); \(\mathrm{Cl}_{2,1}\) costs \(16\) against \(64\); Majorana \(\mathrm{Cl}_{3,1}\) and Dirac \(\mathrm{Cl}_{1,3}\) cost \(64\) against \(256\); \(\mathrm{Cl}_{0,6}\) costs \(512\) against \(4096\); \(\mathrm{Cl}_{0,8}\) costs \(4096\) against \(65536\). For each \(k\in\{1,2,3,4\}\), \(2^{3k}\cdot 2^k=2^{4k}\). The odd-prime range `33388` against the ten primes \(p\equiv 1\pmod 8\) at `6600` has hundredths-ratio `506`.
- `kMax` at block 8 is 17179 for bound 125 and 4294 for bound 250, with the first unsigned overflow at 4295. At block 16 the floors are 8589 and 2147, and the first unsigned overflow is 2148. Commutative conservation is speedup times density denominator equal to 1. For one matrix factor the same product is 1. For \(\mathrm{Cl}_{2,1}\) it equals 2.

## 8. What the auditor should rerun

```
python3 -I -B algebraic_orders_rns_engine.py
python3 -I -O -B algebraic_orders_rns_engine.py
python3 -I -B -W error algebraic_orders_rns_engine.py
```

Require exit code 0, empty standard error, identical stdout hashes, no assertion statements, and no absolute home-directory path in the output. The passing certificate ends in `status=PASS bit_errors=0`. The three modes above produce one stdout, sha256 `875783908cb57a320287e05ca053a86d0ccd01e2ff7495f71e7fc604d1b2467a`.
