# U-2 — Quaternion RNS and the 24-site cuBLAS elimination

Exact drop-in for the bound-forming matrix products that `nsorbit` still sends to cuBLAS, and the quaternion extension of Alpöge's Gaussian split. The prototype is `quat_rns_gemm_engine.py`. The receipt is `verify_quat_rns_tc.py` (`exact`, `sites`, `bench`).

Primary sources: `nsorbit/arith/residue_product.py`, `navier-stokes-certificate-audit/CUDA.md` §(c)–(d), `checks/cublas/cublas_checked.py` (`RULES`, `DIAGONAL`), and the 180-bit channel count already reproduced from `choose_moduli`.

## Verdict

1. For every odd prime, the Lipschitz and Hurwitz quaternion orders reduce to the same matrix ring: \(\mathcal{H}(\mathbb{Z})/(p) \cong M_2(\mathbb{F}_p)\). The map is explicit, the inverse divides only by 2, and a C kernel plus Chinese-remainder reconstruction matches arbitrary-precision Hamilton products and complex products with **0 bit errors** on all **53** odd primes \(p \le 251\).
2. Against the 4-component Hamilton formula the blocked real GEMM spends \(8MNK\) and the formula spends \(16MNK\). That ratio is **2** on every odd prime. The same \(8N^3\) equals De Groote's 8-multiply formula, so the ratio against that formula is **1**. The silicon difference from De Groote is one modular GEMM whose residues stay in \([0,p)\), against eight GEMMs whose intermediates grow by a factor of four. The Navier–Stokes hot path is the Gaussian split \(\mathbb{Z}[i]/(p)\), not the quaternion order. Complex \(2\times 2\) blocks \([a,-b;\, b, a]\) are the \(j\)-line of the same map, as an equality over \(\mathbb{Z}\).
3. The audit's bound-forming cuBLAS surface is **24** program rows. `CUDA.md` §(c) lists 6 + 10 + 9, and `models/cell_models.py:362` is the proposal inside the 10. Replacing those 24 products removes cuBLAS from a rerun of the three stages. It does not remove the libm seam in §(b). Exact error 0 holds for the integer images of common-exponent factors, once the odd modulus covers that integer and the shifted-out tail is enclosed. It does not hold for an arbitrary unaligned binary64 dot. Product places run from \(2^{-2148}\) to \(2^{2046}\) (endpoint span 4194; the normal-only span is 4090). A sufficient signed Kulisch modulus for \(J \le 2^{24}\) is \(P \ge 2^{4221}\). At the aligned page bound \(J = 432000\) the integer has bit length 126 and 17 coprime moduli \(\le 256\) cover it. The same page as an unaligned numerator has bit length 4215. `K_BLOCK_MAX = 131056` tiles the page into **4** blocks.
4. At the Stage-13 front \(K = 152642\) the 17-bit Ozaki schedule has 6 slices. Concatenation launches **21** `dgemm` calls (6 of width \(K\), 15 of width \(2K\)), which is **36** width-\(K\) equivalents. The sharp dots are \(K(2^{17}-1)^2 = 2622329577952322 < 2^{52}\), \(2K(2^{17}-1)^2 = 5244659155904644 \le 2^{53}\), and the sum-paired dot \(K\bigl(2\cdot(2^{17}-1)\bigr)^2 = 10489318311809288 > 2^{53}\). Twenty-one genuine width-\(K\) gems are the symmetric update \(A_i A_j^\top\) for \(i \le j\). A NumPy run of the concatenation schedule had 0 disagreements with Python `int`.

cuBLAS leaves the trusted base for these 24 products. The libm replay does not. This note does not change the PDE obstruction \(r_u = 2\alpha - 1\).

## 1. The isomorphism

Let \(p\) be an odd prime and let \(L = \mathbb{Z}\langle 1,i,j,k\rangle\) be the Lipschitz order, with the Hamilton rules \(i^2 = j^2 = k^2 = -1\), \(ij = k\), \(ji = -k\).

**Witness.** The sets of squares and of \(\{-1 - y^2\}\) in \(\mathbb{F}_p\) each have \((p+1)/2\) elements, and \((p+1)/2 + (p+1)/2 = p+1 > p\). They meet, so there are \(x,y\) with
\[
x^2 + y^2 \equiv -1 \pmod{p}.
\]
(The engine searches this pair. It exists for every one of the 53 odd primes \(p \le 251\).)

**Map.** Send \(q = q_0 + q_1 i + q_2 j + q_3 k\) to
\[
\varphi(q)
=
\begin{pmatrix}
q_0 + q_1 x + q_3 y & q_1 y - q_2 - q_3 x \\
q_1 y + q_2 - q_3 x & q_0 - q_1 x - q_3 y
\end{pmatrix}
\in M_2(\mathbb{F}_p).
\]
Equivalently, \(\varphi(i) = \begin{pmatrix} x & y \\ y & -x \end{pmatrix}\), \(\varphi(j) = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\), and \(\varphi(k) = \varphi(i)\varphi(j)\).

**Relations.** \(\varphi(i)^2 = (x^2+y^2)I = -I\), \(\varphi(j)^2 = -I\), and \(\varphi(i)\varphi(j) = -\varphi(j)\varphi(i)\). The determinant of the \(i\)-block is \(-x^2-y^2 = 1\), so that block is invertible and the inverse is \(\begin{pmatrix} -x & -y \\ -y & x \end{pmatrix}\).

**Inverse.** With \(2^{-1}\) the modular inverse of 2,
\begin{align*}
q_0 &= 2^{-1}(a_{00}+a_{11}), \\
q_2 &= 2^{-1}(a_{10}-a_{01}), \\
\begin{pmatrix} q_1 \\ q_3 \end{pmatrix}
&=
\begin{pmatrix} -x & -y \\ -y & x \end{pmatrix}
\begin{pmatrix} 2^{-1}(a_{00}-a_{11}) \\ 2^{-1}(a_{01}+a_{10}) \end{pmatrix}.
\end{align*}
Round-trip on the basis shows \(\varphi\) is bijective. It preserves \(1,i,j\), hence \(k = ij\), so it is a ring isomorphism
\[
L/pL \cong M_2(\mathbb{F}_p).
\]

**Hurwitz.** The Hurwitz order is the rank-4 lattice \(H = L + \mathbb{Z}\omega\) with \(\omega = (1+i+j+k)/2\), and \([H:L] = 2\). For odd \(p\), \(2\omega = 1+i+j+k\) puts \(\omega \equiv 2^{-1}(1+i+j+k)\) inside \(L/pL\). The inclusion \(L \hookrightarrow H\) induces \(L/pL \to H/pH\). Its kernel is \(pL\): an element of the odd coset \(\omega+L\) cannot be \(p\) times a Hurwitz element when \(p\) is odd, because \(p\omega \notin L\). Both sides have \(p^4\) elements, so
\[
H/pH \cong L/pL \cong M_2(\mathbb{F}_p).
\]
The two orders are the same algebra at every odd prime. They differ at \(p = 2\), which this schedule does not use.

The C kernel builds the blocked real matrices, multiplies them modulo \(p\), and applies this inverse. On a fixed \(2\times 3\) by \(3\times 2\) draw it matches the Hamilton product modulo every one of the 53 primes.

## 2. CRT bound and the factor of 2

Each component of a Hamilton product is a signed sum of four ordinary products. For matrices with component bound \(M\) and inner length \(K\),
\[
|c| \le 4 K M^2.
\]
If \(P = \prod p_i\) is odd and \(P \ge 8KM^2 + 1\), then \(|c| \le (P-1)/2\). For odd \(P\) the centered residues are exactly the integers in \([-(P-1)/2,\ (P-1)/2]\), so that representative is \(c\). The bound is sharp in form: \(B = 4\cdot 1\cdot 3^2 = 36\) and \(P = 35\) satisfy \(36 \equiv 1 \pmod{35}\) with both integers inside \([-B,B]\).

Blocking the inner axis does not change the criterion. Each block dot is exact, the sum of the block dots is the full dot in \(\mathbb{Z}\), and reduction modulo \(p\) commutes with that sum. Uniqueness uses the full \(K\), not the block length.

**Multiply count.** The Hamilton formula spends 16 real multiplications per coefficient product, so a quaternion GEMM costs \(16MNK\). Under \(\varphi\), the same product is one real GEMM of shapes \((2M)\times(2K)\) and \((2K)\times(2N)\):
\[
(2M)\,(2K)\,(2N) = 8MNK.
\]
The ratio against Hamilton is exactly 2. For square \(N\times N\) factors this is \(8N^3\) against \(16N^3\). De Groote's 8-multiplication formula also spends \(8N^3\). For every \(N \ge 1\), \((2N)^3 = 8N^3\), so the embedding ties that formula (ratio 1) and beats only the naive formula (ratio 2). The range advantage is separate: one modular GEMM keeps every factor in \([0, p)\), while the eight multiplications of the bilinear formula are eight GEMMs whose intermediates grow by a factor of four before the next reduction. The \(2\times 2\) block stores four field elements, the same as four components. The saving against Hamilton is multiplications, not a thinner memory word. It holds for every odd prime, because every odd prime splits. Gaussian complex arithmetic does not have that property: moduli with no root of \(-1\) take three real channels. The Navier–Stokes products that dominate the 24 rows are real or Gaussian. They stay on `residue_product.py`.

A dense structure-constant product in an algebra isomorphic to \(M_k(\mathbb{F}_p)\) spends \(k^4\) multiplications per coefficient product (dimension \(k^2\), every pair of basis coefficients). The matrix model spends \(k^3\). The ratio is \(k\). Quaternions are the case \(k = 2\). The same count gives ratio 4 for \(M_4\). Over a finite field every central simple algebra is a matrix algebra: a finite division ring is a field, so the only central division algebra over \(\mathbb{F}_p\) is \(\mathbb{F}_p\) itself. That is the associative ladder past \(k = 2\).

**Octonions stop the ladder.** Cayley–Dickson doubling of \(L\) is nonassociative. On the standard generators, \((e_1 e_2)e_4 = -\, e_1(e_2 e_4)\). No ring homomorphism into a matrix ring preserves that identity. Octonion channels are not GEMM channels.

## 3. Complex \(2\times 2\) blocks

For \(q = a + bj\) the Lagrange witness cancels and
\[
\varphi(a + bj) = \begin{pmatrix} a & -b \\ b & a \end{pmatrix}
\]
as an equality of integer matrices, for every odd prime and already over \(\mathbb{Z}\). Complex multiplication is quaternion multiplication along this line, and a complex matrix product packed as \(2\times 2\) real blocks is one quaternion matrix product.

That packing is exact. It is not the cheap complex algorithm. One packed product costs \(8N^3\) real multiplications. The Gaussian split, when \(-1\) is a square, costs \(2N^3\). At 180 bits `residue_product.choose_moduli` (redundant need \(2^{189}+2^{169}\)) selects **25** real moduli, hence **100** naive four-real channels and **75** Karatsuba channels, against **20** split moduli and **6** inert moduli: \(2\cdot 20 + 3\cdot 6 = 58\) channels. The exact ratio is
\[
100/58 = 50/29.
\]
The 24 cuBLAS sites should use that Gaussian or real schedule. The quaternion engine is the container of the \(2\times 2\) blocks and the zero-inert extension, not a faster substitute for a complex GEMM that already splits.

The complex check in the prototype encodes \(a+bi\) as \(a+bj\), multiplies through the C kernel, and reconstructs. The integer complex product is recovered with the imaginary part in the \(j\)-component and the \(i\) and \(k\) components zero, including a CRT over all 53 primes.

## 4. Zero-overflow ranges

Signed accumulation of length \(K\) with representatives bounded by \(\mu\) is exact when
\[
K \mu^2 \le 2^{a-1} - 1,
\]
\(a\) the accumulator width.

| path | \(\mu\) | accumulator | largest \(K\) |
|---|---:|---|---:|
| int8, full signed byte | 128 | int32 | 131071 |
| int8, byte below 256 | 127 | int32 | 133144 |
| int8, odd prime \(p\le 251\), centered | 125 | int32 | 137438 |
| int16 | \(2^{15}\) | int32 | 1 |
| int16 | \(2^{15}\) | int64 | \(2^{33}-1 = 8589934591\) |

`residue_product.py` sets `K_BLOCK_MAX = 131056`. Then \(131056 \cdot 128^2 < 2^{31}\), while \(131072 \cdot 128^2 = 2^{31}\) does not fit in signed int32. The inherited tensor-core guard is the \(\mu = 128\) row, not the tighter centered row. The same inequality is the AMX-INT8 `tdpbssd` contract: the tile is \(16\times 64\) by \(64\times 16\), and the cross-tile budget is this \(K\).

The quaternion embedding doubles the real inner axis, so the same int32 guard allows only \(K_{\mathrm{quat}} \le 131056/2 = 65528\) quaternion steps per launch. A direct real or Gaussian drop-in does not pay that factor. Its inner length is the audit's \(J\).

**Binary64 Ozaki.** If every slice satisfies \(|\mathrm{slice}| < 2^b\) and the inner length \(K_{\mathrm{in}}\) obeys \(K_{\mathrm{in}}\, 2^{2b} \le 2^{53}\), each dot is an integer in \([-2^{53}, 2^{53}]\) and binary64 stores it exactly. The largest such \(b\) is
\[
b = \big\lfloor(53 - \lceil \log_2 K_{\mathrm{in}}\rceil)/2\big\rfloor.
\]
At the Stage-13 front \(K = 152642\), \(\lceil\log_2 K\rceil = 18\) and \(\lceil\log_2(2K)\rceil = 19\), so both widths are **17** bits. Six slices cover 102 bits. The loose guards \(K \cdot 2^{34}\) and \(2K \cdot 2^{34}\) sit strictly below \(2^{53}\). The sharp mask is \(2^{17}-1 = 131071\):

| schedule | dot | against binary64 |
|---|---:|---|
| symmetric slice \(K(2^{17}-1)^2\) | 2622329577952322 | \(< 2^{52}\) |
| concatenation \(2K(2^{17}-1)^2\) | 5244659155904644 | \(\le 2^{53}\) |
| sum-pairing \(K\bigl(2\cdot(2^{17}-1)\bigr)^2\) | 10489318311809288 | \(> 2^{53}\) |

Concatenation of slice \(i\) with slice \(j\) is one gem of width \(2K\). There are 6 diagonal gems of width \(K\) and 15 off-diagonal gems of width \(2K\): **21 launches**, and \(6 + 15\cdot 2 = 36\) width-\(K\) equivalents, the same multiply volume as \(6^2\) unfused gems. Sum-pairing \((L_i+L_j)(R_i+R_j)\) before the gem overflows at this front. Twenty-one genuine width-\(K\) gems exist for the symmetric update \(A_i A_j^\top\), \(i \le j\), under the plain bound, with \(M+M^\top\) added in the integer accumulator. The shifted slices are summed in integer arithmetic. A single binary64 accumulator cannot hold the 102-bit sum. The slice gem being exact does not make that sum exact in one binary64 register.

## 5. The 24 sites

`checks/cublas/cublas_checked.py` records every product handed to cuBLAS. `CUDA.md` §(c) counts 6 + 10 + 9 rows and says one `cell_models` row only proposes a value. That proposal is `models/cell_models.py:362` (`rule = "report"`). The other **24** rows are the bound-forming surface. The verifier parses `RULES`, opens each cited line in `nsorbit`, and requires an `@` or an `einsum`.

| stage | site | kind | allowance | page \(J\) |
|---|---|---|---|---:|
| `bounds_second_model` | `bounds/cell_polynomials.py:337` | real, `.real`/`.imag` pair | loss | 100 |
| | `bounds/second_model_suprema.py:349` | real | none | 100 |
| | `bounds/second_model_suprema.py:350` | real | none | 100 |
| | `bounds/second_model_suprema.py:366` | complex | none | 2500 / 5000 |
| | `bounds/second_model_suprema.py:496` | complex | none | 2400 |
| | `bounds/second_model_suprema.py:500` | real | none | 10 |
| `holds` | `holds/enclosures.py:58` | real | none | 49 |
| | `holds/enclosures.py:304–305` | mixed | type | 49 / 98 |
| | `holds/enclosures.py:330–331` | complex | type | 49 / 98 |
| | `holds/enclosures.py:332` | real | none | 49 |
| | `holds/enclosures.py:496` | real | none | 2401 |
| | `holds/enclosures.py:509` | real | none | 2401 |
| | `holds/enclosures.py:692` | real | loss | 169 |
| | `holds/enclosures.py:709–711` | real | loss | 2401 |
| | `holds/enclosures.py:741` | real, diagonal | loss | 432000 |
| `cell_models` | `models/cell_models.py:223` | real | loss | 2500 |
| | `models/cell_models.py:229` | real | loss | 4 |
| | `models/cell_models.py:231` | real | loss | 4 |
| | `models/cell_models.py:488` | real | none | 2500 |
| | `models/cell_models.py:514` | real | none | 10201 |
| | `models/cell_models.py:573` | real | loss | 10201 |
| | `models/cell_models.py:723` | real | none | 1200 |
| | `models/cell_models.py:724` | real | none | 1200 |
| | `models/cell_models.py:729` | real | none | 1200 |

Census: **19** real, **1** real-split, **3** complex, **1** mixed. The diagonal obligation in the audit is exactly `holds/enclosures.py:741`.

**Alignment.** Exact error 0 is a statement about integers.

- *Common exponent.* Every factor is one shared power of two times a significand \(|s| \le 2^{53}-1\). A length-\(J\) sum of products is that scale times an integer of size at most \(J(2^{53}-1)^2\). For \(J \le 2^{24}\) this integer is \(2^{130} - 2^{78} + 2^{24} < 2^{130}\), so any odd \(P \ge 2^{131}\) recovers it. At the page \(J = 432000\) the same integer has bit length **126**, and **17** coprime moduli \(\le 256\), in the descending order of `REAL_MODULI`, cover \(2J(2^{53}-1)^2+1\). In the other direction, \(2^{500}\) is a normal binary64 (its exponent lies in \([-1022, 1023]\)), and the one-term product \(2^{1000}\) is not the centered residue of \(2^{1000}\) modulo \(2^{131}-1\). That residue is \(2^{83}\), because \(2^{131} \equiv 1\). The aligned square \((2^{53}-1)^2\) is recovered by the same modulus.

- *Unaligned binary64.* The subnormal unit is \(2^{-1074}\) and the high bit of a finite value is \(2^{1023}\). The window \([-1074, 971]\) is the inclusive count through the top ulp, length **2046**. One value occupies **2098** places, from \(-1074\) through \(1023\). A product has unit place \(-2148\) and high place \(2046\): endpoint span **4194**, inclusive count 4195. The normal-only endpoint span is \(2\cdot(1023-(-1022)) = 4090\). The numerator of one product, at scale \(2^{-2148}\), is at most \((2^{53}-1)^2 \cdot 2^{4090}\). For \(J \le 2^{24}\) the sum numerator equals \(2^{4220} - 2^{4168} + 2^{4114} < 2^{4220}\), so any odd \(P \ge 2^{4221}\) is a sufficient signed Kulisch modulus. The page \(J = 432000\) has unaligned numerator bit length **4215** and signed need bit length **4216**. The 17-modulus cover does not reach it. The 180-bit plan (25 real channels, or 58 Gaussian channels) is the fixed-point budget of `residue_product.py`, not this Kulisch window.

**Shifted-out tail.** `to_integers` accepts only \(24 \le B \le 124\). Write each scaled factor as \(n+\delta\) with \(n \in \mathbb{Z}\), \(|n| \le 2^B-1\), and \(|\delta| \le 1\) in the fixed-point unit. Then
\[
\sum xy = 2^{e_x+e_y}\Big(\sum nm + \theta\Big),
\qquad
|\theta| \le J\big(2^{B+1}-1\big).
\]
The integer \(\sum nm\) is the centered residue when \(P \ge 2J(2^B-1)^2+1\). The term \(\theta\) is an interval around that integer. The reconstructed integer equals the scaled product when every \(\delta\) is 0. One exact partner and one unit tail contribute 1, so a unit of remaining tail is a positive-radius ball. `error_bound` keeps `rest` and scales by \(1+2^{-48}\) and by \(2^{-145}\). It does not claim that the original binary64 dot has error 0. `product()` budgets `bits_x + bits_z`; the defaults are 90 and 90.

**Drop-in, on those integers.** Use one real residue channel on the 20 real and real-split rows, and the Gaussian split on the three complex rows and on the complex branch of `:304–305`. Each output entry is a function of its own row and column. The Strassen-type mix that `CUDA.md` §(c) refuses cannot occur inside an entrywise residue product. For the aligned images, the computed integer equals \(\sum n_k m_k\), so the `CheckedProduct` defect of those images is 0, which sits inside \((J + 1/20)\, u\, S\), and \(S = 0\) forces \(C = 0\). The tail \(\theta\) is a separate enclosed interval. At `:741` the integer images are squares, so that integer diagonal is nonnegative, including below \(J \cdot 2^{-1075}\). A raw unaligned dot is the Kulisch case above, not this defect-0 claim.

The three limits of the 1,080 CPU-hour ball replay are properties of an unkept cuBLAS trace. They are not properties of an exact residue product of the integers. What stays in the trusted base for these 24 rows is the integer kernel, the checked inequality \(K \le 131056\) at \(\mu = 128\), and the tail enclosure. The heaviest row tiles into \(\lceil 432000/131056\rceil = 4\) blocks.

`models/cell_models.py:362` stays a proposal. CPU NumPy products outside these rows stay on the audit's separate NumPy hypothesis. The libm values (`exp`, `log`, `sin`, `cos`, `pow`; `CUDA.md` §(b), `theoremE` and `theoremSC`, with sine and cosine refusing arguments beyond \(2^{20}\)) are a different seam. Replacing these GEMMs does not retire them.

**Ports.** A split-modulus product of the same fixed-point integers (every \(\delta = 0\), centered CRT) is that integer on both sides of an interface when the odd modulus covers it. A sum of \(J\) fixed-point products needs \(P \ge 2J(2^B-1)^2+1\). One Hamilton component needs \(P \ge 8KM^2+1\). The kernel reduces before the cast, so the residue it writes is the reduced one.

The tag is not that integer. `cells/band_closing.py:14-16` defines `equality_key` as `sha256(M.cpu().numpy().tobytes()).hexdigest()[:16]`. `cells/cell_form.py:83-86` requires every hashed `K_0` matrix and every hashed closing matrix to be `complex128` before that call. `tobytes()` packs elements in C order, native endianness. The integer \(1\) in 8 little-endian bytes, the same integer in 16 little-endian bytes, and the `complex128` value \(1+0i\) (IEEE bits `0x3FF0000000000000`, then a zero imaginary word) are three buffers and three tags. The same `complex128` buffer repeats its tag. C-order packing of \(\begin{pmatrix} 1 & 2 \\ 0 & 0 \end{pmatrix}\) and the column-major packing of that matrix are different tags. The tag agrees when both sides write the same integer into that same `complex128` layout. A positive tail is a ball around the integer. The ball is a different buffer as soon as a stored element differs from that image. A ball whose radius meets the coercive gap \(\alpha\) is the defect of size 1: the quadratic form can change sign.

At the upper Routh endpoint the constant term is \(-6/25\). A tail of radius \(1/5\) leaves \(-1/25\). A tail of radius \(6/25\) reaches \(0\). A tail of radius \(7/25\) leaves \(+1/25\). The lower endpoint sits \(9/200\) farther from zero. `checks/side_conditions.py:645` states \(n_1 \le 432000\) and \(n_2 \le 36041\). The fronts used by the slice width and the block schedule are still \(n = 152642\) and \(J = 432000\).

## 6. Ozaki against quaternion RNS

Stage 13, from `LIMITS.md` as already checked in the bedrock script: unit roundoff \(u = 2^{-53}\), shift \(\delta = 10^{-21}\),
\[
\frac{u}{\delta} = \frac{5^{21}}{2^{32}} = 111022 + \frac{1299066613}{4294967296} > 111022.
\]
Double-double \(u_{dd} = 2^{-106}\) clears the same shift by \(\lfloor 2^{106}/10^{21}\rfloor = 81129638414\). A 102-bit exact integer clears it by \(2^{102}/10^{21} = 5070602400\).

Two different jobs:

- **Real front, 102-bit product.** Concatenation launches 21 gems and spends the multiply volume of 36 width-\(K\) gems. Sum-pairing the slices before the gem overflows binary64 at this front. The symmetric update \(AA^\top\) can instead issue 21 genuine width-\(K\) gems under the plain bound \(2622329577952322 < 2^{52}\), and add \(M+M^\top\) in the integer accumulator. Real RNS uses **13** coprime moduli \(\le 256\), the minimal prefix whose product exceeds \(2^{102}\), each one int8 GEMM of the original shape. The cuBLAS rows should take this real/Gaussian RNS, which is the algorithm already in `residue_product.py`.
- **Quaternion product, 102 bits of prime product.** The first **22** odd primes (through 83) multiply to more than \(2^{102}\). Each prime costs \(8n^2 K\) multiplications in the matrix model, \(16n^2 K\) in the Hamilton formula, and \(8n^2 K\) in De Groote's formula. The ratio is 2 against Hamilton and 1 against De Groote, on all 22, with no inert prime. The component bound \(4KM^2\) can demand more primes than this field-width count; the CRT section is the one to apply. The range edge over De Groote is the single modular GEMM.

Measured on CPU BLAS, not on an INT8 tensor core. NumPy 2.6, one thread of this machine:

- Signed \(4\times 32\) integer product, 6 slices of 17 bits, 21 concatenation launches: **0** disagreements with Python `int` (83573 ns).
- Nonnegative \(64\times 4096\) schedule, same 21 launches, four reconstructed corners: **0** disagreements (31307458 ns).
- Volume proxy at \(n = 64\), \(K = 2048\): sixteen \((n,K,n)\) gemms took 1795592 ns; one \((2n,2K,2n)\) gemm took 672744 ns. That pair is the Hamilton ratio 2 and the De Groote ratio 1. The wall-clock ratio on this proxy is larger because one wide gemm is the better BLAS call. It is not a tensor-core measurement, and it is not the replacement chosen for the 24 real and complex sites. The numeric concatenation kernel was not changed in the alignment correction, so these timings were not re-taken.

## 7. Receipt

```text
python3 -I -B verify_quat_rns_tc.py
python3 -I -O -B verify_quat_rns_tc.py
python3 -I -B -W error verify_quat_rns_tc.py
```

The verifier inserts its own directory on `sys.path`, so `python3 -I` imports the engine. Wall-clock fields are checked and then omitted from stdout, and the three flag combinations print the same bytes. `bench` calls `benchmark_ozaki_integer` and does not import NumPy. That schedule is 21 concatenation launches with 0 disagreements against Python `int`. `exact` reports `bit_errors = 0` on the 53 primes.

Inputs of the C kernel are reduced by `int(v) % p` into \([0, p)\) before the `c_int32` cast. The exact mode reconstructs \(2^{31}\), \(-(2^{31}+1)\), \(2^{100}\cdot(-3)\), the length-4 product of \((2^{100},2^{100},2^{100},2^{100})\) with \((-3,1,-1,2)\), and \(-(2^{150}+7)\) with \((2^{10},-2^{9},2^{8},-2^{7})\). A sum of \(2^{120}\) and \(5\) across two inner steps reconstructs \(2^{120}+5\). An entry of \(2^{170}\) raises `ValueError` because the 53-prime product does not cover it. A cast of the raw integer \(2^{31}\) is \(-2147483648\), and a cast of \(2^{100}\) is \(0\). The residue list at each matrix entry is a nested list.

**Routh constant term.** At \(\sigma^2 = 6\), \(a = 9/5\), and \(b = 16/5\), the even constant term is \(144/25 - 6 = -6/25\). At \(b = 127/40\) it is \(1143/200 - 6 = -57/200\). Both are negative, and \(a+b > 0\), so the quadratic Routh column has one sign change. The cleared product \(9\cdot 16 = 144\) minus \(6\cdot 25\) is the numerator \(-6\). An aligned residue product with every shifted-out bit equal to 0 returns that numerator, and the sign stays negative. Adding \(6/25\) to \(ab\) sends the numerator to 0. A tail ball of that radius does not keep the sign. The degree-4 constant \((ab)^2 - \sigma^4 = -1764/625\) hits 0 under the same shift. These factors are small rationals. The Kulisch window is the hypothesis for an unaligned binary64 dot. It is not the hypothesis that decides this sign.

The C kernel is `/tmp/quat_rns_gemm_kernel.so`, compiled from the string in the engine with `gcc -O2 -Wall -Wextra -Werror`. It is the modular oracle, not a tiled INT8 tensor-core kernel. The overflow table says when that tile's int32 accumulator matches it.
