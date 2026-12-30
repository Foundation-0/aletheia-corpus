## Transform definition and implementation in `ntt.hpp`

The forward map is \(y_j=\sum_{k=0}^{N-1}x_k\omega^{jk}\) in natural order on both sides. For each field set \(\omega=g^{(p^d-1)/N}\).

| Field | \(d\) | \(g\) | \(v_2(p^d-1)\) |
|---|---:|---:|---:|
| BabyBear | 1 | 31 | 27 |
| KoalaBear | 1 | 3 | 24 |
| Mersenne31 over \(i^2=-1\) | 2 | \(2+i\) | 32 |

Mersenne31 has \(v_2(p-1)=1\). A multiplicative power-of-two NTT of length 4096 or greater cannot exist over its base field. The M2 transform accepts arbitrary interleaved real and imaginary coefficients, including the base-field embedding. The tower is a field since \(p\equiv3\pmod4\). In all three rows \(g^{(p^d-1)/2}=-1\), verifiable by binary powering. In M2 this also follows from the norm 5 and \(5^{(p-1)/2}=-1\). Thus \(\omega^{N/2}=-1\) and \(\omega\) has exact order \(N\). The M2 convention gives \(\omega^{N/4}=i\) and \(\gamma=\omega^{N/8}=32768(1+i)\).

The plan creates roots, tables and work arrays once. The scalar path uses ordinary residues, scalar modular arithmetic and radix 2. It shares roots and bit reversal with SIMD. The separate Python check is needed to test these choices independently. All SIMD paths gather in bit-reversed order and pair coefficients with fixed permutations for three short radix-2 stages. They omit multiplication at stride one. The baseline continues with radix 2 and canonical reduction of each base product. Variants 2 and 3 use centered representatives after the short stages. Each chooses its largest allowed radix that fits at the current stride. Any remaining single layer is radix 2. The timed path includes permutations, domain changes, scratch traffic and final output conversion. A plan owns mutable scratch. Inputs and outputs are disjoint canonical arrays. Eight 32-bit coefficients widen to eight independent signed 64-bit lanes. All public loops, table indices and stage decisions depend on the plan and position alone.

### Fused stages

Let \(s\) be the stride, \(r\in\{4,8\}\), \(0\le j<s\), \(w=\omega^{jN/(rs)}\), \(W=\omega^{N/r}\), and let \(b(k)\) reverse the low \(\log_2 r\) bits. For each contiguous block of size \(rs\), write \(a_k=x_{j+s b(k)}\). Then

\[
 y_{j+s\ell}=\sum_{k=0}^{r-1}a_k(wW^\ell)^k .
\]

Indeed, a radix-2 merge combines the even and odd halves by their sum and difference after weighting the odd half by \(wW^\ell\). Each half uses \(w^2,W^2\). Induction yields the displayed rows and accounts for the bit reversal. In particular the first four physical inputs always cover the four even exponents for radix 8.

For radix 4 put \(A=a_0,B=w^2a_2,C=wa_1,D=w^3a_3\). The four outputs are
\((A+B)\pm(C+D)\) at indices 0 and 2, and \((A-B)\pm W(C-D)\) at indices 1 and 3. In the prime fields the latter uses precomputed weights \(Ww\) and \(W^3w^3=-Ww^3\). Every weight includes the Montgomery factor, including the weight for \(A\). Radix 8 reuses this four-point formula with \(w^2,W^2\). For \(0\le\ell<4\), it adds and subtracts \(\sum_{k\in\{1,5,3,7\}}a_k(w W^\ell)^k\) for rows \(\ell,\ell+4\). This is a deliberate exchange of extra twiddle products and loads for fewer passes.

M2 has cheap multiplication by \(i\) via signed exchange. At radix 8 the second four-point merge uses inputs weighted by \(w^1,w^5,w^3,w^7\). This gives the odd half up to \(\gamma^\ell\). Each half is folded once before that rotation. Multiplication by \(\gamma\) takes a sum, a difference and shifts by 15. Powers 2 and 3 use an additional signed exchange where appropriate.

### Lane certificate

Use \(R=2^{32}\) and \(H=(p-1)/2\). All bounds below enclose every intermediate, including the partial sums in the specified trees. The rectangular product bounds allow independent extreme signs even when the twiddle table precludes simultaneous attainment. For each positive envelope \(B\) the exact headroom in bits is \(\log_2(2^{63}/B)\). The gap column gives the exact integer distance to the excluded endpoint. Bit values shown in decimal are rounded.

| Field | Envelope \(B\) | Integer bound | \(2^{63}-B\) | Bits |
|---|---|---:|---:|---:|
| BB | \(4H^2\) | 4053239664633446400 | 5170132372221329408 | 1.1862188088 |
| BB | \(8H^2\) | 8106479329266892800 | 1116892707587883008 | 0.1862188088 |
| BB | \((R-1)p\) | 8646911286833053695 | 576460750021722113 | 0.0931094040 |
| BB | \(4H^2+Rp/2\) | 8376695309056606208 | 846676727798169600 | 0.1389130936 |
| KB | \(4H^2\) | 4539909899366170624 | 4683462137488605184 | 1.0226306265 |
| KB | \(8H^2\) | 9079819798732341248 | 143552238122434560 | 0.0226306265 |
| KB | \((R-1)p\) | 9151314444981108735 | 72057591873667073 | 0.0113153129 |
| KB | \(4H^2+Rp/2\) | 9115567122922078208 | 107804913932697600 | 0.0169618760 |
| M2 | \(4H^2\) | 4611686009837453316 | 4611686027017322492 | 1.0000000027 |
| M2 | \(8H^2\) | 9223372019674906632 | 17179869176 | 0.0000000027 |
| M2 | \(196611p\) | 422218907320317 | 9222949817947455491 | 14.4150154863 |

1. For all fields the scalar oracle and root products have unsigned real numerator \(x_0y_0+p^2-x_1y_1\in[2p-1,p^2+(p-1)^2]\) and imaginary numerator in \([0,2(p-1)^2]\), both below \(2p^2<2^{63}\). Canonical scalar butterfly intermediates lie in \([0,2p-1]\) and fit 32 bits. SIMD canonical additions and subtractions lie in \([-(p-1),2p-2]\). Compare masks or an unsigned minimum select the canonical answer. When the difference is negative, the unsigned minimum discards the wrapped subtraction candidate. Plan construction uses deliberate arithmetic modulo \(R\) for Newton inversion and signed limb encodings. Multiplication by \(R\) in twiddle preparation is below \(2^{63}\). The five Newton steps double correct inverse bits from 1 to 32 because the new error is the square of the old one.
2. In BB and KB the Montgomery twiddle represents \(Rw\). For an integer dot \(T\) define \(u=Tp^{-1}\bmod R\), choosing either the unsigned or the signed low limb. A signed 32-by-32 multiply forming the low limb has magnitude at most \(2^{62}\). The high-half difference \(z=\lfloor T/R\rfloor-\lfloor up/R\rfloor=(T-up)/R\) is exact since both products have the same low limb. It represents the intended field result. The baseline uses \(0\le T\le4H^2\), unsigned \(u\), and computes the difference directly in \([-(R-1)p,4H^2]\). Hence \(-p<z<p\). A single masked addition suffices.
3. Centered inputs and weights have magnitude at most \(H\). Each partial sum of \(k\) terms has magnitude at most \(kH^2\). Radix 4 uses \(|T|\le4H^2<HR\), unsigned \(u\), and separate high halves. Thus \(-H-p+1\le z\le H\). Add \(p\) if below \(-H\). A trailing radix-2 layer uses the same reducer on one product and adds and subtracts centered terms in \([-2H,2H]\), needing at most one addition of \(p\). A final radix-4 stage can instead choose signed \(u\) and directly subtract in magnitude at most \(4H^2+Rp/2<2^{63}\). The quotient is strictly between \(-p\) and \(p\), so one addition if negative yields canonical output.
4. Radix 8 uses signed \(u\) and separate high halves. Since \(8H^2<2HR\), the first high half lies in \([-2H,2H-1]\) and the second in \([-H-1,H]\). Thus \(-3H\le z\le3H\), restored by adding or subtracting at most one \(p\). A final masked addition for negative centered values restores canonical output.
5. In M2 set \(F(t)=\lfloor t/2^{31}\rfloor+(t\bmod 2^{31})\). This preserves the residue even for negative \(t\). The baseline reduces each of four base products with \(0\le F(t)\le2p-1\) and one correction before combining them. A centered complex product has component magnitude at most \(2H^2\), and four summed products fit by \(8H^2\). This also bounds any trailing radix-2 merge. For \(|t|\le8H^2\) the first fold lies in \([-2p,3p]\), and the second in \([-2,p+2]\). One subtraction above \(H\) restores centered form. In radix 8 the two first folds precede rotation. The unshifted sum and difference have magnitude at most \(6p\), and the merged result at most \((1+2\cdot 32768)3p=196611p<8H^2\). The same two-fold bound applies again. All final coordinates are normalized before interleaving.

### Operation accounting

Each row covers one group at stride at least eight. A normalization means producing a bounded field representative after a product, sum, difference or entire dot. The BB and KB product count includes the Montgomery weight of one. M2 counts scalar products in the complex multiplication and excludes signed exchanges and shifts. The final conversion from centered to canonical is separate.

| Field and group | Base products before reductions | REDCs or individual Mersenne folds | Normalizations |
|---|---:|---:|---:|
| BB/KB two radix-2 layers | 4 | 4 | 12 |
| BB/KB radix 4 | 6 | 4 | 4 |
| BB/KB three radix-2 layers | 12 | 12 | 36 |
| BB/KB radix 8 | 22 | 8 | 8 |
| M2 two radix-2 layers | 16 | 16 | 40 |
| M2 radix 4 | 12 | 16 | 8 |
| M2 three radix-2 layers | 48 | 48 | 120 |
| M2 radix 8 | 28 | 48 | 16 |

The table separates saving normalization points from saving full REDCs or folds. In particular the prime-field radix-8 path saves one third of REDCs and reads 21 table columns versus 12 twiddle values per equivalent radix-2 group. M2 trades canonical corrections for signed partial folds. These counts depend on this schedule and output convention. They do not establish a universal lower bound on reduction instructions.
