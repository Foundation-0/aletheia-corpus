## Bilinear complexity and the Bear kernels

Write $p_B=2013265921=15·2^{27}+1$, $p_K=2130706433=127·2^{24}+1$. Use $X^d=β$ for $d=2,4$ with $β=11,3$ respectively by field. The verifier proves primality of all six moduli by checking a primitive element with a trial-divided complete factorization of $p-1$. The element has order $p-1$, forcing at least $p-1$ units and hence primality. Here $p≡1$ modulo 4 and $β^{(p-1)/2}=-1$. In the quadratic field with $z^2=β$ the norm of $z$ is $-β$, a nonsquare. Thus $z$ has no square root in the quadratic field and $X^4-β$ has degree-four roots. Seven is square in **both** Bear fields. The degree-four test with 7 therefore uses Goldilocks.

### What can be optimal

In a bilinear algorithm write the output as $∑_{j=1}^r L_j(a)M_j(b)c_j$, with linear forms over the base field. Set any $d-1$ left forms to zero. A nonzero $a$ satisfying those equations exists, and multiplication by it has rank $d$ because the extension is a field. At least $d$ right forms must remain. This proves $r≥2d-1$, with equality attainable by evaluating degree-below-$d$ polynomials at $2d-2$ distinct finite points and infinity. This argument counts variable-by-variable field products. Constants, modular corrections and memory transfers are separate costs.

For quadratics form $e=ac$, $f=bd$, $g=(a+b)(c+d)$. Return $(e+βf,g-e-f)$. This costs three variable multiplications and five additions or subtractions plus the scale. The quartic Karatsuba version splits the arguments as $A+XB$ and $C+XD$ over $z=X^2$. Compute $U=AC,V=BD,W=(A+B)(C+D)$. Return even pair $U+zV$ and odd pair $W-U-V$, where $z(v_0,v_1)=(βv_1,v_0)$. This costs nine variable multiplications, four scales and 25 modular additions or subtractions. These expressions also apply to the Goldilocks binomials.

The rank-seven candidate evaluates at $S=(0,1,-1,2,-2,3)$ and infinity. Infinity returns the leading coefficient. For finite $s$, define $L_s(X)=∏_{t∈S,t≠s}(X-t)/(s-t)$ and $L_∞(X)=∏_{t∈S}(X-t)$. With $m_s=a(s)b(s)$ and $m_∞=a_3b_3$ the degree-six product equals

$$
m_∞ L_∞(X)+∑_{s∈S}m_s L_s(X).
$$

Subtract the right side. The leading coefficient cancels and the difference of degree at most five has six roots. Reduce the seven columns modulo $X^4-β$ once, at compile time. This gives four length-seven dots. The independent check evaluates each monomial identity at seven points. The same construction works over Goldilocks with $β=7$. The timed rank-seven implementation targets the Bear quartics.

In each input the ±1 pair shares two sums. The ±2 pair shares $a_0+4a_2$ and $2(a_1+4a_3)$. This uses four and nine centered adds/subtracts respectively, counting a doubling as one. Evaluation at 3 is a four-term dot with constant weights. Thus the implementation uses 7 variable products, up to 36 constant products in the two evaluation dots and four interpolation dots, and 13 REDCs. Many constants are inexpensive, but the compiler still emits substantial work. Comparing only 7 against 16 ignores that work.

Integer scales admit short exact circuits. With one unit per binary addition/subtraction or left shift, 3 uses $(x≪1)+x$, 7 uses $(x≪3)-x$, and 11 uses $(((x≪1)+x)≪2)-x$. The cost pairs (add/sub, shift) are (1,1), (1,1), (2,2). No odd constant greater than one is a shift. With at most one add/sub, an odd 11 would require $2^k±1=11$, impossible. With three adds alone the magnitude is at most eight. With two adds and one shift, shifting first can yield an odd magnitude only among $2^k±1$, $2^{k+1}±1$ or small constants. Shifting second permits the same odd possibilities, and a final shift is even. This proves minimal total costs 2, 2 and 4 in this single-scale model. The verifier also enumerates all circuits below those costs with shifts 1 through 8. This result gives no global minimum for the combined linear maps of a rank-seven circuit. The hot Bear kernel uses native integer constant multiplies and a quotient correction.

### Centered delayed convolution

Set $R=2^{32}$, $H=(p-1)/2$. Inputs are structure-of-arrays coefficients $a_i,b_j$ representing ordinary values times $R$ modulo $p$ in $[-H,H]$. A group of eight is widened to signed qwords. A product reads the low signed dwords and forms the full signed qword. Masked addition or subtraction of $p$ centers a value in $[-H-p,H+p]$. Centered additions before correction never exceed $2H$ in magnitude. The scalar oracle uses signed 128-bit unreduced convolution, then multiplies by $R^{-1} \bmod p$ before taking the signed remainder. A bound for the whole expression is $(1+3β)H^2(p-1)<2^{127}$.

The usual diagonal at output $k$ is the sum of terms with $i+j=k$ plus $β$ times the sum with $i+j=d+k$. The naive centered quartic envelope $(1+3β)H^2$ exceeds signed 64 bits in both fields. Instead, replace each wrapped right operand by

$$
q(b)=⌊(s b+2^{30})/2^{31}⌋,\qquad t(b)=β b-pq(b),\qquad
s_B=12,\quad s_K=3.
$$

The division is an arithmetic right shift including for negative inputs. The identity $t≡βb$ holds for **any** integer quotient. The dyadic slope serves only to keep the representative small. No rounding error enters the field result. The integer extrema are attained on the endpoints of the cells

$$
[-H,H]∩[⌈(q2^{31}-2^{30})/s⌉,⌊((q+1)2^{31}-2^{30}-1)/s⌋].
$$

Let $U=\max |t|$. For each output $T_k=∑_{i≤k} a_i b_{k-i}+∑_{i>k} a_i t(b_{d+k-i})$, every partial sum is bounded by $B_k=H((k+1)H+(d-k-1)U)$. For a fixed $k$ the index matching is a permutation, so both endpoints $±B_k$ are attainable by selecting the coefficient signs independently. The final Montgomery numerator bound below allows the worst correction independently of $T$, so is conservative.

| Field | $H$ | $U$ | maximum $B_k$ for $d=4$ | $B_0+pR/2$ | Gap to $2^{63}$ |
|---|---:|---:|---:|---:|---:|
| BB | 1006632960 | 1252698797 | 4796333610196008960 | 9119789254619168768 | 103582782235607040 |
| KB | 1065353216 | 1073741823 | 4566720387701800960 | 9142377611257708544 | 80994425597067264 |

Because $(p-1)^2$ is divisible by $R$, $p^{-1}≡2-p$ modulo $R$. Form $m$ as the signed low word of $T(2-p)$ using only the signed low word of $T$. The actual first multiply has magnitude at most $2^{31}(p-2)$. The product $mp$ has magnitude at most $2^{31}p$. Then $(T-mp)/R$ is integral and represents $T/R$ in the field. The gap in the table proves that the entire subtraction fits. The quotient fits the one-correction interval. The four-term dot has the simpler bound $4H^2$ before correction. For rank-seven interpolation the signed numerator $T$ fits by $7H^2$, but subtracting $mp$ before shifting could overflow. Subtract the arithmetic high halves separately, using equality of the low halves. Its absolute quotient is at most $⌈7H^2/R⌉+H+1≤H+p$.

| Quartic schedule | Variable products | Full Montgomery reductions | Other work |
|---|---:|---:|---|
| Eager | 16 | 19 | Three shared scalar scales included, 12 normalized adds |
| Recursive Karatsuba | 9 | 13 | Four shared or internal scales included, 25 normalized adds |
| Rank seven | 7 | 13 | Two evaluation and four interpolation dots included |
| Delayed | 16 | 4 | Three dyadic scale corrections, 12 exact raw adds |

Against 16 product reductions the saving is 75%. Counting all explicit scale reductions as well gives 19 to 7 including the dyadic corrections, a 12/19 saving. The quadratic analog uses two product reductions in place of four, plus one scale. In a model where each output dot is materialized and only scalar-lane reduction maps it to the chosen field representative, one such map per nontrivial output suffices and is required by that interface. There is no architecture-independent positive lower bound on explicit reduction instructions per butterfly. A unity butterfly with sufficient lazy range needs zero. Any stronger count requires a specified representation, output range and set of fused primitives.

### Dot, inversion and arity-four FRI

The four-term dot performs $∑a_jb_j$ with one REDC instead of four. Inversion uses the identity $x_i^{-1}=P_i/P_{i+1}$ with $P_i$ the prefix before factor $i$. Starting with the inverse of the last prefix, emit the product with the saved previous prefix and update the inverse by multiplying by the current factor. Replace every zero with one using a mask, then mask the corresponding answer to zero. This defines a total function with the explicit convention $\operatorname{inv}(0)=0$. Each chunk contains at most 1024 inputs, in 8 chains for the single-vector control and 32 for the four-vector version. The implementation uses three modular products per input plus one Fermat exponentiation per chain. All its products are centered. The exponent scan depends only on $p-2$.

The FRI workload folds an evaluation vector of length $N=4n$ on the unit subgroup to $n$ evaluations. It uses a base-field challenge $α=123456789$. Let $x=ω^i$, $J=ω^n$, $r=α/x$, and $a_j=f(xJ^j)$ for $0≤j<4$. Write $f(X)=∑_{k=0}^3X^k f_k(X^4)$. Orthogonality of fourth roots gives

$$
∑_{k=0}^3 α^k f_k(x^4)=\frac14∑_{j=0}^3 a_j∑_{k=0}^3(rJ^{-j})^k.
$$

The preweighted variant uses $(1+t)(1+t^2)/4$ for $t=rJ^{-j}$ and one four-product dot. The full SIMD path precomputes only the domain powers $x^{-1},x^{-2},x^{-3}$. It forms $E=a_0+a_2$, $O=a_1+a_3$, $F=a_0-a_2$, $D=J^{-1}(a_1-a_3)$. Dot $(E+O,F+D,E-O,F-D)$ with $(1,r,r^2,r^3)/4$. The latter three nonconstant weights and $D$ cost four reductions in both paths. The final four fall to one, so full product reductions go from eight to five, a 37.5% saving. The preweighted saving is 75%. The scalar full control generates weights directly and pays for doing so. All constants are public. Scalar setup multiplies canonical residues below $p$ or shifts a residue by 32. The factored geometric sum multiplies factors at most $p$ before taking a remainder. All such intermediates fit unsigned 64 bits. This experiment excludes commitments, extension-valued challenges and proof verification.
