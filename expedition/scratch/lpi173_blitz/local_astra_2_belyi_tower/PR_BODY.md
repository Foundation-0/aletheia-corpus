# The first prime-power ambiguity in Belyi–syzygy towers

Two connected three-point examples of degree 18 agree on every prime-power fixed-space count, fibre by fibre. Yet at orders $(6,1,1)$ one has quality $54/53$ and the other $54/55$.

Their fibres over zero are $A=(2,3,3,10)$ and $B=(1,5,6,6)$. For a list of local indices $X$, let $C_X(m)=\sum_{e\in X}\gcd(e,m)$. The translation by $m$ on these cycles fixes $C_X(m)$ independent coordinates. The same count divided by $m$ gives the reciprocal cost of the transported exponents.

$$
C_A(m)-C_B(m)=4\bigl(\mathbf{1}_{10\mid m}-\mathbf{1}_{6\mid m}\bigr).
$$

The separate prime-power counts recover how many indices contain each prime power. They lose the association between primes on a single cycle. **This is the first such ambiguity at fixed degree**, and the only one through degree 18 up to reordering and interchange.

After postcomposition by the power $t$, a single additional measurement at $6t$ suffices to recover the original partition throughout that degree range. For the exceptional pair at orders $(m,1,1)$, the strictness decisions differ exactly when $m/\gcd(m,t)=6$. The signed surpluses remain $+1/3$ and $-1/3$ at every such order.

## The general bound

For $n$ marked fibres with orders $m_i$ on a degree-$D$ cover from genus $g$ to genus $h$, let $R$ count ramification with multiplicity away from the marked fibres. Let $b$ count marked preimages whose local degree is not divisible by its prescribed order. The numerical Riemann–Hurwitz identity implies

$$
D\left(2h-2+n-\sum_i 1/m_i\right)+R\le 2g-2+b.
$$

Equality holds precisely when every local degree above a mark equals its prescribed order. The proof separates two nonnegative contributions whose vanishing forces the two opposite divisibilities. It also tracks the correction through arbitrary refinements of a fibre.

## Verification

The study lives in `studies/belyi-syzygy-towers/`. Run `./verify.sh` there to compile the eight modules, audit all 64 theorem dependencies, replay from imports and in fresh environments, and compare three isolated oracle runs. The oracle independently follows permutations and searches valuation orders. It exhausts all 1,596 partitions through degree 18 and checks 60 connected lifts.

The formal results concern finite shifts, ramification data and rational certificates. The numerical genus formula is a hypothesis for general covers. The proofs supply neither an arithmetic height estimate nor a finiteness theorem for integral solutions.
