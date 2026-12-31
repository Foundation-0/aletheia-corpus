# SOP-25 × SOP-27 · Second-Witt split and clock–cusp transfer

**Verdict.** The [report](SWARM_W2_UNIFIER_REPORT.md) proves a relative obstruction theory and a common Smith calculation. The absolute three-way classification fails. The allowed variables, the residual presentation and the specified action on the defect module all matter. The [receipt](SWARM_W2_UNIFIER_RECEIPT.md) identifies the verified revision.

## SOP-25 · Recursive why-peel

1. **Why is division by $p$ well defined?** The reduced equation holds, so the error lies in $pR$ for $R=\mathbb Z/p^2$. The identification $pR\simeq k=\mathbb F_p$ records the error without a choice of integer representative.
2. **Why a cokernel?** Products of two corrections vanish since $(pR)^2=0$. At a fixed external parameter the attainable errors form exactly $b+JU$. Zero belongs to this coset iff $[b]=0$ in $V/JU$. This rests on a square-zero extension with a specified affine space of allowable corrections.
3. **Why does the choice of unknown matter?** At full return $T^a\equiv I$, changing a vector by $pu$ adds $(\bar T^a-I)u=0$ after division. Changing $T$ by $pH$ inserts $H$ in each of $a$ positions. Those two derivatives describe different variables. Quotienting by both tests existence with the operator free to vary. The residual matrix alone cannot specify which variables are allowed. The same distinction applies to B and D, both of which have distinguished integral models.
4. **Why can a flip evade a detector?** Correcting lifted factors preserves their individual reductions. An ordinary flip changes the binary factors while preserving their tensor sum. Their partial derivatives can therefore change. For carries 73 and 8 the tangent dimensions are 11 and 12 in dimension 12. The cokernels have different dimensions. The common carry belongs to just one image. If a term disappears, its derivative block disappears with it.
5. **Why are two escape mechanisms insufficient as exclusive labels?** The classes at two presentations live in separate spaces. Each has a zero locus in a common parameter space. The difference of these loci counts directed switches by §1.4. In the one-equation example of §1.3 either change alone works. In the two-equation example of §1.4 both changes are required.
6. **Why does the clock law transfer?** At an odd ramified prime the fourth power removes the scalar and leaves one length-two residual unipotent block. Translation gives a longer block of the same kind. For $2\le n\le p-2$ the tail $L^{p-1}/p$ reduces to a positive power of $\bar L$ times a commuting matrix. A cyclic vector makes that matrix a polynomial in $\bar L$. Thus $T^p-I=pL$ times a unit. The single block gives a unit minor of order $n-1$ and the determinant supplies the remaining valuation.
7. **Why two boundary formulas?** At $n=p-1$ the tail can have a scalar part. With $g=(\Phi-\chi)/p$ we have $T^p-I=pL g(L)$. If $g(0)$ is a nonunit then $\chi(0)=p(1-g(0))$ has valuation one, reducing the computation to powers of $t$ in the cyclic algebra. At $n=p$ the tail can be nonintegral. The relation $(\chi,h)=(f,h)$ with $h=(f-\chi)/p$ makes the cokernel computable on the fixed algebra modulo $f$. Its additive decomposition, including the off-diagonal entry $C$, gives the exact length. Simply treating the two factors of $f$ as coprime over $\mathbb Z_p$ would fail since $\Phi(0)=p$.

## SOP-27 · T1–T4 false-bedrock sieve

### T1 · Finite-range stress test

The primary program checks 3,024 ordered distinct pairs sharing a specified factor across all three modes in $(2,2,3)$, including zero-producing outputs. The proof of minimum bit switch length uses the tensor projection in §2, valid in all dimensions. The 6,400 integer identities verify the R63 endpoint. The shortest-distance census belongs to ASTRA121.

The supplement checks 180 short-block Smith comparisons, 1,728 comparisons at size $p-1$, 6,144 boundary lengths at size $p$, 1,024 boundary age shifts, and 5,844 annihilator tests across the three ranges. It exhausts the $3^9$ mod-nine lifts. These counts include finite samples with repetitions.

For each listed clock, the supplement loops through all four entries of $H$ in $\{0,\ldots,p-1\}$. For each $M+pH$, multiply from the identity $\pi$ times modulo $p^2$, subtract the identity and divide by $p$. A nonzero determinant modulo $p$ gives rank two, a zero matrix gives rank zero and all other cases have rank one.

| $(m,p)$ | $\pi$ | Rank 0 | Rank 1 | Rank 2 |
|---|---:|---:|---:|---:|
| $(1,5)$ | 20 | 0 | 625 | 0 |
| $(2,13)$ | 28 | 169 | 0 | 28,392 |
| $(1,11)$ | 10 | 121 | 2,420 | 12,100 |

The third row refutes extrapolation from inert examples to all unramified matrices. The proof is the centralizer calculation in §3.2. At $n=p-1$, compare $\chi=\Phi$ and $\chi=\Phi-pt$. Their determinant valuations agree but only the first gives exact order $p$. At $n=p$ take $L=N+p e_{p-1,0}$. Since $L^p=pI$, the first carry is invertible, contradicting the short-block prediction.

### T2 · Basis and Teichmüller representative swaps

Coordinates $u'=Au$, $v'=Bv$ carry $(b,J)$ to $(Bb,BJA^{-1})$, inducing an isomorphism of cokernels. In a return problem simultaneous integral conjugation conjugates the carry and preserves the Smith list. Conjugation by $I+pH$ gives no first carry change at full return because $[H,\bar T^a]=0$. A tensor basis change must carry the integral target as well. Replacing its transform by canonical bits could change the input.

For $k=\mathbb F_p$ the Teichmüller representative of $x$ is $\hat x^p\bmod p^2$, independent of $\hat x$. Indeed adding $pu$ leaves the $p$th power unchanged, and the result reduces to $x$. Repeating the operation therefore fixes it. Changing unknown representatives adds $Ju$ to $b$. At $p=2$ canonical bits already give these representatives. Changing the **operator** entry $2$ of $M$ at $p=13$ to $2^{13}\equiv80\bmod169$ changes its carry at 28 from zero to
$$
 \begin{pmatrix}10&3\\3&3\end{pmatrix}\pmod{13}.
$$
The determinant is $21\not\equiv0\bmod13$. This directly falsifies invariance under recanonicalizing the external data. The supplement checks this substitution and the change to $m=15$.

### T3 · Dual and cotangent comparison

The dual of the chosen two-term presentation is $V^*\xrightarrow{J^*}U^*$. Its left kernel pairs perfectly with $V/JU$ by evaluation, by extension of a basis. A failure is equivalent to some $\ell J=0$ with $\ell b\ne0$. The parameter response vanishes iff every left-kernel functional, including those vanishing on $b$, kills $D$. A failure survives all parameter choices iff some $\ell$ kills both $J$ and $D$ and detects $b$, by separation from $JU+DP$.

In polynomial coordinates the map sends each equation symbol to its differential at the residual point. The symbols can have relations. For example adjoining a duplicate equation adds a kernel direction in the dual presentation and leaves liftability unchanged. The difference of the two equation symbols pairs to zero with the duplicated residual. This distinguishes the selected complex from a claim that it intrinsically computes the entire cotangent complex.

For a flip the intersection of the two dual kernels is $(I_s+I_t)^\perp$. Both obstructions can survive without a common detector. Take the two coordinate axes in $k^2$ as correction images and common carry $(1,1)$. The all-ones witness for the actual mask 73 instead disappears at a full-image endpoint.

Under the trace pairing $\operatorname{tr}(YX)$ the transpose of $H\mapsto\sum N^iHN^{p-1-i}$ sends $Y$ to $\sum N^{p-1-i}YN^i$, the same sum after reindexing. Its kernel consists exactly of $Y$ with $\operatorname{tr}(YN^j)=0$ for $p-n\le j<n$. For $n\le p-2$, $Y=e_{1,0}$ reads the leading superdiagonal 1 of the translation carry and kills the derivative image. At $n=p-1$ and $n=p$ that test fails because $N$ itself is attainable as a derivative. This separates survival of the matrix obstruction from variation of its representative.

### T4 · Certificates and rejection decisions

| Proposed foundation | Decision | Certificate or failure |
|---|---|---|
| Relative gauge descent | TRUE_BEDROCK for the specified affine fiber | Attainable coset and perfect dual pairing, §1 and T3 |
| Clock–cusp transfer | TRUE_BEDROCK for one block of size $2\le n\le p-2$ | Integral unit factorization and residual unit minor, §5 |
| Larger blocks | TRUE_BEDROCK with separate formulas at $p-1,p$ for odd $p$ | Cyclic basis, valuation of the Eisenstein relation and exact kernel count, §§5.1–6 |
| Three disjoint intrinsic classes | FALSE_BEDROCK_SUSPECT, refuted | $2x+\lambda$ admits both escape routes |
| Every unramified lift has rank zero or two | FALSE_BEDROCK_SUSPECT, refuted | Split-prime rank one in T1 |
| Residual rank determines higher Smith data or the conductor identity | FALSE_BEDROCK_SUSPECT, refuted | Vary $\det L$ at fixed $\bar L$, or use the two mod-nine lifts |
| Annihilator test | TRUE_BEDROCK with the specified action $z=T-I$ | The cyclic generator and monic polynomial divisibility in §7 |

These certificates apply under the stated hypotheses. They give no historical priority claim and no equivalence of the four source theories.
