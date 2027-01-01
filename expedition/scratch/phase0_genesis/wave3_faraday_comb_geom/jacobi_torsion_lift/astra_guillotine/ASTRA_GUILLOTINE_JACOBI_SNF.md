# Jacobi–SNF audit

## Theorem 1 · SURVIVED_SHIP_MATH0 · N0
Over $R=\mathbb Z_{(q)}$ with $q\nmid m$, $G^{-1}=m^{-1}G^t$. Write $G=[A,B;C,D]$.
From $GG^t=mI$, $[I,0;C,D]G^t=[A^t,C^t;0,mI]$ in block notation.
Clear $C$ on the left factor and $C^t$ on the product by row operations over $R$.
Thus $I\oplus D\sim A^t\oplus I$. Transpose preserves square Smith data, including zeros.
This proves equality of free ranks and all local torsion factors even for singular blocks.
For independent row and column cuts the same proof gives $\mathrm{coker}(A)\cong\mathrm{coker}(D^t)$.
Omitting the transpose fails for the first $1\times2$ corner of $I_3$ (free ranks 0 and 1).
At the excluded prime 2, complementary Sylvester $H_4$ blocks have Smith lists $(1)$ and $(1,2,2)$.
All 135,424 ordered cuts across four stress matrices passed the corrected comparison.
Principal pair counts for $Q^-,Q^+,C_{12},C_{14},C_{18}$ were 512, 32,768, 2,048, 8,192, 131,072.
Maximal orders away from $m$ were 5, 5, 81, 162, 5,200. The last census checks sample feasibility only.

## Theorem 2 · SURVIVED_REFINED · N1
**Tower — SURVIVED_SHIP_MATH0.** In vector dimension $2k$, lift the pairing by the quadratic character.
For odd $p$, summing over projective points gives $G^tG=p^{2k-1}I$ for W and $p^{2k-2}I$ for either quadric.
For W, distinct functionals are independent, so character products sum to zero.
For quadrics, fixing one nonzero pairing to 1 leaves $2k-2$ free coordinates by hyperbolic splitting.
For two independent isotropic vectors, fixing both pairings nonzero gives constant fiber size.
For an orthogonal pair solve one linear equation in the dual coordinates of a Witt basis.
For a hyperbolic pair the residual even-dimensional form represents every nonzero value equally often.
Thus character cancellation kills cross terms. At 3, skew/symmetric signs give the claimed negative/positive squares.
Ranks are $2k$ since the points span (add a hyperbolic pair to cancel any residual norm).
Exclude the empty anisotropic plane. Verified through $k=3$ at 3.
**Unrestricted prime uniqueness — FALSIFIED_COUNTEREXAMPLE.** At 5 the character weights are 125, 25, 25
for W, $Q^+,Q^-$ in dimension four, with ranks 10, 9, 9. At 7 the weights are 343, 49, 49.
Only at 3 does the odd-prime character equal the centered residue lift. Centered tests fail at 2, 5, 7.
**Cap — SURVIVED_REFINED.** For rank $r$ the maximal minor gcd is at most $p^{er/2}$ by the operator norm.
At least $\max(0,r-\rho_p)$ Smith factors absorb $p$, so $e=2$ bounds prime-free order by $p^{\min(r,\rho_p)}$.
At 3 and ambient rank four this gives 81. Both dimension-four quadrics attain only 5 across 66,560 subsets.
The sole odd prime away from 3 follows from the census. The bound alone cannot isolate 5.
**Tower-wide 81 — FALSIFIED_COUNTEREXAMPLE.** In $W(3,3)$, mask `0xc91f09172f` in verifier order
has ternary rank four and Smith list $(1^4,3^{14},48^2)$, giving 256. Dimension-six quadric examples give 125 and 85.

## Theorem 3 · SURVIVED_REFINED · N1
In $\mathbb F_{27}$ take $t^3=t+1$ and pair $(t^{-2i},t^{2i})$ by $\mathrm{Tr}(xy'-yx')$.
The 13 lines yield half-row $(+,-,+,-,-,-)$ and $G^2=J-13I+2P$ for the Paley character matrix.
Exactly four of 64 signings have ternary rank six. They are dilates, with the $P$ sign reversed by nonsquares.
Since $P^2=13I-J$ and $\mathrm{tr}(P)=0$, the nonzero square eigenvalues are $-13\pm2\sqrt{13}$ six times each.
Full Smith list $(1^6,3^4,39^2,0)$ gives cokernel $\mathbb Z\oplus(\mathbb Z/3)^4\oplus(\mathbb Z/39)^2$.
Each order-12 Pfaffian has magnitude 351, with $351^2=117^3/13$.
All 8,191 nonempty blocks passed the independent Pfaffian-square comparison (deletion gcd for odd sizes).
Maximum 3-free Pfaffian divisor 13. Nontrivial away-from-3 groups are $(\mathbb Z/q)^2$.
For $q=5,7,11,13$ the respective counts are 715, 663, 78, 14.

## Novelty scope
N0 reflects standard block equivalence and [Gustafson’s nullity precedent](https://www-math.mit.edu/~gs/papers/IRS.pdf#page=4).
Jacobi's determinant identity alone loses singular Smith data. N1 credits the specific applications and census.
[Character-based weighing constructions](https://doi.org/10.1007/s10801-024-01346-7) have precedent. No N2 priority claim.

## R4 receipt · Python 3.14.8
AST scan found zero float literals, float references, true divisions or asserts. All stderr streams were empty.
`python3 -I -B` 5176 ms, `python3 -I -O -B` 5402 ms, `python3 -I -B -W error` 5233 ms. All RC=0.
Each stdout matched the original unoptimized census byte for byte (3,573 bytes). Paley translation orbits preserve both blocks.
`sha256sum` for the verifier and common stdout
```text
667974cf4367229b4796972d1ee18bc4d8d96b8b97e2a417d253894988611bf2  verify_jacobi_snf_guillotine.py
977b219d59b9790a948ee56e96e620921beaf523a55289b2d9f0936fcc933f00  stdout
```
