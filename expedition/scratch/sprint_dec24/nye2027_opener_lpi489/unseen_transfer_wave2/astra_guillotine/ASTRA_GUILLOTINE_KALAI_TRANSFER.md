# Kalai hyperconnectivity on complete multipartite graphs

Audit of [NEON_TRANSFER_STRIKE.md](../NEON_TRANSFER_STRIKE.md), §2. Novelty grades are provisional.

| Claim | Verdict | Novelty |
|---|---|---|
| 1. Four-branch $O(k)$ rank and maximum alternating stress rank | `SURVIVED_SHIP_MATH0` | N2 |
| Corollary 1. Spanning, zero coloops, full rank and odd-dimensional kernel | `SURVIVED_REFINED` | N2 |
| 2. Hermitian parity cure and separation at $t=1$ | `SURVIVED_SHIP_MATH0` | N1 |
| 3. All-$k$ dominance on complete multipartite edge sets | `SURVIVED_REFINED` | N2 |

Kalai's framework and the Crespo Ruiz–Santos bipartite comparison are N0.
N2 concerns the multipartite formulas and comparison beyond those results and the exterior duality of Bernstein et al.
The Hermitian split is elementary. N1 credits its application to the parity witnesses.

## Exact evidence

- The saved independent sweep over primes 524287 and 131071 covered **17,828 direct rank records, 0 mismatches** in $(r_H,r_R,\rho_\Lambda)$ across 16,670 profiles and 11,716 distinct partitions.
- B0/B1/B2/B3 counts were 6,165 / 8,778 / 2,771 / 114. All 11,519 dependent records attained the maximum with full edge support. All 3,102 eligible odd-kernel tests passed.
- **666/666 direct Hermitian systems** passed across the two primes. Separate checks passed for 561 profiles over $\mathbb F_{2^{16}}$, 720,457 integer profiles and 1,029,090 incidence inequalities.
- Specializations witness attainment. Generic upper bounds depend on the proof.

## 1. Rank and corollary

Put $m=N-d$ and $C(x)=\binom{\max(x,0)}2$. Use alternating forms with zero diagonal even in characteristic two.
For $m<2$ the graph is independent. Keep singletons at zero cost and pad missing parts with zeros for branch tests.
Gale congruence preserves rank. When two part spaces span the ambient space, their intersection lies in the radical.
Quotienting it preserves genericity of the remaining spaces and gives the B0–B3 cascade. Only the largest four parts and linear scans are needed.
B0 gives $s=\rho=0$. Otherwise $s=[C(\bar m)-\sum C(\bar a_i)]_+$, $r_H=|E|-s$, and for $s>0$ the maximum is $2\min(\lfloor\bar m/2\rfloor,\bar m-\bar a_1)$.
On the reduced core the isotropic incidence count excludes excess dimension and excludes lower ranks from filling the solution space.
Use strict ratio bounds below the rank cap and equality at the cap. For the auxiliary two-plane argument handle a hyperplane directly, since all other reduced parts then have size one.

**Keep the B0 guard.** The pair correction matched all 432,462 surviving integer profiles. Removing the guard failed on 3,077 proper-part profiles and 97 direct records.
At $K_{4,4,4},d=7$ the triple intersection has dimension two. The pair count gives one stress but direct rank is 48 of 48.
At $K_{3,3,3,3,3},d=11$ the same overcount occurs with one-dimensional triple intersections, whose exterior squares vanish.

Spanning follows by comparison with $C(N)-C(m)$. Merging two parts forces their cross-edge stresses to vanish.
On the reduced core the added cost $xy$ exceeds cascade savings of at most $xy-\min(x,y)$. Part symmetry then excludes coloops when $s>0$.
Full Gale rank for $m\ge2$ holds exactly when $m$ is even, $2n_1\le m$ and $\sum C(n_i)<C(m)$.
For odd $m=2n+1$, $n_1\le n$ and $s\ge2$, the bound $\Delta\ge3$ gives a constant-rank **pencil** after imposing $s-2$ generic two-planes.
A common radical line would yield a quotient Pfaffian with a projective root over the algebraic closure. Thus the full common kernel is $\operatorname{im}P$.
Constant rank need not hold throughout the original space. For $K_6,d=1$ the Gale space admits alternating forms of ranks two and four.

## 2. Hermitian parity

For real $P$, splitting $\Omega[1\ P]=0$ gives the real direct sum of bar stresses and $i$ times $\mathcal H_{d+1}$ stresses.
Row sums determine the real diagonal. Forcing it to zero would lose solutions. The $K_{2,2,2,2},d=3$ control has six real stresses.
Both triangle components descend to the same $2t$-dimensional quotient on the stated witnesses. The imaginary component attains this cap.
Direct elimination over $\mathbb F_p[i]$ confirmed $4\to6$, $8\to10$ and $0\to2$, with component nullities $(0,1)$ at $t=1$.

## 3. Comparison with math0#632

There were 1,252 strict inequalities and zero reversals, including $20<21$ and $139<144$ on the two named examples.
The result compares entire complete multipartite graphs. Weak order on every edge subset would require a further argument.
Put $q=m-1$, $A=n_1$, $L=C(m)-\sum C(n_i)$, $T(x)=C(x+1)$. If $A>q$, #632 gives $s_R=0$.
Otherwise $s_R=\max(0,L,L+\sigma,L+\theta)$ with the triangle omitted for $k=2$. Clearly $s_H\ge\max(0,L)$.
Exterior pair transfers improve $L$ by $C(n_i+n_j-m)$ per pair, independently on a star or on a triangle with no triple intersection.
For the triangle put $S=n_1+n_2+n_3$. If $S\ge2q$, expansion gives $L+\theta=-\sum_{i>3}C(n_i)$. If a pair sum is at most $q$, the star dominates the triangle.
Otherwise for $S<2q$ the triangle score minus its exterior correction is $3S-6q-3<0$.
For the star put $b=q-A$. Its score is $-A+\sum_{i>1}[T(n_i-b)-n_i]_+$. At $b=0$, $L+\sigma=0$.
For $b>0$ only leaves $x>2b+1$ can exceed their exterior correction, by $x-2b-1$ each.
If $L+\sigma>0$, these $h$ leaves cost $\sum(bx-C(b))<bA+T(b)$ since all other leaf costs are nonnegative.
Hence $\sum(x-2b-1)\le A$, covered by the centre deduction. Thus $s_R\le s_H$ and $r_H\le r_R$.

## R4 receipt

Saved `astra_finish_kalai.log` modes `-I -B`, `-I -O -B` and `-I -B -W error` all exited 0 with empty stderr and byte-identical 292-byte stdout in 729 ms parallel.
One fresh `python3 -I -B verify_kalai_guillotine.py` passed the digest comparison and short regressions, including 16 direct pairs per prime. The long campaigns were not repeated.
- Verifier SHA-256 `a741d7b0c4169f905b63dc46cadc9dd69ebd28a21abc68cddd5fb3ac1007a0c5`
- Rank records SHA-256 `599f39666200452f508defdd619c19ae596bef4d2cf07f0771577b4510cee1cb`
- R4 stdout SHA-256 `57dbbea5119f0b67bf74e625ea79136457693eab2aaac25f0445c530804741dd`
