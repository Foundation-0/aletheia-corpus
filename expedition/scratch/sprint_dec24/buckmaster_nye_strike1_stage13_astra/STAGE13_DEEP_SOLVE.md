# Stage 13 · What a CPU certificate has to prove

**31 December 2026 snapshot · Result for the original independent verification: NOT YET.**

The reproducible result here is a signed-front verifier, a second exact inertia verifier, an Init-only Lean proof and a finite decision procedure for a class of uncertain bordered forms. On one four-coordinate family, **every positive choice of weights in the usual entrywise row lowering fails**, while four rational sign tests suffice. For one of its corners the natural order fails at 90 and 180 fractional bits. Moving the free coordinate first succeeds at 90. This separates three mechanisms experimentally and algebraically.

The Julia text records a failure to establish **a matrix bound**. It says explicitly that the elimination itself ran only on constructed data. It does not identify a failed inequality, algorithm, cell, matrix, enclosure, precision or front. The implementation and trial traces are absent. Assigning these observed synthetic mechanisms to that trial would go beyond the evidence. No Stage 13 condition has been added to the count. A CPU proof of the actual certificate and a numerical value for its total free dimension remain open here.

## 1. Evidence and notation

Paths below are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos/`. The original clones in `../portals_dec31_emad_buckmaster_headliner/clones/` relative to the output directory have matching Git heads.

| Prefix | Fresh checkout · matching original | Git HEAD |
|---|---|---|
| N | `navier-stokes` · `buckmaster-ns` | `04d6f97e4a3092e2ab0f210a319eb97b551068ee` |
| J | `navier-stokes-certificate-julia` · `buckmaster-julia` | `bac1631c821ddbb3dafb06a998a53a7ec4346fa5` |
| A | `navier-stokes-certificate-audit` · `buckmaster-audit` | `4fa14c1f263d4cc78788d9670fef7dda10a5b2da` |

**P** means `N/certificate/nsorbit/`. **L** means `N/lean/CellLayerChallenge.lean`. **Paper** means `N/paper/finite-time-blow-up-navier-stokes.pdf`, especially pp. 62–65 and 81–83. Plain file names for the two Python verifiers and the Lean module refer to this output directory.

* Both scripts independently recompute the sorted hash-of-hash-lines of the 153 Python, CU and CUH sources, `975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142`. The first also checks the two trees file by file. The L digest is `1f62bd1c177a662a96f1a9c642d839c743f0082d58ab51ab0e13439b64244943`, matching J/README.md:59–61.
* N/README.md:36–49 reports the original eight-H200 PASS with double pairs and Arb through FLINT. The digest `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` names the **list** of data files. We did **not** download or run the 1,362,896,250,880-byte (about 1.4 TB) Hugging Face archive. The local harvest has its README and part checksums. The archive contains 80,670 files. See `../buckmaster_ns_full_t0/{T0_HARVEST_RECEIPT.md,hf_certificate/README.md}`. No sample from the unpublished Julia trial was found. The numerical experiments here use synthetic rational data.
* J/STATUS.md:6–9,31–59 and J/README.md:9,51–78,94–100 distinguish counts, trials and constructed data. The 328 were carried forward from earlier versions. Another 33 await comparison in a later unfinished version. The 866 include 22 base-point conditions. J/status/stages.toml:15–17,50–184 gives 14 remaining in Stage 6 and 524 in Stages 7–14, total 538. The verbatim local status text for these stages and key source fragments are in the appendix.
* The analytical context is a rotating discretely self-similar profile with $W(s+P,y)=R W(s,R^{-1}y)$, $\partial_s W+W/2+(y\cdot\nabla)W/2-\Delta W+(W\cdot\nabla)W+\nabla q=0$ and $\nabla\cdot W=0$. N/lean/Challenge.lean:47–61 requires nontriviality, velocity derivative bounds $C(1+|y|)^{-1-j}$ for $j=0,1,2$ and a pressure gradient bound $C(1+|y|)^{-3}$. Paper (1.4),(1.6)–(1.7) gives the $-1/4$ exponent for $\|\nabla u\|_2$ in space and $\|u\|_{H^1}$ on the torus. The profile velocity prefactor has exponent $-1/2$. N/lean/README.md:51–53,85–101 states the scope of the formalization. The fractional specialization $501/500$ in N/lean/FractionalCellSystemChallenge.lean:4100,4441–4448 is separate.
* A/RESULTS.md:5–11 describes $W^q=W_0+\sum_{i=1}^{48}q_iW_i$, the surrogate $W^s$, adjoints and forces. N/lean/CoerciveChallenge.lean:507,574–592 supplies the density, azimuthal gain and stretch statements. At $|n|\ge2$ the gains multiply squared velocity and squared first derivative by $(|n|-1)^2/r^2$ and $(|n|-2)^2/r^2$ respectively. See also N/lean/ExtendedCoerciveChallenge.lean:367,484,629 and N/lean/NOTICE:7,13,17. These challenge files contain statements with placeholders. N/lean/Solution.lean and its library carry the proofs. The data remain external. The original package uses Lean 4.33.1 with Mathlib, distinct from the standalone 4.37.1 proof below.

## 2. The actual finite test

### Indexing and dimensions

The numbers 48, 96, 65,536 and $b$ have different meanings. Write $k_0=48$ for the instance parameter count, $n$ for a front order and $k$ for its pivot count.

| Object | Exact information | Evidence |
|---|---|---|
| Mesh | 2,548 cells, blocks $\ell=0,\ldots,78$, maximum $J(K)=31$, $\sum_K(2J(K)+1)=44,716$, degrees 9 and 11, ten credits | A/LIMITS.md:15–28. These are reported data facts. N/certificate/README.md:13–16 defines activity and parts. |
| Global leaf | Two real binary64 arrays $H,L$, each $96\times96$, diagonal in order $\kappa_0,\ldots,\kappa_{47},\zeta_0,\ldots,\zeta_{47}$ | P/cells/global_leaf.py:48–82, P/count/count.py:152–184 |
| One front | Hermitian $n\times n$, factor $n\times k$, separator $(n-k)\times(n-k)$. The symbolic loop also permits $k=0$ joins. | P/checks/fronts_exact.py:89–125, P/elimination/numeric.py:318–341 |
| Dense and packed | Dense $0<k\le\min(n,65536)$, default block 512. Packed defaults include 16,384 pivot rows, 65,536 X rows, 16,384 Schur rows, 32,768 Schur columns, tile and panel width $8192$ real or $4096$ complex, $0<k\le n$, factor bits $\le92$. Dynamic tiling can override the defaults. | P/elimination/factor.py:148,650–671,893–904,1178–1193, P/elimination/numeric.py:75–108 |
| Size checks | Tree order $\le70,568$. Each tree front satisfies $(n-k\le65,536\ \lor\ k\ge5,723)\land n<2^{18}$. Real join order $\le152,642$, complex join checked separately against 152,642. | P/checks/clauses.py:810–823,906–914, P/checks/side_conditions.py:469–494,656,729–739 |
| Reported large fronts | Block pivots up to 34,731. Complex final $k=13,346$ with $n$ up to 79,386. Real $(n,k)=(76,080,46,335)$ and $(152,642,28,307)$. | A/LIMITS.md:22–23, from preparation. No inference that distinct maxima coincide. |
| Pass buffer | The audit treats 65,536 rows per pass as a coordination assumption. Bounds for the real final system and the 81 complex fronts are 13,056 and 39,936 respectively, at most 8,960 for a complex pass on the eight cards. | A/ASSUMPTIONS.md:37, A/LIMITS.md:7,23, A/Audit/Common/Assumptions.md §8 N27(f) |

The exact instance values are $c=3/50$, $w_0=39/50$, $t=1000$, $\mu=1$, $c_\mu=1/10$, $\tau=400$, $m=19$, $k_0=48$ (P/checks/clauses.py:18–26,334–349). Distinguish $\mu$ and the global-leaf parameter `mu_kappa`. P/count/count.py:70–90,136–143 requires $0<c\le c_{\rm low}=c_{\rm form}-dc\le c_{\rm form}$, $dc\ge0$ and $0<\mathrm{envelope}_\ell\le\tau_\ell\le\tau(1+2^{-19})$. L:5195–5201 has the looser row maximum $400(1+2^{-18})$. A/LIMITS.md:24 reports maximum $7036877936203609/17592186044416$. These are row weights, separate from the signed pivot shift.

With $\pi_-=314159265358979/10^{14}$, the diagonal of $H+L$ is bounded above by the negatives of

$$
c_{\rm form}\mu_\kappa^2/(4\pi_-)+\sum_K \upsilon_b e_b+
 \tfrac14\sum_K(e_X/\gamma_o+x_D/\gamma_D),\qquad
 1/(4\pi_- t)
$$

on $\kappa$ and $\zeta$ respectively, skipping zero numerators as in P/count/count.py:162–184. The abstract global form is L:5022–5028,6536–6539. The 48 $\kappa$ coordinates are slaved. The free kinds are $\zeta$, port $\eta$, real port and copy. Plane and tie variables have other roles (P/assembly/final_map.py:13–22,42–58). The global leaf alone has 96 negative diagonal entries under these positive budgets. Its signs are **not added** as 96 pivots to the final count.

### What the code calls `n_neg`

P/assembly/final_system.py:318–320,589–617,678–716 accumulates

$$
t_{\rm signed}=t_0+2\sum_{\ell>0}t_\ell+2t_C+t_R,\qquad
b=f_0+2\sum_{\ell>0} f_\ell+2f_C+f_R.
$$

Here $t_\ell$ includes tree and leaf signs, $f_\ell$ counts free coordinates eliminated inside leaves. Both leaf counts must vanish in P/count/tree_stage.py:312–319. $C,R$ are the complex and real final sweeps. Complex negative columns produce two **real** loss functionals. P/assembly/index_checks.py:1547–1581 recomputes $b=b_0^{\rm free}+k_0+2|\mathrm{allPorts}|-|\mathrm{set(allPorts)}\cap\mathrm{realPorts}|+2|\mathrm{copies}|$. P/checks/free_count.py:42–123 and P/checks/free_count_stage.py:11–20 give the independent ID-union count. With the zero-copy test in P/checks/clauses.py:810–813 the exact required integer has the expression

$$
\boxed{b=48+N_{\rm real\ global}+N_{\rm block\ 0}+2N_{\rm complex\ ports}.}
$$

The latter three counts require the actual used port IDs. A/checks/records/run_numbers_20261231.txt:1–5 reports **75,799 port files**. A file can carry several IDs and an ID can recur across cells. Neither that file count nor any front order determines the cardinality of the union. No numerical $b$ or minimum observed residual slack was located in the supplied sources. Obtain them from the hashed run's assembly / count / free_count records and per-front logs, or reconstruct them. P/count/assembly.py:152–162 even prints the two integers. P/count/count.py:242–269 records `dim_free`, `n_neg`, residuals and shift.

P/count/count.py:50–67 and P/final.py:256–257 demand equality of the signed count and the independent dimensions, with $b\ge48$. The outcome code refuses an undershoot or index mismatch, fails an excess when the index agrees, and requires the remaining checks for PASS. The mathematical bound only asks for at most $b$ loss columns. A/Audit/assembly/final_system.md:251–268 explicitly distinguishes a bound on the **nonpositive** dimension from exact strict negative inertia. This distinction determines the solver below.


### From a cell to the last root

The production DAG is P/driver/stages.py:37–94. The Julia numbering groups mathematical obligations differently. The nearest production sequence is `leaves → tree_parts → trees → global_leaf → exterior → assembly → count`, with separate weight, credit, conformity, front, free-count and final checks.

1. **Inside the cell.** Paper D.4 already proposes approximate inverse factors and a posteriori bounds. P/cells/elimination.py:165–201 equilibrates, tries Cholesky, builds $J$, checks no Cholesky failure and $0\le\eta<2^{-20}$ for $JHJ^*-I$, and subtracts a Gram product with factor $1/(1-\eta)$. The row multiplier inverse at :210–216 requires excess $<10^{-6}$. At :275–299 the general test requires refinement enabled or all errors $<10^{-6}$. The assigned multiplier path at :458–478 uses $\max(0,\mathrm{norm}(1+2^{-40})-1)<10^{-6}$ and fewer than 8,192 rows, with an extra $2^{-36}$ reserve. This last upper estimate alone need not prove invertibility. At :519–540 the small-error path uses $\eta<10^{-17}$ with a $1+2\eta$ deduction, otherwise it invokes the local front routine and requires no raised pivot. See also P/cells/block_leaves.py:374–375 and P/cells/block_zero.py:416–417.
2. **Local loss.** P/arith/front.py:22,258–260,380–408 uses a default $10^{-21}$ and compares pivot row bounds with **$\le$** there. For $s=1+2^{-30}$, $R$ rounds and $a$ added terms, its expression is $s[(1+2^{-51})\,\mathrm{resid}_i+2^{-104}(R+2a)(\mathrm{magnitude}_i+(R+1)n)]$. P/arith/front.py:455–480 forms a point lower matrix from a ball, subtracting a diagonal charge $\max(2^{-600},w_i(S_{0i}+2^{-103}aS_{1i})s^2)$ with inverse weights in the sums. This converts a radius into an irreversible loss for that choice of lower matrix.
3. **Tree.** P/elimination/symbolic.py:35–85 tracks multiplicity, marks retained IDs and only makes a pivot ready after its incidences arrive. P/count/tree_stage.py:70–84,183–198,281–337 joins parts, checks the kept list and leaf total, requires zero negative and free counts inside leaves, `result["sur"] < SHIFT`, and each nonempty pivot front below its own shift. The individual negative counts must sum to the reported tree count. P/elimination/numeric.py:285–365 dispatches dense or packed, handles zero-pivot gathers and records $(f,n,k,t,\mathrm{sur},p,\mathrm{margin})$.
4. **Shift and precision.** P/count/tree_stage.py:26,195 and P/count/assembly.py:23–26,125–158 set $p_0=\mathrm{binary64}(10^{-19})=2076918743413931/2^{114}$ and group bounds $[0,1]$. P/elimination/numeric.py:28–30,103–108,307–354 sets 90 bits, margin retry threshold 19, and multiplies the shift by 100 on a surplus fault while $p<10^3p_0$. The nominal sequence is $10^{-19},10^{-17},10^{-15}$. Binary64 uses `0x1.d83c94fb6d2acp-64`, `0x1.70ef54646d496p-57`, `0x1.203af9ee75615p-50`. The last equals the rounded $10^4p_0$ and is one ulp below the literal `1e-15` cap. A retry does not waive the tree aggregate test. Fault-word retries increase a scaling margin by three. These integer margins are distinct from a spectral gap.
5. **Signed residuals.** P/elimination/factor.py:1130–1175 forms the packed bound $s[(1+2^{-51})r_i + 2^{-104}(R+\#\mathrm{forms}+1)10(1+\mathrm{cx})n]$. It checks flags, checksums, finiteness, the optional vector test $\le1$, and **strict** $\mathrm{sur}_i<p$ on pivots. The outgoing loss includes a grid charge. At :1274–1298 the dense expression uses the local rounds formula with `r0` and an extra assembly term where supplied. It subtracts retained losses. The optional vector denominator adds $n2^{-98}$. These are expressions evaluated by the source under its arithmetic assumptions. A CPU proof must independently bound its own operations.
6. **CUDA details.** P/elimination/kernels/factor.cu:244–274 packs three words per component, pads, and conjugates the imaginary component where requested. At :280–309 the residue reconstruction passes a bound $2^{2B}(1+2^{-40})$ at bit parameter $B$ and sets fault bit 2 on failure. At :332–371 the lower triangle is permuted with conjugation, exponents outside $[-600,600]$ trigger a fault, and the finite-size and pair checks feed bit 4. P/arith/kernels/front_kernels.cuh:439–497 uses $64\times256$ tiles, upward operations on absolute real and imaginary parts, and counts the diagonal only once. A/ASSUMPTIONS.md:12–41 and A/Audit/Common/GapMixed.lean:6–20 specify the trust boundary.
7. **Final join.** P/count/assembly.py:125–158 requires every block, the matching shared data, global leaf and plane credits, index PASS, complex then real phases. P/assembly/final_system.py:452–474,533–550,581–604,678–716 checks pivot coverage, retained keys and partner identifications, each front once with its own strict test, and nothing at the real root. P/count/count.py:50–67 requires finite residuals, $0<\delta\le10^{-15}$, $0\le\mathrm{sur},\mathrm{surComplex}<10^4\delta$, $\mathrm{eps}=0$, positive map count, all trees and matching indices. The assembly driver fixes $\delta=p_0$. The final summary threshold cannot replace the individual tests.
8. **What was sampled.** P/elimination/block.py:26–27,158–179 and P/elimination/numeric.py:318–339 dump selected dense fronts up to order 2,600, at most two per sign class per sampler, selecting every eleventh eligible index for the nonnegative class. P/checks/fronts_exact.py:31–41,89–181 decodes exact dyadics, reconstructs the block mask, row scalings and $F\Sigma F^*$ with integer products. For the residual after subtracting the stored complement it asks for real diagonal minus off-diagonal absolute real-plus-imaginary row sum $>0$ on pivots and $\ge0$ elsewhere. This sample check is separate from the unpublished Julia sample. P/checks/selftest_stage.py:3416–3469,3515–3523 also has its own synthetic $n=2000,k=1400$, tile 1024, block 512, with $10+30$ pivot negatives and 20 tail negatives. Those counts have no bearing on the real $b$.

## 3. Which failures can actually be proved?

### A minimal dependence counterexample

Use exact interval endpoints throughout. With a shared $u\in[1,2]$ and $h=1/2$, let

$$
A(u)=\begin{pmatrix}u&u\\u&u+h\end{pmatrix}.
$$

The ordinary interval second pivot lies in $[1+h,2+h]-[1,4]/[1,2]=[-5/2,2]$. Yet $x^TAx=u(x_1+x_2)^2+h x_2^2$ and the congruence with columns $e_1,e_2-e_1$ gives $\mathrm{diag}(u,h)$. No increase in working precision repairs the independent treatment of the repeated $u$. This is minimal for elimination of a nonempty pivot followed by a sign check. If one discards the shared parameter and takes the full entry box, the corner $a=1,b=2,c=3/2$ is genuinely indefinite.

### A minimal independent symmetric interval box

For $0<h<1$ use just one uncertain diagonal $a\in[1/2,1]$ and put

$$
B(a,h)=\begin{pmatrix}a&1&1\\1&2+h&2\\1&2&2+h\end{pmatrix}.
$$

After the first pivot, $z=2-1/a\in[0,1]$ and the exact remaining matrix is $hI+z\,\mathbf1\mathbf1^T$. The exact last pivot is $h(h+2z)/(h+z)\ge h$. The interval update gives $[h,h+1]-[0,1]^2/[h,h+1]=[h-1/h,h+1]$. The lower endpoint demands $z=0$ in the diagonals and $z=1$ in the off-diagonal. At $h=1/2$ this is $[-3/2,3/2]$. The entire family dominates $B(1/2,h)$, whose form is $\tfrac12(x_1+2x_2+2x_3)^2+h(x_2^2+x_3^2)$. This one-sided reduction solves all parameters at once.

For a $2\times2$ symmetric box with independent entries, uniformly SPD and positive first pivot, the minimum second pivot is $\underline c-\max(|\underline b|,|\overline b|)^2/\underline a$. It is attained. Exact natural interval evaluation of this lower endpoint cannot falsely lose positivity. This proves the order-three minimality under those hypotheses, excluding finite-precision rounding and zero-pivot indefinite cases.

### A stronger obstruction, even to optimal weighted row lowering

Let $M$ be real symmetric of order three with diagonal $3/2$ and three independent off-diagonals in $[3/4,5/4]$. Write $v=e_1$ and

$$
A(M)=\begin{pmatrix} M-vv^T & v\\v^T&-1\end{pmatrix},
\qquad q(x,y)=x^TMx-(y-v^Tx)^2 .
$$

The midpoint Schur block is $\tfrac12 I+\mathbf1\mathbf1^T$. Diagonal lowering of the uncertainty with any positive weights charges $d_i=\tfrac14\sum_{j\ne i} w_i/w_j$. Summing reciprocal pairs gives $\sum d_i\ge3/2$. On the two-dimensional zero-sum subspace the compressed trace after lowering is $1-\tfrac23\sum d_i\le0$. Thus no such weighting gives strict positivity. With unit weights the remaining Schur block has rank one and full inertia $(1,1,2)$ in the order positive, negative, zero.

For any $x$, minimize $x^TMx$ by taking $3/4$ on pairs of equal signs and $5/4$ on opposite pairs. Up to simultaneous sign reversal there are four choices. One has all entries off the diagonal $3/4$ and determinant $27/16$. The other three each have one $3/4$ and two $5/4$, determinant $3/16$. The first two principal minors are positive since $3/2>5/4$. All four are SPD. Hence the full family has inertia $(3,1,0)$. Appending a free zero gives $(3,1,1)$, with two nonpositive directions. Raising one allowed upper endpoint to $7/4$ gives an indefinite $2\times2$ principal subblock of $M$ at that endpoint, detected by the first verifier.

**A different failure on the same family.** At all three lower endpoints the leading slaved block kills $(-3,1,1)^T$, but the border couples by $-3$. In natural order the first two unshifted pivots are $1/2,3/8$ and the third is zero. For $A-pI$ the third pivot is $-11p+O(p^2)$, by differentiating its Schur minimum at the stationary vector with third component one. The last pivot has leading term $9/(11p)$. Rounding a tiny pivot weight before multiplying by a squared column of size $O(p^{-2})$ can be very expensive. The first verifier computes every residual exactly for its separately rounded LDL proposal. At $p=p_0$ the 90-bit maximum row residual lies strictly between $2^{30}$ and $2^{31}$, and 180 bits still fails. At 192 bits it is below $2^{-70}$. Permuting to put the free pivot first gives a 90-bit residual below $2^{-90}$. These statements refer to this proposal, with a grid step $2^{-B}$, not to a CUDA trace. See `verify_stage13_cert.py:308–347`.

### What would identify the Julia cause

J/STATUS.md:255–259 is compatible with mutually different histories. A failed interval pivot on $B$ and a test on a truly singular proposed lower block can both yield exactly that account. A bad index or missing row justification could also fail before any numeric pivot. This is a non-identifiability argument. The text cannot select the cause. The original production code already uses verified preconditioning and signed residuals.

For the first failed cell record the data and version digests, block, gauge and row maps, support and symmetry, true inequality direction, exact centers and radii before and after lowering, dependency IDs, scale exponents, shift, pivot schedule, rejected operands and declared budget. Then run these discriminants in order.

* Check equality of keys, matrix units, conjugations, factor two, pressure quotient and row witnesses. A failing map invalidates a numerical comparison.
* Reproduce the first inequality with exact dyadics and the identical implementation order. A pass with exact operations on the same intervals localizes an arithmetic or rounding difference. Vary precision and pivot order separately. Preserve every charge.
* Compare exact natural interval LDL, the exact inertia of the frozen lower point, and, where permitted, the sign test below. If an attainable corner fails, exhibit its rational nonpositive space. For a correlated enclosure, establish attainability before inferring anything about the underlying cell.
* If the frozen lower point fails while the pre-lowering family passes, quantify the lost diagonal. If the midpoint fails too, check missing credit, wrong constraint, gauge, coefficient and approximation inputs before widening or regridding. Failure of a sufficient certificate alone does not refute the PDE statement.


## 4. CPU protocol and proof

### 4.1 Fix the object before factoring it

Freeze the box, lower leaf records, variable IDs, pullbacks, harmonic sign conventions, row proofs and pressure gauge. Every later reduction must act on this same real vector space. Check symmetry exactly or form a proved Hermitian enclosure of the symmetric part. Include the global leaf once, mutually cancelling null pairs exactly once per sign, and **twice** the pulled-back credit forms (L:5082–5105). P/elimination/block.py:380–405 checks the merged front and leaf enumeration. Recheck use counts, partner map and independent free counts from the input IDs before trusting any negative budget.

A proposal can come from floating-point pivoted LDL, power-of-two scaling and delayed pivots. Validate by decoding each number as its exact dyadic value. Use rational products on small blocks. For large ones, stream tiles into integer accumulators on a proved grid or use directed MPFR/Arb enclosures. Reject a nonfinite value or a missing error term. For interval multiplication a safe extra term for $(A\pm R)(B\pm S)$ is $|A|S+R|B|+RS$, in addition to the midpoint product error. Reuse shared symbols until the last safe cancellation. Any float BLAS path without its own proved arithmetic model can propose numbers only.

**Local positive elimination.** For a block $\left(\begin{smallmatrix}P&B\\B^*&C\end{smallmatrix}\right)$, enclose $J P J^*-I$ with outward arithmetic. If its Hermitian absolute row norm is at most $\eta<1$, then $J$ is invertible, $P\succ0$, and
$$
 (1+\eta)^{-1}J^*J\preceq P^{-1}\preceq(1-\eta)^{-1}J^*J .
$$
This follows by sandwiching $JPJ^*$ between $(1\pm\eta)I$, inverting and pulling back. Completing the square gives the lower separator $C-(JB)^*JB/(1-\eta)$. With $-P$ positive the stationary separator has the opposite sign and the lower correction is $+(JB)^*JB/(1+\eta)$. A negative-variable stationary value is a **maximum**. One may use it only for a legitimately selectable multiplier, or retain its negative square in the signed count. If only $J(-P)J^*\preceq(1+\eta)I$ is known, choosing $u=(1-\eta)J^*JBx$ gives
$$
2\Re u^*Bx+u^*Pu\ \ge\ [2(1-\eta)-(1+\eta)(1-\eta)^2]\|JBx\|^2
\ \ge\ (1-\eta)\|JBx\|^2 .
$$
This uses $0\le\eta<1$ and an admissible choice of $u$. It requires no inverse. The local eliminations in Paper D.4 remove corresponding negative multipliers and their free dimensions together or assign the multipliers. J/STATUS.md:125–141 chooses no advance eliminations for its five conditions. A Julia-compatible reconstruction can keep these variables explicit or prove that the chosen elimination realizes the same row-range bound. A local inverse test cannot justify erasing unknowns in the Lean statement.

**Useful refinement.** For a certified positive $P$, try an approximate solve $X$ of $PX=B$ and form $E=B-PX$ accurately. The exact separator is
$$
 C-B^*X-X^*B+X^*PX-E^*P^{-1}E .
$$
Use $(JE)^*JE/(1-\eta)$ as an upper envelope for the last positive product. This squares the solve error and preserves cancellation in the preceding expression. An exact negative witness in an interior block that is required to be positive stops that local route. It cannot be charged to the later global budget without a new valid reduction.

### 4.2 One-sided signed fronts

Use real symmetric matrices after pullback, or retain Hermitian coordinates until the join. Within one scaled front let $U$ be pivot positions, $V$ retained positions, $P_U$ a positive diagonal on $U$ and zero elsewhere. The assembled contribution is bounded below by $H$ up to a symmetric nonnegative entry envelope $E$. Let $K$ be a proposed separator embedded by zeros, $F_+,F_-$ proposed signed factors. Put

$$
 R=H-P_U-F_+F_+^*+F_-F_-^*-K,\qquad
 m_i\ \ge\ w_i\sum_j (|R_{ij}|+E_{ij}+F_{ij})/w_j,\quad w_i>0.
$$

Here $F$ is an optional front storage error envelope, symmetric and entrywise nonnegative. Require $p_i-m_i>0$ on $U$ and outgoing form at most $K-\mathrm{diag}_V(m)$ up to $F$. The executable replay chooses exact storage, $E=F=0$ after taking a lower point, and unit weights after scaling. A column with rational coefficient $d$ stands for sign $\mathrm{sgn}(d)$ and column $\sqrt{|d|}\,l$. All tested products are $d\,ll^T$, so there is no square-root rounding.

**Proof.** For a symmetric majorant $G$, apply
$2|x_i x_j|\le (w_i/w_j)|x_i|^2+(w_j/w_i)|x_j|^2$ and sum. The worst quadratic charge is $\sum_i m_i|x_i|^2$. Discard the positive Gram term. The sum of the attached contributions and incoming separators dominates

$$
  \mathrm{out}+\sum_{i\in U}(p_i-m_i)|x_i|^2-\|F_-^*x\|^2 .
$$

This is Paper (B.39)–(B.42) and L:2194–2210. A signed approximation need not supply the true pivot signs of the unshifted input. A zero-pivot gather only transfers a lower form. Before each parent, restore the units exactly. If the normalized matrix is $D^{-1} H D^{-1}$ with $D_{ii}=2^{e_i}$, evaluate on $Dx$ and multiply gains by $4^{e_i}$ in original units. In the optional Python input the exponents describe the inverse convention, the congruence applied to the matrix itself.

For complex coordinates $z=Xx$ with real $x$, a factor $t\ge0$ gives $t|f^*Xx|^2$ as the sum of the squares of the real and imaginary linear functionals scaled by $\sqrt{t}$. Respect the coordinate predicate, pivot images, signs and factors. Allocate two distinct column **slots** per negative complex column even if one functional vanishes. These requirements are L:2213–2247. With copies forbidden by the instance check one can use the ordinary real slaved/free split. General copies require the matched-conjugate free subspace with arbitrary tie multipliers of Paper D.4, p. 83.

**Assembly.** Sum the inequalities. Each child's output is consumed once, so every internal term cancels. The root front is nonnegative. Every variable must be a pivot with a strictly positive gain somewhere. With $\delta_*$ the minimum accumulated gain in original coordinates, this gives
$$
 q(z,u)\ \ge\ \delta_*(\|z\|^2+\|u\|^2)-\|Y_z z+Y_u u\|^2,\qquad \delta_*>0. \tag{1}
$$
The $r$ rows of $Y$ are the real loss functionals. This is the condition to certify. A common lower envelope can also be translated into real node data: if $L_0\preceq\mathrm{nodeInput}$ and $L_0+GG^T-P_U-K\succeq0$, take a real positive Gram factor of that PSD remainder, negative columns $G$, base and outgoing $K$, and zero errors/radii. The remainder in L:2086–2092 vanishes identically. An existential square root is sufficient. This translation requires the chosen tree, columns and pivots to be part of the constructed witness, with the actual leaf and row maps unchanged.

### 4.3 Count, deflate and reach the coercive bound

For any subspace on which $q\le0$, $Y$ must be injective by (1). Its dimension is at most $r$. Suppose $r\le b$ and $q(0,u)\le0$ for every free $u\in\mathbb R^b$. The latter holds from the zero state and the upper relation for **every** free correction. Then $Y_u$ is injective, hence $b\le r$ and $r=b$. It is bijective. For any $z$ choose $u=-Y_u^{-1}Y_z z$. Thus $q(z,u)\ge\delta_*(\|z\|^2+\|u\|^2)$. In computation, one need never form this inverse.

For a symmetric $q$ the number of nonpositive eigenvalues is exactly $b$. Strict negative inertia is exactly $b$ if the free slice is strictly negative, or if nonsingularity is proved separately. For $0<s<\delta_*$ the shifted $q-sI$ has $b$ strictly negative eigenvalues and no zero, since the free slice becomes negative and the kernel of $Y$ stays positive. For example $\mathrm{diag}(1,0)$ with the second coordinate free has one nonpositive and zero negative eigenvalues. The shift accounts for its null direction.

In the application the state relation is $q(z(x),u)\le Q(x)$ for all $u$ after normalizations. One base $x_0$ with $z(x_0)=0$, $Q(x_0)\le0$ supplies the free slice. The chosen correction gives $Q(x)\ge\delta_*\|z(x)\|^2\ge0$. Paper (B.44) uses $4\pi q$ and
$2\zeta\cdot\ell(v)-\|\zeta\|^2/1000\le1000\|\ell(v)\|^2$. The analytic target already has the $3/50$ coercivity charge subtracted. The numerical shift does not replace that coefficient. The state and base are indispensable. A bare inertia count cannot imply positivity on an arbitrarily chosen constraint kernel.

The original Lean route is L:2051–2084,5128–5136,6518–6544 and N/lean/Breakdown/CertCell/{CertSlackBound.lean:39–85, CertTreeLowerBound.lean:34–93, CertPivotCount.lean:36–80, CertTerminalTest.lean:9–77}. The audit also contains A/Audit/Common/FinalStages.lean:85,146,207,247. The standalone proof uses the $L=0$ free-map case and no advance erasures.

### 4.4 Finite fallback for any fixed rational lower matrix

There is a termination guarantee for exact arithmetic on a **fixed** rational symmetric matrix $A$ of order $n>0$. It covers even a singular free block. Suppose the free slice is nonpositive. For $b<n$, the desired witness exists exactly when the ascending eigenvalue $\lambda_{b+1}(A)>0$. The forward direction is (1). For the converse take a sufficiently small positive shift. For $b=n$ the whole space is already nonpositive and the same shift construction works.

Clear denominators by a positive integer $D$ and set $M=\max(1,\max_{ij}|D A_{ij}|)$. In every principal submatrix of $DA$ all absolute eigenvalues are at most $nM$ by the row norm. The product of its nonzero eigenvalues, up to sign, is a nonzero integer coefficient of its characteristic polynomial. Thus any nonzero eigenvalue of **any** principal submatrix of $A$ has modulus at least $1/[D(nM)^{n-1}]$. Take

$$
 p=\min\{p_0,\ 1/[2D(nM)^{n-1}]\}.
$$

All leading blocks of $A-pI$ in any fixed simultaneous permutation are invertible. Every zero eigenvalue has moved to the negative side and every strict sign is preserved. Exact unpivoted rational LDL succeeds, and the negative pivot count is exactly the nonpositive index of $A$. Each variable is shifted once, when pivoted. Gaussian elimination on the active blocks gives the same leading minors as on the whole shifted matrix if all incidences of the pivot have arrived. With exact separators all residuals vanish. Each negative pivot gives one loss, which proves the converse. If the count exceeds $b$, the exact congruence supplies a nonpositive subspace of dimension greater than $b$ for the unshifted form by the sign preservation argument. To extract actual unshifted basis vectors, use the unshifted pivoted congruence including its kernel. Shifting alone need not give that same basis.

This bound is deliberately pessimistic. In practice use a short adaptive precision ladder, delayed small pivots or symmetric $2\times2$ pivots, the signed residual test, then exact minors in the remaining coupled block. A $2\times2$ Hermitian pivot with negative determinant contributes one of each sign. A zero determinant needs a kernel or further pivot treatment. Independent verifier B uses symmetric exchanges and an integral shear if all live diagonals are zero but an off-diagonal is nonzero. The shear creates a diagonal $2a_{ij}$. A wholly zero remaining block contributes nullity. Its Bareiss update $(d\,a_{ij}-a_{ik}a_{kj})/d_{\rm prev}$ has exact division by the bordered-minor identity. It explicitly checks every remainder. The sign is that of $d/d_{\rm prev}$.

### 4.5 Exact interval decision on a small uncertain block

Consider a real symmetric box with independent entries up to symmetry. Only slaved-slaved off-diagonals may vary. All diagonals may vary. Test the upper free diagonal endpoint with fixed free off-diagonals for negative semidefiniteness. Use **lower** endpoints on every diagonal for the inertia test. The resulting free block is $-D$ with $D\succeq0$ and the cross block $C$ is fixed.

For each sign pattern $\sigma$ on the slaved coordinates incident to uncertain edges, choose the lower endpoint of $H_{ij}$ when $\sigma_i=\sigma_j$ and the upper endpoint otherwise. A simultaneous reversal is redundant. Call these matrices $A_\sigma=\left(\begin{smallmatrix}H_\sigma&C\\ C^T&-D\end{smallmatrix}\right)$. Check each with §4.2 or §4.4. If any fails in exact fallback, it is an admissible corner violating the desired nonpositive count. A larger independent box may include corners unattainable by a correlated cell model.

**Why this suffices even for a null free block.** Choose $0<s<\min_\sigma\delta_{*,\sigma}$. Each $A_\sigma-sI$ has exactly $b$ negative eigenvalues and $a=n-b$ positive ones. Eliminate $-(D+sI)\prec0$. By completing the square,
$$
 H_\sigma-sI+C(D+sI)^{-1}C^T\succ0 .
$$
For any $x$, the worst quadratic value over the allowed $H$ is attained by $\sigma=\mathrm{sign}(x)$ with arbitrary zero signs. The other terms are common. So this Schur inequality holds for every $H$. Increasing any free diagonal from its lower endpoint only improves the full lower bound. More concretely, letting $Z=[C^T,\,-(D+sI)]$ gives a **single** lower witness for the whole box
$$
 A \succeq sI - Z^T(D+sI)^{-1} Z .
$$
This follows by subtracting the right side and observing the zero cross term and PSD diagonal blocks. It exhibits $b$ losses and a common correcting graph $u=(D+sI)^{-1}C^T x$. The upper free test closes the base. Thus the finite corner criterion is necessary and sufficient for this box class. It does not rely on convexity of indefinite inertia. Applying a sign-dependent minimizer to an arbitrary uncertain cross block would invalidate the common Schur argument.

There are at most $2^{\max(0,d-1)}$ tests for $d$ incident variables, often fewer after decomposing components. Use this on a small unresolved set after valid bulk elimination. For general uncertain off-block terms, bound them first by verified congruence and diagonal charges, split the parameter domain, or recompute their dependencies. No promise is made that this extra lowering will be tight on the real data. One can also certify one fixed correcting graph directly by bounding all pulled-back forms on it from below, keeping the separate nonpositive free test.


## 5. Costs, margins and scheduling

These are counts for specified algorithms. Actual CPU hours, communication and peak resident memory require the missing front manifest, precision history, active separators and measured implementation. The Python reference is for small fronts. It performs no CUDA or BLAS calls.

**Exact operation model.** Put $T=n(n+1)/2$, $s=n-k$. For dense scalar real LDL on the lower triangle, with $m$ active rows, compute $m-1$ divisions and one multiply plus one subtraction for each of $m(m-1)/2$ lower trailing entries, reusing the original pivot column. With one unit per division, multiply and add, the exact work is
$$
 \sum_{m=s+1}^{n}(m^2-1)=\{n(n+1)(2n+1)-s(s+1)(2s+1)\}/6-k .
$$
Add $k$ diagonal shifts. This model omits pivot search, data motion and validation. An exact dense signed Gram replay of $F\Sigma F^*$ with sign absorbed, one triangle, no skipped zeros, costs $Tk$ products and $T(k-1)$ sums for $k>0$. With a separate LDL weight, preweight one operand at cost $nk$ real multiplications. Direct complex products represented by four multiplies and two additions cost $T(8k-2)$ real operations including the summation, even on the diagonal in this uniform kernel. For a real stored separator and unit weights, add $T+k+s(s+1)/2$ subtractions to form $H-F\Sigma F^T-P_U-K$, $T$ absolute values, $n^2$ additions into row charges initialized to zero and $s$ separator deductions, before comparisons and any extra envelopes. For an exact Bareiss step each dense trailing entry costs two integer products, one subtraction and one exact divmod. Those variable-length operations do not have constant floating-point cost. The total over the tree is a sum over its actual fronts and attempts.

| Real front $(n,k)$ | $s$ | Triangle entries | LDL operations | Signed Gram operations | Triangle bytes at 16 per entry |
|---|---:|---:|---:|---:|---:|
| (152642, 28307) | 124335 | 11,649,866,403 | 544,795,870,203,018 | 659,533,886,673,039 | 186,397,862,448 |
| (76080, 46335) | 29745 | 2,894,121,240 | 138,017,906,343,200 | 268,195,321,189,560 | 46,305,939,840 |

A full real double-pair square for the larger example alone needs 372,793,282,624 bytes. Its separator triangle has 7,729,658,280 entries. At $(79386,13346)$ a complex direct replay would cost 336,431,217,120,306 real operations. These are dense reference counts. A blocked signed factor with structural zeros may take less. A $96\times96$ global leaf gives no license to assume a final system of that size.

**A bounded-workspace product.** For a real fixed grid with integer factor magnitudes strictly below $2^{90}$ and $k\le65536$, every partial signed dot has magnitude below $2^{196}$. With two complex products per component the analogous bound is $2^{197}$. Check the input bound explicitly. A 256-bit signed accumulator is sufficient here. For a common residual grid extending through bit 180 after the point, prove separate bounds on aligned input, shift, errors and row accumulation. For example, if each of these extra four aligned contributions has magnitude below $2^{200}$, a real residual is below $2^{203}$, so $n<2^{18}$ row accumulation stays below $2^{221}$. Otherwise widen the accumulator or fall back to arbitrary precision. Separate dyadic $D$ weights with 90-bit fractions generally require a finer grid than this normalized Gram example. The Python replay has no fixed-width accumulator.

Stream two $512\times512$ signed 128-bit operand panels, one 256-bit accumulator tile and $n$ 256-bit row counters. Payload $2(512)^2(16)+(512)^2(32)+32n=21,661,760$ bytes at $n=152642$. Input and separator entries can be streamed into the tile after its dot products. Budget additional storage for I/O buffers, resident factors, exponent/index arrays, workers, and live parents. This payload is **not a bound on total RAM**. A postorder scheduler can spill each child after digesting it and free it after its last use. Give each worker a hard buffer budget. Verify full tile coverage and prevent overlapping reductions. Exact arbitrary-precision fallback can be much larger. For cleared input with maximum entry $M$, a $j$-minor has magnitude at most $j^{j/2} M^j$ by the row norm determinant bound. Apply that estimate to the newly cleared shifted input after any shears. The tiny universal shift can cost $O(n\log(nM)+\log D)$ bits even before forming minors.

**A practical error ledger.** Store bounds separately for data uncertainty, ball evaluation, lower-matrix conversion, assembly, signed product, outgoing rounding and rescaling. With integer replay an exactly decoded input, factor and separator give zero evaluation error in the residual. Proposal error is still present in $R$. For exact dyadic $F$ rounded entrywise to $\widehat F$ with $|\widehat F-F|\le E$, a valid bound on the change of the Gram product is $|F|E^T+E|F|^T+EE^T$. If $|F_{ij}|\le M_f$, grid $2^{-B}$ and nearest rounding, each row costs at most $nk(2M_f2^{-B-1}+2^{-2B-2})$ for real factors. At the largest real example, $M_f=1,B=90$, the coarse bound already exceeds $10^{-19}$, so nominal bits alone cannot establish acceptance. Accumulate the actual residual or use a tighter bound. For alternate BLAS arithmetic, even a dot bound $\gamma_k\sum |a_j b_j|$ with $\gamma_k=ku/(1-ku)$ requires the appropriate reduction and rounding assumptions and a separate underflow analysis. At binary64 $u=2^{-53}$ the bound at unit product scale can dwarf the pivot budget. Use floats for proposals and keep the final bound independent of that behavior.

Fail on a nonpositive pivot slack, rank overrun, missing row, bad scope or incomplete transfer. Record the worst ID and its loss components. If exact residual dominates, improve the proposal, scale or pivot order before changing the shift. If a proven data radius dominates, return to the cell enclosure. Increasing the shift can move a genuine small positive direction into the negative count. Only accept a retry with all count and slack checks repeated.

## 6. Reproduction and evidence

### Main families

The scripts separately generate the same ordered matrices. Each has 12 slaved interior coordinates, 48 slaved $\kappa$, 48 free $\zeta$, one real port and a complex port represented by two real coordinates. The synthetic dimension is 111 and $b=51$. Each of four triples has $B(a_i,h)$ with **independent** $a_i\in[1/2,1]$. For $(p,g)=(1,0),(20,12),(50,40)$ put $h=2^{-p}$. These $p$ are exponents, distinct from the shift.

The $96$-coordinate global leaf has synthetic diagonal $(-1,-1/8192)$ by groups, below the required two coefficients for zero synthetic error budgets, $\mu_\kappa=1$, $c_{\rm form}=3/50$ and $t=1000$. Add $3I$ on $\kappa$. Ports have diagonal $-1/8$. Put $1/4$ between matching $\kappa_i,\zeta_i$. The additional $(\kappa,\eta)$ entries are $(0,\mathrm{real}):1/8$, $(2,\mathrm{Im}):-1/8$ and $(3,\mathrm{Re}):1/8$. Triple $i$ couples by $(1,2,2)^T r_i/32$ with $r_i=\kappa_i+\zeta_i+\eta_i'$ and $\eta_i'$ in order real, real, negative imaginary, real component of the complex port. The first two triples genuinely share a separator coordinate. Congruence scales are powers of two with exponents $(-g,0,g)$ per triple, $+g$ on $\kappa$, $-g$ on $\zeta$ and zero on ports. For the hardest family the largest diagonal exceeds $2^{81}$, while the Euclidean norm of the first column is below 2. Since $\sigma_{\min}\le\|Ae_1\|$, the spectral condition number exceeds $2^{80}$. This is an actual lower bound on conditioning.

* **Verifier A** (`verify_stage13_cert.py:29–96,124–239,241–416`) checks pinned code via AST and literal tokens, proves the upper free sign, undoes scaling, takes the lower diagonal endpoint, eliminates four $6\times6$ fronts with three pivots each, and then the $99\times99$ root. It rounds proposal columns, signed weights and outgoing base to multiples of $2^{-90}$, recomputes the full residual with fractions, deducts every separator loss and counts the signs. Across the three main families the maximum row loss is positive and below $2^{-88}$ and the normalized pivot slack exceeds $2^{-64}$. Its separate complex check realifies $\left(\begin{smallmatrix}2&i\\-i&-1\end{smallmatrix}\right)$ and rejects a count-preserving swap of two factor signs. The $4\times4$ experiment checks the precision and ordering failures and tests four sign patterns with and without an extra null direction.
* **Verifier B** (`verify_stage13_independent.py:33–156,159–225,228–333`) uses fixed line reads, regular expressions, its own binary64 rounding, independent fixture construction and a full integer bordered-minor calculation on both scaled endpoints and free restrictions. It checks the lower endpoint shifted by $2^{-64}$ in normalized coordinates and all eight independent off-diagonal corners of the smaller example. No verifier imports the other, imports `nsorbit`, consumes the other verifier's results or reads a common fixture generator. They share the specified mathematics, input sources and serialization. Consequently they cannot detect every common specification error.

Increasing $a_i$ only adds PSD diagonal terms. The positive subspace certified at the bottom persists and the free slice stays negative. **Every member**, including mixed choices, has inertia $(60,51,0)$. The interval LDL failure on the first triple occurs in every family. The endpoint digest covers every row of both full scaled matrices, bottom then top, in the listed family order, comma-separated reduced fractions with LF and no spaces.

| Mutation, repeated in each family | Full inertia by B | Reason to reject |
|---|---|---|
| Replace normalized $\kappa_{47}$ diagonal $2$ by $-1024$ | $(59,52,0)$ | One additional negative |
| Reverse $\zeta_{47}$ diagonal sign | $(60,51,0)$ | Free restriction now has one positive direction |
| Claim $b=50$ | $(60,51,0)$ | Count mismatch |
| Zero the entire $\kappa_{47}$ row and column | $(59,51,1)$ | Nonpositive dimension 52 despite 51 strict negatives |

Both rejected **12/12**. This percentage concerns these planted cases only. For an additional development check, 160 small rational boxes (seed 31122026, order 1–6, up to four uncertain slaved off-diagonals) were cross-checked against B on every corner. There were 99 accepts, 61 rejects and no disagreements. This extra cross-check was run separately from the independent suites.

### Three-mode parity

Run from this directory with Python 3.11+ and local clones in the supplied layout. Measured with CPython 3.14.8 using monotonic nanoseconds around each subprocess, including startup. All stderr streams were empty, all six stdout byte strings were compared directly, and AST scans found zero assert statements.

| Command options | A RC · seconds | B RC · seconds |
|---|---:|---:|
| `python3 -I -B` | 0 · 0.498267307 | 0 · 1.027502638 |
| `python3 -I -O -B` | 0 · 0.430075544 | 0 · 1.021727502 |
| `python3 -I -B -W error` | 0 · 0.414386561 | 0 · 1.185421241 |

The common 261-byte stdout SHA-256 is `1a12fd80ad37c44587dbdf279e7b602d35882af258723a6896997d2b6067dc8d`.

```text
T0 files=153 k=48 l_max=78 shift=1e-19 bits=90 global=96
minimal=2,3 null=strict0/shifted1 complex=2+2
synthetic n=111 b=51 inertia=60,51,0 families=3 naive_fail=3 rejected=12/12
endpoints_sha256=4c762001f7445ce93ad675a7e2627a8ae9daa3c6e222eb36b4c8e5c30ffbb7d5
```

### Replay a small rational family

The optional A mode is standalone. It reads symmetric endpoint matrices in identical coordinate order with the last $b$ coordinates free. Use integers or quoted rational strings. Exponents specify $DAD$, $D_{ii}=2^{e_i}$. Front sizes cover the consecutive pivots exactly. The emitted minimum is a **vertex** slack, and half of it is a valid common $s$ in §4.5. The following command tests the stronger obstruction.

```bash
python3 -I -B verify_stage13_cert.py --box /dev/stdin <<'JSON'
{"b":1,"fronts":[1,3],"exponents":[0,0,0,0],
 "lower":[["1/2","3/4","3/4",1],["3/4","3/2","3/4",0],["3/4","3/4","3/2",0],[1,0,0,-1]],
 "upper":[["1/2","5/4","5/4",1],["5/4","3/2","5/4",0],["5/4","5/4","3/2",0],[1,0,0,-1]]}
JSON
```

The example returns RC 0, four vertices and one exact fallback. Raising both symmetric upper entries $(0,1),(1,0)$ to `"7/4"` gives RC 1 at a bad corner. The input mode accepts exact rational point matrices too. It rejects uncertain cross and free off-diagonal entries. It does not read the raw HF schema, infer free coordinates, validate that bounds came from a cell, or transfer the result into Appendix B. Vertex enumeration is exponential, intended for small uncertain supports.

### Lean 4.37.1

`Stage13EliminationCert.lean` has 657 lines, `import Init` only. It proves finite rank by pivot induction at line 115, symmetric residual charging at 263, scalar Schur completion and signs at 292–310, a local signed inequality at 343, telescoping at 363, (1) at 399, the dimension upper bound at 463, nonpositive index at 477, strict negative index with a stronger premise at 487, shifted index at 498, the annihilating free correction at 524 and the coercive terminal bound at 548. Lines 635–653 give the rational null example. Its index uses injectively parameterized linear subspaces (lines 427–436). The proof applies to ordered fields with the indicated Lean instances. A normalized real signed Gram witness may use real square roots. The checker performs its comparisons on rational weighted products.

`LocalCheck`, `Assembly` and `Tree` require certified decompositions, majorants, row sums, edge balances, primitive lower bounds, a nonnegative terminal sum, linear loss representation, and a strictly positive uniform gain. They do not assume the final index or the desired coercive conclusion. The proof does not formalize parsing, CUDA, the Python-to-Lean bridge, the sign-vertex extension, or the numerical cell hypotheses. No custom axioms, proof holes, native decision shortcuts or Mathlib imports. A separate guarded `#print axioms` audit of all 25 public theorems reported only subsets of the standard `propext`, `Classical.choice`, `Quot.sound`.

In a clean `/tmp/strike1_lean` with a byte-for-byte copy of the delivered source, the following environment and guarded commands were used. Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`, x86_64 Linux. The guard wraps each command separately.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 LEAN_PATH=.
python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o Stage13EliminationCert.olean Stage13EliminationCert.lean
python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Stage13EliminationCert
```

| Guarded invocation | First validation RC · wall seconds | Clean repeated validation RC · wall seconds |
|---|---:|---:|
| `lean -o` | 0 · 0.747306526 | 0 · 1.068908235 |
| `leanchecker --fresh` | 0 · 34.508644963 | 0 · 41.408162069 |

Timings include the guard, measured with monotonic nanoseconds. The verified source SHA-256 is `365e5250fc54fc96a7e384b170e3736c55f17ee7556ccdb9d24d399aa71d8388`. Both temporary builds were removed and the path's absence was checked.


## 7. CPU plan for the 538 outstanding conditions

This is a dependency plan for a new verifier. Each line is an obligation, not a claim of a successful run. J/STATUS.md:125–281 gives the accounting. P/driver/stages.py:37–94 is an implementation cross-reference. L:7027–7046 is the final condition.

| Stage · proved/total | CPU work, checks and output | Entry points |
|---|---|---|
| 6 · 38/52 | Recompute the 14 coefficient lower bounds by interval subdivision of the weight pieces and exact discrete label covers including tails. Use Bernstein coefficients or outward Horner bounds until each claimed floor follows. Recheck the extra 732 table entries separately. Seal the no-advance-elimination choice and constants. | J:125–141, P/weights/stage.py:11–46, L:5147–5172 |
| 7 · 0/55 | Construct velocity, vorticity, strain and vorticity-gradient polynomial enclosures on every cell. Enclose truncation, Fourier convolutions, interpolation and derivative errors. Recompute the compensation constants **including the ten patch charges**. Check model label groups and pointwise estimates on subboxes, resolving all five unproved input dependencies and eight untested cases. | J:143–159, P/models/stage.py:181–250, P/count/models_check.py:273–310, L:4680–4702,5752–5760 |
| 8 · 0/14 | Rebuild the spline and polynomial approximants for forces, gradients and generator gradients. Integrate squared weighted errors by exact moments with outward remainder bounds. Confirm label and normalization matches. Combine $\sum_K\mathrm{kappaCost}_K+\sum_K e_{\rm pair,K}\le e$ with row costs before freezing the global leaf. | J:161–175, P/holds/merge.py:80–157, P/models/stage.py:152–178, L:4789–4805,5187–5188 |
| 9 · 0/130 | Build lower matrix proposals with stable IDs. Prove the difference inequality on the actual row range, including band and row elimination, tail and budget costs. In particular $\mathrm{rowWeight}\succ0$, $0\le s_{\rm band}<1$ and $\mathrm{rowFull}-\mathrm{rowWeight}-(1-s_{\rm band})^{-1}\mathrm{bandGram}\succeq0$. Verify all pressure constants and quotient maps. Integrate the separate angular-order and Hessian-symmetry tests. | J:177–193, P/cells/cell_form.py:1220–1265, P/count/conformity_gauge.py:145 onward, L:5484–5517,6657–6685 |
| 10 · 0/115 | Prove the divergence-free row tests and weights first. Verify the ten plane patches by Bernstein and dual bounds with exact owner and segment coverage. Enclose every unresolved class and exterior region including infinite tails. Match the global/deactivated charge digests and the entire frequency interval. | J:195–212, P/plane/patches_stage.py:85–116, P/exterior/stage.py:23–42, P/count/count.py:187–229, L:4755 onward,5551 onward,6111–6141 |
| 11 · 0/45 | Rebuild support and permitted Fourier labels for all 48 forces, prove generator and potential symmetry, mesh admissibility, and bound the sum of squared norms. Verify the field normalizations and pairings across consumers. | J:214–224, P/data/format.py:179–221, P/adjoint/norms_stage.py:102–137, L:4832–4839,6882–6891 |
| 12 · 0/68 | Partition by field, mode, cell and time piece. Bound the center residual and parameter variation with the full linear and quadratic box terms, projected residual, shift to the second model, dual adjoint defects, norms and quadratic constants. Merge only complete disjoint covers with the same radii and field hashes. The large portions remain essential. | J:226–241, P/defect/defect.py:113–178,511 onward, P/defect/projected_stage.py:93–108, P/adjoint/adjoint_stage.py:156 onward, P/driver/stages.py:70–76, L:7039–7046 |
| 13 · 0/64 | Resolve the remaining structure/base-point item. For all 33 elimination/count conditions use immutable Stage 9 lower forms, §§2–5 and independent ID counts. For the separate last condition check a reason for **every** row. Verify all free-map, gauge, credit, symmetry and root equalities. Preserve actual slacks, counts and first refusal. | J:243–259, P/count/leaf_stage.py:68–126, P/count/tree_stage.py:281–337, P/count/assembly.py:125–162, L:5128–5136,6331–6339,6518–6544 |
| 14 · 0/33 | Read all prior receipts. Use 200-bit or finer outward ball arithmetic for the residual/transfer loss, three smallness tests, frame, 48 inclusions and nontriviality. Repeat the stated-constant and side-condition tests. Compare each computed fact to the actual Lean field. | J:261–281, P/final.py:23–26,561–566,590–656,803–864, P/checks/clauses.py:352–382, L:6911–6968 |

Here J with a line number means J/STATUS.md. Split the apparent cycle into proposal and verification phases. Generate row and patch inputs first, then the Stage 7 model and Stage 8 budget. Generate the Stage 13 leaf proposals, validate them in Stage 9, and freeze those exact matrices. The production DAG has a global leaf after the trees and an exterior check before final assembly. Keep provisional results quarantined until the matching exterior and credit tests close. Only then complete the Stage 13 join. Stages 11 and 12 can run in parallel on fixed field and box versions.

The row reason union in L:6518–6526 is `key`, `split`, `flux`, `derived`, `normal`, `leaf`, `unused`. Reconstruct every claimed row by its defining rule, including real and imaginary port signs. L:6530–6544 additionally requires embedding equality, key order, head credit vanishing, global dominance, zero free map, $\kappa$ evaluations, both head kernels and all six zero base components. A successful matrix certificate does not supply any missing row proof.

For the final tests set $\eta=(K_0+K_\pi)\epsilon<1$ before rescaling $K$ by $1/(1-\eta)$. With the program variables after rescaling, $K_N=K_0+K_\pi$, $P_h=\mathrm{P\_half}$, $m_b=\mathrm{m\_bound}$, $L_w=\mathrm{L1\_w}$ and $r=r_\infty$, the tests include

$$
 2K_N L_w r<1,\qquad
 4\rho^2(m_b+2P_h\beta+2P_h/K_N)\le r^2,\qquad
 4m_b\rho^2+4P_h\rho(x_*+2L_w\rho r+2\beta\rho)\le r^2 .
$$

Require $\|U^TU-I\|_F<1$. Each inclusion has a positive RHS $|s_j|r_j$ and LHS bounded by it, with floor $10^{-20}$, defect allowance, absolute offset, linear deviations weighted by radii, all $48\cdot49/2=1176$ unordered quadratic terms weighted by $r_i r_l$, and residual. Require $\mathrm{gradW\_lower}>2\rho/\sqrt{w_0}+10^{-20}$. A/RESULTS.md:51–70 distinguishes $6+48=54$ original final tests and 92 side conditions from Julia's 33 Stage 14 fields. Keep the chain of decisions intact.

Every unit should record input-list and individual data hashes, source and settings, object IDs, dependency receipts, region/label coverage, bit precision, sign convention and proved bounds. Preserve exact endpoints and witness records for every failed comparison. Invalidate all descendants of a changed object. Revalidate carried results, integrate the two outstanding Stage 9 programs and one Stage 13 program, complete the missing Stage 9/10 arguments, then perform a final receipt sweep of every field and auxiliary check. Under J/README.md:63–78 a counted failure gives NO, full closure gives YES and an outstanding obligation gives NOT YET. The current output is in the last category.

## 8. Live issues and scope

Read-only `gh issue list -R tristanbuckmaster/navier-stokes --state open` returned 11 entries. `gh pr list -R tristanbuckmaster/navier-stokes --state open` returned one PR. I read the four issue bodies and the PR and comments. All four issues were filed by `universe2explorer` and had zero comments at inspection. They establish the existence of external questions, with **no author confirmation of a Stage 13 failure mechanism**.

* [Issue 26](https://github.com/tristanbuckmaster/navier-stokes/issues/26) concerns comparator coverage. N/lean/NOTICE:13 explicitly lists five auxiliary facts and three consequences outside the comparators. Check the readable duplicate definitions against the actual statement module before assigning fields. This local Lean replay does not run those comparators.
* [Issue 27](https://github.com/tristanbuckmaster/navier-stokes/issues/27) asks about a power in the third smallness inequality. Compare L:6946–6949 and P/checks/clauses.py:370–372 directly. P/checks/clauses.py:26–31 lists both $59/250000$ and the separate stated $\rho=2.321\cdot10^{-4}$, each below 1. If the proposed identification of the paper's small parameter is used, explicitly justify it and the direction $\epsilon^2\le\epsilon$ on $[0,1]$. Test the Lean field independently.
* [Issue 28](https://github.com/tristanbuckmaster/navier-stokes/issues/28) asks for the target convention. For a zero prescribed perturbation pin, take the target equal to the pin of the profile, and verify continuity. A finite continuous affine profile combination under a fixed bounded linear pin gives that continuity. Check its hypotheses. See N/lean/ExtendedCertificateChallenge.lean:84–89,125,183, L:6940–6941 and P/checks/clauses.py:206,393, where the gap is taken as zero.
* [Issue 29](https://github.com/tristanbuckmaster/navier-stokes/issues/29) concerns omitted details in the prose. L:5752–5760 filters the union of model labels by nonvanishing on a cell. Prove any exclusion by exact vanishing or use a sound covering argument. A small approximate coefficient is insufficient. Bind to L:7027–7046.
* [PR 4](https://github.com/tristanbuckmaster/navier-stokes/pull/4) concerns documenting the axiom-printing command. Its discussion of Lean runs provides no check of the numerical data.

### Law 4 · claims and limits

* **Prior work.** Paper B.7–B.8 and D.4 already contain weighted signed residuals, inverse-factor enclosures, summation over the tree and the free-space argument. P/checks/fronts_exact.py already has CPU exact integer replay for sampled fronts. A/Audit/Common/GapMixed.lean and FinalStages.lean give conditional formal results. A/LIMITS.md:95–103 identifies joins and assumptions left outside its Lean development. These are important distinctions for interpreting the release.
* **Local precedents.** The T0 harvest, `BUCKMASTER_T0_DEEP_ANATOMY.md` and `SOP19_INTERPOSITION.json` were discovery aids. Track S21d's `track-s21d-point-charges-n7-n8-frontier/point_charges_n7_n8_oracle.py:482–553,752–793` checks small integer congruences and uses a Krawczyk contraction. A strict contraction can certify nonsingularity over a connected box and preserve a known midpoint index, but cannot handle a permitted nullspace without modification. The earlier workspace's `vibe_swarm_ultra_headliner_buckmaster_why_peel/BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md:280–294` and `RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md:76–86` already discuss cancellation and deflation.
* **Contribution here.** An executable finite shifted decision for a rational point or the restricted interval family, including singular free blocks, a common lower witness from sign vertices, a rational obstruction to every positive diagonal weighting of the indicated type, explicit precision and ordering controls, two independently written exact checks, and the Init-only core proof. These combine classical congruence, interval and dimension arguments. No priority claim is made for the underlying algorithms.
* **Remaining evidence.** No new numerical verification of a Julia field, identification of the original sample cause, actual $b$, production CPU benchmark, end-to-end implementation of Stages 6–14, or independent proof of the Navier–Stokes conclusion is claimed. The critical next artifact is a failed lower-matrix comparison with its inputs and variable map. A successful answer on an exact lower model would still require the analytic and data links in §7.

## Appendix · verbatim local T0 extracts

The first block preserves the entire detailed Stage 6–14 status and verdict checklist. Each block below comes directly from the local file at the pinned revision.

### J/STATUS.md:125–281

```text
### Stage 6: Coefficients of the quadratic form

<!-- BEGIN stage 6 -->
**Status: partly complete. Proved: 38 of 52.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| weights as they enter the form | 33 | 33 |  |
| choice of unknowns eliminated in advance | 5 | 5 |  |
| lower bounds for the coefficients | 14 | 0 | 14 |
<!-- END stage 6 -->

**What is verified.** The weights, in the form in which they enter the quadratic form, satisfy the conditions of regularity, positivity and decay with the coercivity constant 3/50. The coefficients of the quadratic form that are made from the weights and the bounds of stage 5 are valid for every resolved label and for the unresolved labels coupled to a cell. Every other label is covered as well, and all coefficients lie above stated lower bounds. Five conditions concern unknowns that may be eliminated in advance. The program chooses no such unknowns, and the five conditions hold for this reason.

**Done.** The conditions on the weights and on the choice of unknowns are proved. In a trial the remaining 14 conditions held. The same trial left open 732 tests of a table of coefficients that stage 7 uses. They belong to none of the 14 conditions, but the verdict requires them. They passed later in a separate trial.

**Remaining.** Runs that count for the 14 conditions on the coefficients and for the additional tests of the table.

### Stage 7: Polynomial models on the cells and pointwise estimates

<!-- BEGIN stage 7 -->
**Status: computation in progress. Proved: 0 of 55.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| errors of the polynomial models and the constants that compensate for them | 32 | 0 | 30 |
| sizes of groups of Fourier modes | 4 | 0 | 4 |
| pointwise estimates | 19 | 0 | 8 |
<!-- END stage 7 -->

**What is verified.** On each cell the second model is replaced by a polynomial model. The errors of velocity, vorticity, strain and vorticity gradient are at most stated numbers. Constants in the quadratic form compensate for these errors, and an energy inequality then holds at every point of the cell for every resolved label.

**Done.** Trials have been made for all three parts. Of the conditions that did not hold there, two in the first part and three in the third rested on stored numbers that the program had not yet proved. The other eight conditions of the third part have not been tested on the data of the certificate.

**Remaining.** First runs for these eight conditions, and runs that count for all conditions of the stage.

### Stage 8: Approximation of the forcing fields and generators

<!-- BEGIN stage 8 -->
**Status: computation in progress. Proved: 0 of 14.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| approximation of the forcing fields and generators | 14 | 0 | 14 |
<!-- END stage 8 -->

**What is verified.** On each cell the forcing fields, their gradients and the gradients of the generators are replaced by stored polynomials. The weighted squared error of this replacement, together with the cost of the row tests (stage 10), stays below one global bound.

**Done.** The approximation errors have been computed. In a trial all conditions held.

**Remaining.** A run that counts. It depends on stage 7.

### Stage 9: Quadratic form of each cell

<!-- BEGIN stage 9 -->
**Status: implemented, not yet run. Proved: 0 of 130.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| lower bound for the form of a cell | 105 | 0 | none recorded |
| removal of redundant pressure constants | 23 | 0 | none recorded |
| order of the angular symmetry, symmetric second derivative | 2 | 0 | none recorded |
<!-- END stage 9 -->

**What is verified.** For each cell, the matrices used in stage 13 lie below the exact quadratic form of the cell. This includes the estimates for the unknowns inside the cell and for the unresolved labels that are coupled to it. Constants of the pressure that do not change the form are identified and removed in a consistent way. The order of the angular symmetry is positive, and the second derivative of the second model is symmetric.

**Done.** The programs are written, and parts of them have been tested on constructed data. The program that treats a single cell has not yet run as a whole.

**Remaining.** For some conditions a part of the argument or of the program is still missing, so that the present version could not prove them even in a complete run. The program for the last two conditions in the table is written, but it is not yet part of this version. After that, all runs on the data of the certificate. They depend on stages 7 and 8, on the row tests of stage 10 and on the matrices of stage 13.

### Stage 10: Row tests, symmetry plane, unresolved labels and exterior

<!-- BEGIN stage 10 -->
**Status: computation in progress. Proved: 0 of 115.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| row tests | 18 | 0 | 18 |
| patches at the symmetry plane | 28 | 0 | none recorded |
| unresolved labels on the cells | 17 | 0 | none recorded |
| exterior of the mesh | 52 | 0 | none recorded |
<!-- END stage 10 -->

**What is verified.** The stage has four parts. The *row tests* are finitely many divergence-free test functions on each cell, which give linear relations between the unknowns; they must be admissible, and their weights must be bounded. At the *symmetry plane* z = 0 the form gains from estimates on ten rectangles, called patches. For the *unresolved labels* the form is nonnegative at every point of the cells. In the *exterior* the form is nonnegative for all labels.

**Done.** The conditions of the row tests held in a trial. The estimates on the ten patches passed in a separate computation on the data of the certificate, but the program that tests the 28 conditions of this part has not run on them. It cannot prove these conditions before the constants of stage 7 take the patches into account. The programs of the other two parts have run on constructed data only.

**Remaining.** The change in stage 7 that the patches require, first runs on the data of the certificate for three parts, and runs that count for all four.

### Stage 11: Forcing fields and generators

<!-- BEGIN stage 11 -->
**Status: computation in progress. Proved: 0 of 45.**
<!-- END stage 11 -->

**What is verified.** The forcing fields have bounded support inside the mesh and contain only the permitted labels, and the sum of their squared L² norms is bounded. The generators and their potentials have the stated form and symmetry, and the cells on which the generators are given form an admissible mesh.

**Done.** The preparatory computations are finished on the data of the certificate: the L² norms of the forcing fields, and the pairings of the forcing fields with the adjoint fields.

**Remaining.** The run that tests the conditions.

### Stage 12: Residual and adjoint fields

<!-- BEGIN stage 12 -->
**Status: computation in progress. Proved: 0 of 68.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| adjoint fields | 42 | 0 | none recorded |
| residual of the profile | 26 | 0 | none recorded |
<!-- END stage 12 -->

**What is verified.** For all parameters in the box, the residual of the profile is bounded, and so is the effect of replacing the profile by the second model. For each of the 48 adjoint fields there are bounds for its norm, for its defect in a dual norm (how far it is from solving the adjoint equation) and for its quadratic term.

**Done.** The computations are divided into portions. About half of the portions have been computed; most of the largest ones are still to come.

**Remaining.** The other portions, their collection, and the tests of all conditions.

### Stage 13: Elimination and count of negative directions

<!-- BEGIN stage 13 -->
**Status: computation in progress. Proved: 0 of 64.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| structure of the elimination and base point | 30 | 0 | 29 |
| elimination and count | 33 | 0 | none recorded |
| justification of every relation that the elimination reads | 1 | 0 | none recorded |
<!-- END stage 13 -->

**What is verified.** For every cell and every block of labels there is a matrix that bounds the quadratic form from below. The matrices of all cells are joined, and the unknowns are eliminated with proved bounds for all errors. Every relation that the elimination reads must be justified. The number of negative directions that remain must not exceed the number of directions that the side conditions fix. Then the quadratic form is coercive once these directions are fixed.

**Done.** In a trial, 29 of the 30 conditions on the structure of the elimination and on the base point held. The elimination itself has run on constructed data only. A sample of the matrices has been computed on the data of the certificate. For some matrices of the sample the program could not establish the required bound. The cause is not established, and the method is being revised.

**Remaining.** The revision of the method, the matrices for all cells, the elimination and the count. The program for the last condition in the table is written, but it is not yet part of this version.

### Stage 14: Final inequalities

<!-- BEGIN stage 14 -->
**Status: implemented, not yet run. Proved: 0 of 33.**
<!-- END stage 14 -->

**What is verified.** The numbers of the earlier stages satisfy the inequalities that close the argument. Among them are the following: the residual is small compared with the coercivity, three smallness conditions hold, one inclusion holds for each of the 48 parameters, and the profile is not trivial.

**Done.** The program has run on constructed data.

**Remaining.** The run on the data of the certificate. It needs the results of the earlier stages.

## What must happen before the verdict

1. The programs for the last three conditions, two of stage 9 and one of stage 13, are joined to the others.
2. The method for the matrices of stage 13 is settled.
3. The missing parts of stages 9 and 10 are completed.
4. The computations of stages 12 and 13 are finished, and their portions are collected and checked.
5. The programs are brought to one final version. The results that were obtained with earlier versions are either shown to be valid for it, by the rules above, or computed again.
6. All remaining stages run with the final version on the data of the certificate.
7. The final program reads all receipts and forms the verdict. Until then the verdict is not YES, whatever the number of proved conditions.
```

### J/status/stages.toml:159–175

```toml
[[stage]]
id = "13"
name = "Elimination and count of negative directions"
state = "computation in progress"
[[stage.part]]
name = "structure of the elimination and base point"
conditions = 30
proved = 0
trial = 29
[[stage.part]]
name = "elimination and count"
conditions = 33
proved = 0
[[stage.part]]
name = "justification of every relation that the elimination reads"
conditions = 1
proved = 0
```

### P/checks/clauses.py:22–23

```python
INSTANCE_VALUES = {"tau": Fraction(400), "c": Fraction(3, 50), "t": Fraction(1000), "c_mu": Fraction(1, 10),
                   "mu": Fraction(1), "k": Fraction(48), "m": Fraction(19)}
```

### P/count/assembly.py:23–26

```python
SHIFT = 1e-19
SHIFT_MAX = 1e-15
RETRY_FACTOR = 10 ** 4
GROUP_BOUNDS = [0, 1]
```

### P/count/tree_stage.py:310–319

```python
    front_summaries = result["front_summaries"]
    leaf_summaries = result["leaf_summaries"]
    require(numbers["n_neg_leaves"] == 0 and numbers["n_free_leaves"] == 0,
            f"tree of block {l}: no negative direction and no free variable left inside a leaf")
    require(result["sur"] < SHIFT, f"tree of block {l}: residual below the shift")
    require(list(numbers["kept"]) == list(index["kept"]) and len(leaf_summaries) == len(index["leaves"]),
            f"tree of block {l}: every leaf once, the kept columns of the leaves")
    require(all(front[4] < front[5] or not front[2] for front in front_summaries)
            and sum(front[3] for front in front_summaries) == result["n_neg"] == numbers["n_neg"],
            f"tree of block {l}: every front below its shift, negatives counted front by front")
```

### P/assembly/final_system.py:589–617

```python
    def count(self, t_c, free_c, t_r, free_r):

        real, blocks = self.real_roots.values(), self.block_roots.values()
        negatives = (sum(_negative(x) for x in real) + 2 * sum(_negative(x) for x in blocks)
                     + 2 * t_c + t_r)
        b = (sum(int(x["n_free_leaves"]) for x in real)
             + 2 * sum(int(x["n_free_leaves"]) for x in blocks) + 2 * free_c + free_r)
        return negatives, b


def _fronts_ok(report, fronts):
    rec = report["fronts"]
    require([x[0] for x in rec] == list(range(len(fronts)))
            and all(y[4] < y[5] for y in rec if y[2])
            and sum(y[3] for y in rec) == report["n_neg"],
            "fronts: each once, surplus below the shift")


def outcome(negatives, b, b_index, index_consistent, with_glob, aid_ok, map_checked):


    if negatives < b or (b_index is not None and b_index != b):
        return "REFUSED"
    if negatives > b:
        return "FAIL"
    if (b_index is not None and with_glob and index_consistent and aid_ok
            and map_checked is not None):
        return "PASS"
    return "INCOMPLETE"
```

### P/checks/free_count.py:78–90

```python
    real_global = sum(1 for x in used if _is_real_global(x))
    block_zero = sum(1 for x in used if x[0] == 0)
    complex_ports = len(used) - real_global - block_zero
    return dict(
        passed=(used == named),
        b=k + real_global + block_zero + 2 * complex_ports + 2 * len(copies),
        k=k,
        real_global=real_global,
        block0=block_zero,
        complex=complex_ports,
        copies=len(copies),
        named_not_used=len(named - used),
    )
```

### P/count/count.py:50–67

```python
def check_final_system(final, index_summary):

    require(all(finite(final.get(name)) for name in ("sur", "delta", "sur_complex", "eps")),
            "final system: residuals, shift and eps are finite numbers")
    delta = final["delta"]
    require(0 < delta <= SHIFT_MAX, "final system: 0 < shift <= 1e-15")
    require(0 <= final["sur"] < RETRY_FACTOR * delta and 0 <= final["sur_complex"] < RETRY_FACTOR * delta,
            "final system: residual below 1e4 times the shift")
    require(final["eps"] == 0, "final system: no charge eps is taken off the free columns")
    require(type(final.get("map_checked")) is int and final["map_checked"] > 0,
            "final system: the identification of the partner modes was tested")
    require(final.get("trees_checked") is True, "final system: every tree was tested")
    require(index_summary["outcome"] == "PASS", "index data: every index test passed")
    require(final["outcome"] == "PASS", "final system: the sweep passed")
    require(final["n_neg"] == final["b"] == final["b_index"] == index_summary["b"],
            "count: n_- = b (the number of negative directions equals the dimension of the free space)")
    require(final["index_consistent"] is True and final["global_leaf"] is True,
            "count: the keys of the final system are those of the index tests, and the global leaf is added once")
```

### P/elimination/factor.py:1136–1159

```python
        r_all = rank_set.reduce_sum(self.r)[:n]
        rounds_total = self.rounds + len(self.forms) + 1
        apriori = torch.full((n,), 2.0 ** -104 * rounds_total * 10 * (cx + 1) * n, dtype=FLOAT64, device=dev)
        sur = (r_all * (1 + 2.0 ** -51) + apriori) * SUM_FACTOR
        if self.vector_test:
            vt = float(((self.y[0] + self.y[1]).abs() / (sur + n * 2.0 ** -98)).max())
        else:
            vt = 0
        for addend in self.addends:
            if int(rank_set.reduce_sum(addend.checksum_acc)) != addend.form.checksum:
                raise ArithmeticFault('checksum of an addend differs from its stored value', kind='checksum')
        rank_set.check_flags()
        if not (bool((sur[:k] < self.delta).all()) and bool(torch.isfinite(sur).all())):
            raise ArithmeticFault('surplus %.2e not below the shift %.2e' % (float(sur[:k].max()), self.delta),
                                  kind='surplus')
        if not vt <= 1:
            raise ArithmeticFault('vector test %.2e exceeds 1' % vt, kind='vector_test')
        S = self.S
        if self.n2 > 0:
            n2 = self.n2
            S.expo = self.e[k:].clone()
            S.sur = (sur[k:] + n2 * (cx + 1) * 2.0 ** -GRID_BITS) * SUM_FACTOR
            S.diag = rank_set.reduce_sum(self.diag_s)[k:].clone()
            S.checksum = int(rank_set.reduce_sum(self.checksum_s))
```

### P/elimination/kernels/factor.cu:291–310

```cpp
  double digits[V][CX + 1][L] = {};
  accumulate_digits<L, CX, V>(digits, res + i * res_ld + j0, chan_stride, modulus_system);
  const double sc1 = mul_rn(alpha, pow2i(-b)), sc2 = pow2i(-b);
  const double bound = mul_ru(pow2i(2 * b), 1. + 0x1p-40);
  int bad = 0;
#pragma unroll
  for (int v = 0; v < V; v++) {
    const int j = j0 + v;
    if (j >= n) continue;
#pragma unroll
    for (int c = 0; c <= CX; c++) {
      const i64 o = i * ld + j * (CX + 1) + c;
      double h, l, third;
      bad |= crt_finish<L>(digits[v][c], modulus_system, bound, sc1, sc2, c_hi[o], c_lo[o], h, l, third);
      c_hi[o] = h;
      c_lo[o] = l;
    }
  }
  if (bad) atomicOr(flags, 2);
}
```
