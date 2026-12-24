# Wave 3 depth-2 unlocks

| Unlock | Verdict | Checks | Exact result |
|---|---|---:|---|
| U-1 | **SURVIVES** | 2,499 | All 342 contents classified. The 49 one-vector cases are precisely the palindromic cases and all have unit critical roots. |
| U-2 | **FALSIFIED** | 2,229 | 38 of 465 extremal cubics split, including the golden case. There are 48 subextremal unit boundaries in the rational-spin classification through $n=30$. |
| U-3 | **FALSIFIED** | 2,300 | No nonzero affine ladder on ≥10 consecutive Pell samples. AeST has the expected simple-zero valuation on the $p$-adic approach. |
| U-4 | **KILL_GATE_TRIPPED** | 1,204 | Zero recoveries on stored certificates. The snapshots yielded zero explicit rational Frobenius balls of the requested form. |
| U-5 | **SURVIVES** | 1,514 | The exact al-Kāshī chord quotient is the Cayley half-angle map. The two outputs have norms $-1$ and $+1$. |

The 9,746 checks include arithmetic, source checks and Git blob inventory checks. Each verifier returned byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. The [verdicts](U1_U5_EXACT_VERDICTS.json) preserve the exact rows, snapshot refs and output hashes. Polynomial coefficients in the JSON are in descending degree order. Rational values are serialized as integers or rational strings.

## U-1 · Free-field Hagedorn reflection

Use $y=\sqrt{x}$, denominator $D=(1-y^2)^3$, and one-letter numerators $y^2+y^4$, $6y^4-2y^6$, $4y^3$ for a real scalar, vector and Weyl fermion. In particular, $(6,1,4)$ reproduces the $\mathcal N=4$ numerator and $(1+y)^4(y^2-4y+1)$. The verifier tested both the cleared polynomial $P=D-N$ and the numerator after exact cancellation. [Continuum calibration](https://github.com/Foundation-0/continuum/pull/83)

The reflection constant is $2n_v$ and $P^*-P=(2n_v-2)D$. Since $P(1)<0$, the only denominator factors that can cancel are powers of $1+y$. They are palindromic, so the classification survives cancellation. When $n_v=1$, $P$ is monic with constant term $1$, hence every irreducible factor is monic with constant term $\pm1$. For each content the verifier factors over $\mathbb Z$, uses exact root counting on $(0,1)$ and computes the norm from the critical factor’s constant and leading coefficients. The one-vector family also has a degree-three equation in $u=y+y^{-1}$, namely $u^3-(n_s+6)u-4n_f=0$. All 49 cases reproduce this reduction by a resultant.

The one-vector critical degrees are $2,3,4,6$ with counts $5,1,9,34$. Unit roots also occur outside that family. The census includes 48 vector-free contents and $(n_s,n_v,n_f)=(2,3,3)$ with a unit root.

## U-2 · Extremal and subextremal Kerr

The verifier takes the exact Sylvester resultant for each extremal discriminant. All 465 are positive nonsquares. The 38 reducible cubics have a rational factor and an irreducible quadratic, and their splitting fields are recorded individually. The 427 irreducible cubics split in $\mathbb Q(\alpha,\sqrt\Delta)$ with Galois group $S_3$. Beyond $(1,1)$, $(2,2)$ already has the rational root $2$. Scale multiples at $m=n$ account for 29 of the 37 additional reducible cases. The remaining eight are also listed. The earlier extremal uniqueness claim for the unscaled golden quadratic holds. [Kerr source and rational-factor parametrisation](https://github.com/Foundation-0/fractals/pull/68)

For $t\in\mathbb Q$, a quadratic unit factor must be $X^2+rX+b$ with $b=\pm1$, where $r$ is the remaining rational root. Coefficient comparison with the depressed cubic gives $r^2=2n^2+b$ and $-rb=n^2mt$. Thus the signed Pell equations and $t=|r|/(n^2m)$ describe all such candidates. For $n\ge2$ in either Pell family, the smaller positive quadratic root is on the lower branch. For $b=+1$, it is below $1<n\sqrt{2/3}$. For $b=-1$, the positive rational root $r$ lies above the fold, leaving the positive quadratic root below it. Multiplication by $3+2\sqrt2$ generates infinitely many admissible Pell solutions, and $m=1$ already gives $t<1$ for $n\ge2$.

The smallest subextremal witness is $(n,m,t)=(2,1,3/4)$, with $\chi=24/25$ and $\sqrt{1-\chi^2}=7/25$. The cubic is $(X+3)(X^2-3X+1)$, with lower root $(3-\sqrt5)/2$ of norm $+1$. The explicit rational-$t$ gate is falsified within $1\le m\le n$. A rational horizon radical alone only implies $t^2\in\mathbb Q$.

## U-3 · Valuation ladders

For the 40 consecutive odd indices $j=2k+1$, $D_k=P_j$. The $2,3,7$ defect valuations are flat at $2,0,0$. At $5$ the defect valuation is zero off multiples of three and $-2(1+v_5(j))$ on them. This gives spikes rather than a nonzero constant slope over the required consecutive window. It also gives a genuine **nonconsecutive** index-arithmetic ladder. The verifier checks 12 terms at $j=3\cdot5^a$ by modular powering, yielding $-2(a+1)$. For the index law, the Pell matrix $A$ satisfies $A^3=2I+5A$. On expanding $(2I+5A)^m$, its first off-diagonal term has $5$-valuation $1+v_5(m)$ and all higher terms have larger valuation. The consecutive-sample gate therefore remains falsified even though the sparse subsequence has a ladder. [Pell defect source](https://github.com/Foundation-0/physics0/pull/23), [Sabra comparison](https://github.com/Foundation-0/fractals/pull/69)

At $B=\lambda=1$, the source Hessian gives $S=\delta$ and $\Delta_3=\delta/[16(8+\delta)]$ with $\delta=r-8$. The 200 distinct rational points comprise 25 positive and 25 negative powers of each of $2,3,5$ as offsets, and 50 other reciprocal offsets. Positive powers approach in the corresponding $p$-adic topology. Reciprocal powers and reciprocal integers approach in the real topology. The numerator Newton point is $(1,0)$ and the denominator points are $(0,v_p(128))$ and $(1,v_p(16))$. For $\delta=p^j$ and $j>v_p(8)$ this gives $v_p(S)=j$ and $v_p(\Delta_3)=j-v_p(128)$, with a tie at $p=2,j=3$. For $\delta=p^{-j}$ in the matching valuation, $v_p(\Delta_3)=-v_p(16)$. The affine law on the $p$-adic approach comes from the simple zero and a denominator that is nonvanishing at the cliff. [AeST Hessian source](https://github.com/Foundation-0/gravity/pull/40)

## U-4 · Stored enclosure audit

The pinned audit covered both main branches, all 10 open point-charges heads, all 27 open incentre-lattices heads, and the cited merged point-charges PR #26 head. It read 430 and 764 distinct blobs, respectively, parsed 75 and 73 JSON blobs including compressed records, and recorded the candidate source paths. Source review covered the Hessian, Krawczyk, Bareiss, Gram and Voronoi candidates identified by the text inventory.

The Maxwell $n=8$ receipt stores location enclosures and bounds on $\|I-YH(X)\|_\infty$. Its midpoint inertia and interval determinant arise from the Hessian reconstruction in the verifier. The open exact Maxwell study uses a preconditioned Krawczyk bound as well. The lattice studies use exact or interval Gram forms, geometric inequalities, and bounds on changes in lattice coordinates. A Krawczyk contraction, a location radius, or a bound on lattice step length cannot supply the radius of the requested Frobenius Hessian or Gram ball. The audit counts explicit stored centres with a Frobenius norm radius. Constructing new balls from reconstructed interval matrices would be a different test. [Merged Maxwell certificate](https://github.com/Foundation-0/point-charges/pull/26), [Open Maxwell verifier](https://github.com/Foundation-0/point-charges/pull/39)

For a ball of radius $\rho$, exact inertia of $B-\rho I$ decides forced positivity. If $B+\rho I$ is positive definite but positivity is undecided, the negative-eigenvalue square sum can still force non-PD. Exact Schur pivots, including a two-by-two pivot when every diagonal vanishes, and exact spectral bounds exercise these branches on seven synthetic controls plus one off-diagonal inertia control. For instance, $\operatorname{diag}(-4/5,-3/5)$ with $\rho=1$ gives a recovery at equality. There were zero recoveries on stored certificates. [Sharp enclosure theorem](https://github.com/Foundation-0/continuum/pull/83)

## U-5 · Chord halving in two quadratic fields

For $C=2\sin\theta$, $S=2\cos\theta$ and $0<\theta<\pi/2$, the Lean circle factorisation gives $(2-S)(2+S)=C^2$ after normalisation and relabelling. The same rationalised chord square appears in the repository’s exact Python rows. The positive half-chord and its complementary chord therefore have ratio $C/(2+S)$. On writing $t=C/S$, this is identically $h(t)=t/(1+\sqrt{1+t^2})$. The inverse Cayley chart and al-Bīrūnī dip ratio are checked in the same coordinate.

The verifier evaluates $h(1)=\sqrt2-1$ and $h(1/\sqrt3)=2-\sqrt3$ in quadratic fields and multiplies by the conjugates to obtain norms $-1$ and $+1$. The existing polygon study uses the exact expression $2-\sqrt3$ to test the circumscribed 12-gon, and the horology study uses rational approximants to both radicals. The qualifying result is the common exact chord operator with its positive branch and the two unit certificates. The al-Battānī material reviewed is a corpus/table reference. The Abū al-Wafāʾ reference is part of an optical and isoperimetric study. Neither supplies the exact identity used here. This result attributes the transfer to the stored al-Kāshī identity and the al-Bīrūnī chart reconstruction. [Al-Kāshī theorem](https://github.com/Foundation-0/bayt-al-hikma/blob/b6e008cddf75fcbd802c14f9efe248894749c5d3/studies/classical-laurent-biruni-kashi-lean4/ClassicalAlgebraAndOpticsHeritage.lean), [12-gon test](https://github.com/Foundation-0/bayt-al-hikma/blob/b6e008cddf75fcbd802c14f9efe248894749c5d3/studies/kashi-polygon-acceleration/test_kashi_acceleration_r5.py), [Al-Bīrūnī conditioning analysis](https://github.com/Foundation-0/bayt-al-hikma/pull/38)

## Replay

Run each `test_u*.py` with the listed interpreter flags. U-1 requires SymPy 1.14.0, either installed in the interpreter environment or passed via `--dependency-path`. U-4 takes the snapshot directory with the two clones, numbered `refs/audit/pr-<number>` refs, and each repo’s `<repo>-prs.json` `gh pr list --json number,headRefOid` output. The pinned refs are in the verdicts. U-5 takes `--repository <checkout>` at the recorded main revision to reproduce the source-file checks. No Lean build or GPU job was run.

## Public pull requests

- U-1 · [continuum#85](https://github.com/Foundation-0/continuum/pull/85) · `df96ae66648bbd38317b7d59885479f68c57d231`. The census and trace-cubic reduction occupy a study directory disjoint from #83 and #84.
- U-5 · [bayt-al-hikma#39](https://github.com/Foundation-0/bayt-al-hikma/pull/39) · `59fbe30361dec6c7329f563873f663283eabb91b`. The study adds the chord quotient and both exact field evaluations.

Both remote verifiers and certificates match the local bytes. The commits use Ahraz Arifuddin <shahid@askaconsult.com>. The temporary clone tree was removed via Python `shutil.rmtree` before opening either PR.
