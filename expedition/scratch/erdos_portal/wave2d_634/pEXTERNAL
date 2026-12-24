# Reducing the W and equal-coefficient cases

Here $e,f$ are coprime positive integers with $e<f$, $d=f-e$, $b=f^2-e^2$, and $\tau=(ef,b,f^2)$. All scale variables below are positive integers. We allow reflections and T-junctions. A rejection of one tile and one target has no force against another realization of the same count.

This is a mathematical deduction from the linked statements. We inspected the statements and source files. We did not rebuild the external Lean developments or independently certify every geometric input.

## One undecided scale at most for W

Write $W_M$ for the triangle with sides $Mfb,Me(2f^2-e^2),Mf^3$, tiled by $\tau$. Its count is $(2f^2-e^2)M^2$. Define $M_W$ to be the first feasible scale.

* If $e=1$ or $d=1$, then $M_W=f$.
* If $e,d\ge2$ and $2e<f$, then $M_W=\lceil f/e\rceil$.
* If $e,d\ge2$ and $2e>f$, put $k=\lceil f/d\rceil$. Then $M_W\in\{k,k+1\}$.

In every case the scale set is exactly $M\ge M_W$. The only possible question in the last case is feasibility at $k$.

**Proof.** Bonfioli's [Theorem W and imported statements I1–I3][W] give the endpoint rows, exclude $Me<f$, and supply a tiling when $e,d\ge2$, $Me\ge f$ and $(M-1)d\ge f$. If $2e<f$, then $Me\ge f$ implies $M\ge3$, hence $(M-1)d\ge f$. If $2e>f$, the [W-gap theorem][gap] excludes $Md<f$ whenever $Me\ge f$. At every $M\ge k+1$ both sufficient inequalities hold. Equality $2e=f$ forces the endpoint pair $(1,2)$.

**Boundary of the inference.** The isosceles target with base angles $\beta$ has count $(3f^2-e^2)M^2$. The same sufficient inequalities give a construction there, and I1 excludes $2Me<f$. The W-gap theorem is specific to W. It supplies no converse for the isosceles target. The [two remaining edge inventories at the W scale $k$][words] are necessary conditions.

[An exact filling test](W_NOTCH.md) shows why the undecided scale cannot be reached by retaining the first cut and rearranging the rest of the W construction with the same two directions for the remaining tiles' $a,c$ edges as specified there. At scale three [all directions in the remainder](W_REMAINDER.md) are ruled out if the initial pieces are retained. The unrestricted case remains open.

## A necessary band for beta

Let $T_M(e,f)$ have legs $Mf^3$ and base $Me(3f^2-e^2)$, with tile $\tau$. Every tiling at $M\ge2$ satisfies

$$
(2M-1)e\ge f.
$$

When $e=1$, [Bonfioli, Corollary 1.7(b)][half] excludes $2M\le f$. For $e\ge2$, Corollary 1.9(b) excludes $2Me<f$, and Bonfioli's [band theorem][band] excludes $f\le2Me<f+e$. This gives the stated inequality. It is strict for $e\ge2$ by coprimality.

Consequently at $M=2$ and $f>3$ the only remaining range is $f/3<e<f$. The sufficient construction requiring $(M-1)(f-e)\ge f$ cannot apply at this scale. [Proposition 7.2][two] settles the pairs with $f\le4$. The census combines this band with the [apex bound](../beta2/BAND.md), $M(f^2-e^2)\ge f(e+1)$. The [height bound](../beta2/HEIGHT_BOUND.md) strengthens this to $M(f^2-e^2)\ge f^2$, so that $e/f<1/\sqrt2$ at scale two. The [border case](../beta2/EXACT_HEIGHT.md) further requires $2b\ge f(f+1)$ at scale two. The [orientation argument](../beta2/DESCENT.md) also forces $e/f<0.67094$ at scale two. The [extra descent cost](../beta2/MARGIN.md) sharpens this to $50000e+11250<33547f$. The census omits the small-case table. Even excluding the full remaining range for $T_2$ would require checking the other rows and representations before excluding an integer.

## A single threshold for two different tile families

The following two geometries have the **same** count $bt^2$.

| Geometry | Tile | Target sides | Parameters |
| --- | --- | --- | --- |
| $\Theta_t$ | $(ef,b,f^2)$ | $(tfb,tfb,teb)$ | $e<f$ |
| Double-angle $\Omega_t$ | $(e^2,b,ef)$ | $(teb,teb,tfb)$ | $e<f<2e$ |

Use $\Omega_t$ only in its stated range. Set

$$
n=\left\lceil\frac e d\right\rceil,\quad k=n+1=\left\lceil\frac f d\right\rceil,\quad
L=\left\lceil\frac{fk}{e}\right\rceil,\qquad
U=f\left\lceil\frac{ne}{b}\right\rceil+
\max\left(\left\lceil\frac{fn}{e}\right\rceil,n+\left\lceil\frac{en}{f}\right\rceil\right).
$$

**Threshold lemma.** For fixed $(e,f)$, the theta scales form exactly $[h_\Theta,\infty)\cap\mathbb N$ with $L\le h_\Theta\le U$. The scales attained by **at least one** of the two rows form exactly $[h,\infty)\cap\mathbb N$, where

$$
\begin{cases}
L\le h=h_\Theta\le U & (f\ge2e),\\
k\le h\le h_\Theta\le U & (f<2e).
\end{cases}
$$

**Proof.** Bonfioli's [theta base condition][base] requires nonnegative integers $x,y,z$ with $teb=xef+yb+zf^2$ and $z\ge f$. We give the arithmetic step from the [November reduction][nov] in a short form. Since $\gcd(b,f)=1$, we have $te-y=mf$ with $m>0$. Then $xe+zf=mb$. If $md<f$, reduction modulo $f$ gives $x\equiv md\pmod f$, so $x\ge md$ and $zf\le m(b-de)=mdf$, impossible. Hence $m\ge k$ and $t\ge L$. Conversely if $t\ge L$, take $x=kd-f$, $y=te-kf$ and $z=kd+e$. This proves sufficiency for the integer equation alone.

Since $L\ge n$, every feasible theta scale satisfies the hypothesis $e\le dt$ of Bonfioli's [unit extension][step]. It carries any such tiling to scale $t+1$. The [notch construction][notch] supplies every $t\ge U$. This proves the first statement.

When $e<f<2e$, Bonfioli's [Theorem F][F] excludes $(t-1)d<e$ for $\Omega_t$, including $t=1$. His [strip construction][strip] extends any feasible double-angle tiling by one scale because $t\ge n+1$. Thus its set is empty or a terminal interval starting at or above $k$. Taking the union gives the result, without deciding whether the double-angle row ever occurs for that pair. The strip is a written proof for general parameters. Its special Lean instance at $(2,3)$ alone would not suffice.

**A second upper bound.** The [optimized band construction](THETA_FRAME.md) gives $h_\Theta\le\min\{U,B(e,f)\}$. Its arithmetic criterion is exact for that construction.

**Further manuscript bounds.** The [scale-three obstruction](DOUBLE_THREE.md), [scale-four refinement](DOUBLE_FOUR_FINISH.md) and [scale-five estimate](DOUBLE_FIVE_BAND.md) raise the lower bound for the union when $e<f<2e$ to
$$
h\ge\max\{k,5+\mathbf1_{5f<7e}\}.
$$
Indeed $k\ge3$ and the theta inequality $tu\ge vk$ with $(u,v)=(e,f)$ rules out $t\le4$ throughout this interval. Otherwise $f/e\le4/3$ would imply $k\ge4$, again impossible. When $5f<7e$ one has $k\ge4$. A theta tiling at five would require $f/e\le5/4$, hence $k\ge5$, which again contradicts $5e\ge fk$.

**Eliminating the choice of parameters.** For a fixed coefficient $b$, enumerate the finitely many factorizations $b=dr$ with $0<d<r$, $d\equiv r\pmod2$. Keep those with $e=(r-d)/2$, $f=(r+d)/2$ coprime. If the list is nonempty, the minimum of the corresponding $h$ values gives a single threshold for this coefficient. One can test the disjunction of all listed realizations by binary search between the least lower and least upper bounds, given exact fixed-instance decisions. This eliminates the need for any existence test at unbounded double-angle scales. It gives no closed formula for the unknown first scale. When deciding $N$, all representations $N=bt^2$ and all other families still matter.

**Large prime factors.** If $p$ divides $N$ exactly once, then $p$ divides $b$. Put $r=f+e$. Both rows require $r/d=2f/d-1\le2t-1$. In the double-angle row $d<f/2$, so $k\ge3$. In the theta row $te\ge fk$ implies $k\le t-1$. Equality would imply $f\ge td$ while $f\le(t-1)d$. Thus $k\le t-2$, giving $t\ge4$ and $r/d\le2t-5$. As $p\le r$ and $rd=N/t^2$, the bounds give

$$
p^2\le \frac{11N}{36}
\quad\text{for the union},\qquad
p^2\le\frac{2t-5}{t^2}N\le\frac{N}{5}
\quad\text{for theta alone}.
$$

For double-angle at $t=5$ we have $r/d\le6$, hence $p^2\le6N/25$. For $t\ge6$ the bound $(2t-1)/t^2$ decreases from $11/36$. The last inequality follows from $(t-5)^2\ge0$. These restrictions are specific to the two rows.

## Source boundaries

* [Beeson and Roșu][BR] state the prime criterion $p=2,3$ or $p\equiv1\pmod4$. The final prime corollary uses the separately built classification library. [Harries's corrected proof][H19] identifies the superseded inputs in his July version.
* [Harries's Group 2 rows][rows] apply to primitive integer tiles $c^2=a^2+ab+b^2$, with the two short sides ordered as in his table. Write $R=\lceil a/b\rceil+\lceil b/a\rceil$. His [addition and generator windows][windows] give all scales from $3R$ for E, I, III and IV and from $\lceil3R/2\rceil$ for V and II. These are additive sets with finite gaps. Additivity alone does not give unit extension below the stated bounds.
* [Bonfioli v7][census] reports all $1\le N\le400$. [The v8.1 release][v81] lists 505 selected additional counts through $10^6$ with distinct evidence levels. The list is incomplete. The credits separately identify the uses of Paliy's constructions and previous exclusions.

[W]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3W2.tex#L98-L141
[gap]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L188-L224
[words]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L295-L307
[base]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/lean/Erdos634/Draft/ThetaKill.lean#L119-L147
[nov]: ../../2026-11-19/next/norm91/RESULT.md
[step]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/lean/Erdos634/Draft/ThetaUnitStep.lean#L61-L71
[notch]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L368-L431
[F]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_primes_and_N200.tex#L645-L659
[strip]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v5_supplement.tex#L20-L45
[BR]: https://github.com/mjbeeson/TriangleTilingPrimeLean/tree/7880520e81b39e48af61ebf59548ccccfe2d8371
[H19]: https://github.com/jphme/math-problems/tree/d58c595862433a85ef3dafbbb8c22fc5c33638f2/no19tiling
[rows]: https://github.com/jphme/math-problems/blob/d58c595862433a85ef3dafbbb8c22fc5c33638f2/progress634/progress634.tex#L362-L392
[windows]: https://github.com/jphme/math-problems/blob/d58c595862433a85ef3dafbbb8c22fc5c33638f2/progress634/progress634.tex#L1094-L1222
[census]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/README.md
[v81]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/RELEASE_NOTES_v8.1.md
[half]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/README.md#L139-L147
[band]: https://github.com/ElVec1o/formalizing-triangle-tiling-in-lean/blob/d7281309fe69632fa19309f9fcd4dee6da7f03e3/lean/Erdos634/Draft/LaczFormalMJFinal.lean#L75-L86
[two]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/README.md#L200-L201
