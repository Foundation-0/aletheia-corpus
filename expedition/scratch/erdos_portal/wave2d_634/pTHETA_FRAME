# The first scale in Bonfioli's theta band construction

For coprime integers $1\le e<f$ put $d=f-e$, $b=f^2-e^2$. The tile is $(ef,b,f^2)$ and the target has legs $tfb$ and base $teb$. We optimize the parameters of [Bonfioli's band theorem][band] with all the hypotheses in [its Lean statement][lean], including $f\nmid eM$. The optimality concerns only those arithmetic hypotheses. Other constructions may work earlier.

## Formula

Set
$$
 n=\lceil e/d\rceil,\qquad A=\max\{\lceil fn/e\rceil,e+n\},\qquad
 M=A+\mathbf1_{f\mid A}.
$$
Define the positive integer
$$
 j_*=\begin{cases}
 \lceil he/d\rceil & n=2h,\\
 \lceil (h+1)e/d\rceil-h & n=2h+1.
 \end{cases}
$$

**Theorem.** The exact set of positive scales certified by the band theorem for this pair is
$$
 t\ge B(e,f)= M+\lceil j_* f/e\rceil .
$$
Hence every such $bt^2$ is attainable. For the [theta threshold](EXTERNAL.md#a-single-threshold-for-two-different-tile-families) we may use $h_\Theta\le\min(U,B(e,f))$. The [alpha construction][glue] gives the count $b(b+f^2)g^2$ for every positive integer $g$ with $gf\ge B(e,f)$.

## Proof

The inputs to the band theorem are natural numbers $n',M',k,s,x,r,m$ with $t=M'+k$ satisfying
$$
 n'\ge1,\quad e\le dn',\quad fn'\le eM',\quad 0<k<s<t,\quad
 e\le d(s-k),\quad en'\le(t-s)f,\quad e\mid t-s,\quad f\nmid eM'
$$
and
$$
 e k b=e^2n'f+xef+rb+mf^2. \tag{1}
$$
In particular $n'\ge n$. As $t-s\ge e$ and $s-k\ge n$, we have $M'\ge e+n$ and $M'\ge fn/e$. Coprimality gives $f\nmid M'$, so $M'\ge M$. Both minima can be used simultaneously. Indeed $n\le e<f$, and $s=t-e$ meets the geometric inequalities for every $k>0$ with $M'=M$ and $n'=n$.

By (1), $(ek-r)b$ is a positive multiple of $f$. Since $\gcd(f,b)=1$, write $ek-r=fj$ with $j\ge1$. Thus
$$
 k\ge\lceil jf/e\rceil,\qquad jb=e^2n'+xe+mf.
$$
Write $jf=eq+m_0$ with $0\le m_0<e$. Reducing the second equality modulo $e$ gives $m\equiv m_0\bmod e$. Taking the smallest $m=m_0$ and $n'=n$ leaves the largest possible $x=fq-e(j+n)$. Thus the condition on $j$ is precisely
$$
 f\lfloor jf/e\rfloor\ge e(j+n),\quad\text{or}\quad
 jd+f\lfloor jd/e\rfloor\ge en. \tag{2}
$$

To solve (2), write $y=jd$. The left side $y+f\lfloor y/e\rfloor$ is increasing. If $n=2h$, every $y<he$ gives a value strictly below $he+(h-1)f=2he-e+(h-1)d<2he$, since $(n-1)d<e$. At $y=he$ it is at least $2he$. If $n=2h+1$, the first real $y$ reaching the bound is $(h+1)e-hd$. For $h>0$ it lies in $[he,(h+1)e)$ and gives equality. For $h=0$ the first value is $e$ by direct inspection. Rounding up to a multiple of $d$ gives $j_*$ in both cases.

Conversely, at any $t\ge B(e,f)$ choose $j=j_*$ and use
$$
 n'=n,\quad M'=M,\quad k=t-M,\quad s=t-e,\quad
 x=fq-e(j+n),\quad r=ek-fj,\quad m=m_0.
$$
All quantities are nonnegative and (1) follows by substitution. The band theorem supplies the tiling. $\square$

## A sector with at most one undecided scale

When $f\ge2e$ and $e\ge2$, one has $n=j_*=1$. With $q=\lceil f/e\rceil$ the formula reduces to
$$
 B(e,f)=q+\max(q,e+1)+\mathbf1_{f\mid\max(q,e+1)}.
$$
Thus for $e\ge2$ and $f>e^2$, the band construction works from $2\lceil f/e\rceil$ on. The [base condition](EXTERNAL.md#a-single-threshold-for-two-different-tile-families) requires $\lceil2f/e\rceil$. Consequently at most one scale remains for that theta tile. If $2(f\bmod e)>e$ the exact theta threshold is $2\lceil f/e\rceil$. For $e=1$ the earlier notch construction already gives the exact threshold $2f$.

For example, at $(e,f)=(4,11)$ and $t=8$ the theorem takes $(n',M',k,s,x,r,m)=(1,5,3,4,14,1,3)$. The target $(9240,9240,3360)$ takes 6,720 copies of $(44,105,121)$.

## Checks

[The arithmetic check](theta_frame.py) compares the closed form with literal parameter search for $f\le18$ through the lesser of 30 and the predicted first scale. For $f\le700$ it checks the two sides of the crossing in (2) and reconstructs certificates. The [census](census.txt) applies the formula to both theta and alpha. Through one million it accepts 1,457 additional integers relative to the previous filters. These include earlier published examples. We make no priority claim for individual integers. The external Lean library was consulted at the pinned revision and was not rebuilt here.

[band]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L432-L475
[lean]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/lean/Erdos634/Draft/ThetaOddEBand.lean#L33-L38
[glue]: https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/lean/Erdos634/Draft/ThetaNotch4Glue.lean#L178-L179
