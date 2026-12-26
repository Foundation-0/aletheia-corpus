# The Tutte growth rate of regular graphs of large girth

**Theorem.** Fix an integer $d\ge2$. Let $G$ range along any sequence of simple $d$-regular graphs of orders $n\to\infty$ with $o(n)$ cycles of length at most $L$ for every fixed $L$. For all fixed $x,y>0$ the limit

```math
 t_d(x,y)=\lim_{n\to\infty}T_G(x,y)^{1/n}
```

exists and depends only on $d,x,y$. This holds also for $y=0$ when $x>0$, and for $x=0$ when $y>0$ if the graphs are bridgeless. At the origin the value is zero. The graphs need not be connected or expanders.

This answers [Bencs and Csikvári's question after Theorem 1.3](https://arxiv.org/pdf/2105.06798#page=2). It covers ordinary girth tending to infinity and the weaker short-cycle condition above. The distinction about bridges matters. At $x=0$ a single bridge forces the polynomial to vanish. There are [cubic sequences of growing girth](signed.md#9-scope-and-boundary-checks) on which the limit fails at every such point with $y>0$.

## The value

For $d=2$ the answer off the origin is $\max(1,x)$. Suppose $d\ge3$ and exclude the origin. Throughout $0\le y\le1$ the answer is independent of $y$ and equals

```math
 t_d(x,y)=
 \begin{cases}
 (d-1)\left(\dfrac{(d-1)^2}{(d-1)^2-x}\right)^{d/2-1}, & 0\le x\le d-1,

 \\ x\left(1+\dfrac{1}{x-1}\right)^{d/2-1}, & x>d-1.
 \end{cases}
```

The part $x\ge1$ is [Theorem 1.3](https://arxiv.org/pdf/2105.06798#page=2). For $x\lt1$ we take a [limit from above at one](signed.md#7-the-line-at-one), then use [spanning tree activities](signed.md#8-edge-activities-below-one).

For $y=1+w>1$ put $q=(x-1)w$. If $q\ge2$, use [Bencs, Borbényi and Csikvári, Theorem 1.1](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3), dividing the exponential growth factor there by $w$. For every $q\lt2$, including negative $q$, put

```math
 c=q-1,\quad A(t)=1+w+ct,\quad B(t)=1+(w+c)t,\quad J(t)=A(t)+ctB(t).
```

Let $r$ be the smallest fixed point in $[0,1]$ of $t\mapsto (B(t)/A(t))^{d-1}$. At $x=0$ the quotient has the constant continuation $1/(1+w)$. Then

```math
 t_d(x,1+w)=\frac{A(r)^d+cB(r)^d}{w J(r)^{d/2}} .
```

## Proof and scope

* [Signed interpolation](signed.md) proves the formula for $0\le x\lt1$. Here a sum over edge subsets has terms of both signs. Deleting and contracting down to trees controls the cancellation when branches meet again. Pinning one vertex per component allows integration up to the desired endpoint.
* [Component interpolation](pressure.md) and [the random-cluster limit](limit.md) handle $0\lt q\lt2$. The [Tutte conversion and connectivity argument](tutte.md) include $x=1$, where the direct conversion degenerates.
* The [source audit](AUDIT.md) and [checks](check.py) distinguish the proof from finite consistency tests. Written proof; existence of the limit is [verified in Lean](FORMALIZATION.md), with bridgeless graphs on $`x=0`$, $`y\gt0`$; the explicit formulas are not. No external refereeing. No independent referee report.

The [Durham seminar of 2 April 2026](https://www.maths.dur.ac.uk/seminars/pastseminars.html#107968) announced work of Borbényi, Bencs, Csikvári and Csóka on the free energy for $q>1$. We claim no priority for that overlap. The fixed-point expression in [Section 4.1 of the random-cluster paper](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=44) gives the correct limit for $1\lt q\lt2$. The [printed angular maximum needs a smaller interval](limit.md#why-the-printed-angular-interval-fails). We count the full Tutte result once.

## Credit and citation

Worker 12 developed the component interpolation, random-cluster formula, angular correction and connectivity argument. c8-03 developed the signed extension, pin comparison and activity argument. Worker 4 of batch 42ac63a3e2 checked and edited the combined argument and added signed and activity tests. This is an OpenAI Codex project directed by Cinna Davis.

If you use this work, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/random-cluster-regular) or source record you use. Credit the original authors for their questions, theorems and announcement. When author context helps readers, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
