# Forbidding a multiple of an optimal period

*Joint work with Cinna Davis, building on the [two interval counts](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/nonmixed-gap-packing/PROOF.md#the-two-interval-counts) of the nonmixed packing theorem at `dadaaae8c`.*

Write $\mu(D)$ for the supremum of upper densities of a set of integers avoiding the positive differences in $D$. The counting lemma for two nonmixed gaps says more than the density formula. Every occupied site starts one of two blocks, and only one of them is tight. Forbidding a long run of tight blocks therefore costs density, however far away the new forbidden distance is.

## A strict loss for every multiple

Fix positive integers $p,q,h$ and an integer $c$ with $c/q\lt h/p$. Suppose that in every set avoiding $D$, each occupied site starts either a block of length $p$ containing at most $h$ occupied sites or one of length $q$ containing at most $c$. Then for each integer $t\ge1$

```math
\boxed{\mu(D\cup\{tp\})\le
 \max\left\{\frac{th}{tp+1},\frac{th+c}{tp+q}\right\}\lt\frac hp .}
```

At each occupied site take a permitted block, and at an empty site take a singleton. After $t$ consecutive first blocks the next site must be empty, because it lies at distance $tp$ from the start of the run. Group each run of first blocks with the following singleton or second block. Both ratios increase with the length of the run, so a run of length at most $t$ gives the displayed maximum. The unused final segment has length at most $tp+q+1$, independently of the interval.

## The nonmixed case

Take coprime $a>b>0$, positive $k,m$, and

```math
M=\{ia+jb:0\le i\le k,\ 0\le j\le m,\ i+j>0\},\qquad L=ka+mb .
```

Write $a-b=(k+m+1)d+r$ with $0\lt r\lt k+m+1$. For $r\le m$ use

```math
(p,h)=(L+b,\ b+kd),\qquad(q,c)=(L+a,\ a-m(d+1)).
```

Exchange the two pairs for $r>m$. The integer in the counting lemma falls on one side or the other of $d+1$, which gives the required alternatives, including when the smaller count is impossible. Thus for every $t\ge1$, forbidding $tp$ strictly lowers the density below the nonmixed value $h/p$.

The three-distance and two-gap results meet at $a=3$, $b=k=m=1$, where $`M=\{1,3,4\}`$ and $\mu(M)=2/7$. We get an exact four-distance family

```math
\boxed{\mu(\{1,3,4,7t\})=\frac{2t}{7t+1}.}
```

Here the two pairs are $(7,2)$ and $(5,1)$. Cross multiplication gives a difference of $t-1$ in favour of the first ratio. Modulo $7t+1$ take $7j$ and $7j+2$ for $0\le j\lt t$. Successive gaps are $2,5$, with the last $5$ increased to $6$. This avoids $1,3,4$ and also $7t\equiv-1$. The arithmetic restriction matters: adding $8$ leaves the original density $2/7$ unchanged, witnessed by $0,2$ modulo seven.

## Every single added distance

For every nonempty subset $`H\subseteq\{7t-2,7t,7t+2\}`$ with $t\ge1$,

```math
\mu(\{1,3,4\}\cup H)=\frac{2t}{7t+1}.
```

The same packing works for all three at once since the three differences reduce to $-3,-1,1$ modulo $7t+1$. This settles every extra distance $d$ individually. For $d=2$ the four consecutive forbidden differences give $1/5$. Every remaining $d$ outside the three classes preserves $2/7$, because the differences of $0,2$ modulo seven lie in $0,\pm2$.

For the upper bound read successive gaps in any finite packing. Each is $2$ or at least $5$, and two consecutive twos are impossible. Pair each two with the gap after it, leaving at most one unfinished two. A pair $(2,5)$ has length seven and every other pair has length at least eight. Each unpaired long gap has length at least five.

Forbidding $7t$ or $7t-2$ rules out $t$ consecutive length-seven pairs, by taking their full span or dropping the initial two. Forbidding $7t+2$ rules out $t$ such pairs followed by any pair, since its initial gap is two. Thus a run before a longer pair has length $j\le t-1$, and a run before an unpaired long gap has $j\le t$. The respective bounds on gaps per unit length are

```math
\frac{2j+2}{7j+8}\le\frac{2t}{7t+1},\qquad
\frac{2j+1}{7j+5}\le\frac{2t}{7t+1}.
```

In the second comparison the smallest cleared margin is $t-1$. The final run, unfinished two and initial point contribute at most $2t+2$ to the count. Dividing by the interval length proves the result.

## Checks

[`check.py`](check.py) uses only exact integers and fractions.

- For coprime $2\le a\le7$, $1\le b\lt a$ and $1\le k,m\le4$ with $r\ne0$ and $L+a\le16$, all 768 anchored finite packings satisfy the block dichotomy, and the bound is strict for $t=1,2,3$. Where $tp\le13$, 57 cases also receive an independent upper bound from a potential on the graph of admissible windows.
- For $t=1,2$ and all seven nonempty $H$, the graph potential proves $`\mu(\{1,3,4\}\cup H)\le2t/(7t+1)`$ and a tight cycle attains it. The value $1/5$ at $d=2$ and $2/7$ for every other admissible $d\le16$ are certified the same way.
- The packing modulo $7t+1$ and both cleared run inequalities are replayed for $t\le128$.

These are finite checks of the written argument, not a proof of it.
