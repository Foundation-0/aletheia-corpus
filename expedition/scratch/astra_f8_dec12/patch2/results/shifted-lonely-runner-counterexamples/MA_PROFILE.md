# How far can Ma’s two covers improve under small phase changes?

Keep the speeds of [Zehao Ma’s two certificates](https://doi.org/10.5281/zenodo.25010443) and let each phase move independently by at most $`x`$ turns. For the original phases $`s`$ define

```math
F_n(x)=\min_{|e_v|\le x}\ \max_{t\in\mathbb R}\ \min_{v}\|vt+s_v+e_v\|.
```

Here $`v`$ indexes runners by speed. These are the even speeds through $`2(n+1)`$ except $`8,32,96`$, together with $`3,9`$. The phases use Ma's positive sign convention and may be reduced modulo one after the change.

**Theorem.** For $`0\le x\le1/1000`$, the following table gives $`F_n(x)=a-bx`$ from zero or the preceding endpoint through the stated endpoint. Each bound is attained.

| $`n`$ | Right endpoint | $`a`$ | $`b`$ |
|---:|---:|---:|---:|
| 64 | 33293723/737744370000 | 10213/670000 | 1 |
| 64 | 108333/583922500 | 4584917/301597750 | 105280/1206391 |
| 64 | 153/777260 | 785983/51703250 | 53200/620439 |
| 64 | 11209/55109000 | 751057/49406750 | 16640/197627 |
| 64 | 1881677/3883105000 | 128177/8433000 | 625/8433 |
| 64 | 41002123/83112395000 | 11955377/786678125 | 87668/1258685 |
| 64 | 1/1000 | 161/10618 | 0 |
| 66 | 3231/68680000 | 10131/680000 | 1 |
| 66 | 1/1000 | 3/202 | 0 |

The constant pieces give the minimum on the whole box of radius $`1/1000`$. Their left endpoints are the least phase budgets attaining those values. For $`n=64`$, the first speed pair ceases to determine the answer after about $`0.00004513`$ turns. Five more paths intervene before a cycle of speeds $`128,62,70`$ prevents further improvement. For $`n=66`$ a single pair gives way directly to the cycle $`128,74`$.

## A lower bound valid even when the covering order changes

An edge $`(v,w,k,h)`$ compares times near the $`k`$th crossing of runner $`v`$ and the $`h`$th of runner $`w`$. Put

```math
t_0=\frac{k+h-s_v-s_w}{v+w},\quad f=vt_0+s_v-k,
\quad T=t_0-\frac{e_v+e_w}{v+w}.
```

At $`T`$ the signed displacements from these integers are opposite, the first being

```math
f+\frac{we_v-ve_w}{v+w}
=\frac{(h-s_w)/w-(k-s_v)/v+e_v/v-e_w/w}{1/v+1/w}.
```

On a proposed piece $`y=a-bx`$, check $`0\le f-x`$ and $`f+x\le1/2`$. Thus the displayed quantity is the distance for both runners. Check also, for every other speed $`u`$,

```math
\|ut_0+s_u\|\ge y+x\left(1+\frac{2u}{v+w}\right).
```

By the triangle inequality these other distances at $`T`$ are at least $`y`$ for **every** admissible phase vector. All checks are affine in $`x`$, so the two endpoints suffice.

Along each directed walk in [the checker](check_ma_profile.py), take the weighted average of the displayed distances using weights $`1/v+1/w`$. The phase terms in the numerators telescope. For a walk from $`p`$ to $`q`$ their sum is at least $`-x(1/p+1/q)`$ if the ends differ and exactly zero on a cycle. The checker derives $`a-bx`$ by this substitution and division by the total weight. At least one edge therefore has distance at least $`y`$ for its two runners. At its time $`T`$ every runner has distance at least $`y`$, proving the lower bound.

## Matching upper bound

For runner $`v`$ and integer $`k`$ take the closed interval with centre $`(k-s_v-e_v)/v`$ and half-length $`y/v`$. At the original phases and claimed radius $`F_n(0)`$, sort intervals by left endpoint and keep successive records of the right endpoint. Use a finite chain from one retained interval to its translate by one. The checker confirms the translation and all overlaps. Generating $`-2\le k\le v+3`$ suffices because only a single such chain is needed.

For each successive pair $`(v,k),(w,h)`$ require the first right endpoint to reach the second left endpoint. Writing $`z_v=e_v/v`$ gives

```math
z_v\le z_w+(k-s_v)/v-(h-s_w)/w+y(1/v+1/w),
\qquad -x/v\le z_v\le x/v.
```

Even if some endpoints change order, the chain covers the line when repeated by integer translations. For any time choose the first interval in the repeated chain whose right endpoint reaches it. The preceding right endpoint is strictly earlier and bounds the chosen left endpoint from above.

For each ordered speed pair the checker retains the smallest constant, starts at the upper phase limits and relaxes these inequalities in scaled integers. It then checks all inequalities directly. The same chain works at both ends of every piece, so linear interpolation gives admissible phases throughout. This proves the upper bound and completes the argument.

## Reproduction and scope

Run `python3 results/shifted-lonely-runner-counterexamples/check_ma_profile.py`. It reconstructs all breakpoints as intersections of consecutive lines. The two original shift arrays are adapted from Zehao Ma’s [Zenodo deposit](https://doi.org/10.5281/zenodo.25010443) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), with the even speeds grouped first.

Ma supplied the counterexamples. The covering-chain linear program follows aadrianvv’s search idea in [issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110). [MV2’s route 38](https://github.com/munimtechnologies/shifted-lonely-runner/blob/8a6bbef64a49e1fd1a4396ba0a8b43df37ed64bb/RESULTS_rules_br.md) already improved both covers. Here the lower bounds certify exact optima over whole neighbourhoods, allowing all covering orders. The proof is computer-assisted and has no Lean verification. It gives neither an unrestricted minimizer nor a counterexample at any additional size.
