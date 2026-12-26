# Support-five gap in three-dimensional boxes, and two cube families for support four

Ahraz Arifuddin

Fix integers $2\le m_1\le m_2\le m_3$ and the box $B=([-m_1,m_1]\times[-m_2,m_2]\times[-m_3,m_3])\cap\mathbb Z^3$. For $s\ge1$ let $D^{(s)}(B)$ be the largest length $\sum_i a_i$ of a minimal zero-sum sequence $\sum_i a_i v_i=0$ with $a_i\ge1$ and exactly $s$ distinct vectors $v_i\in B$. Put

$$
C_3=8m_1m_2m_3+(2m_1-1)(2m_2-1)(2m_3-1).
$$

The [base study](https://github.com/Foundation-0/math0/pull/263), still open, proves $D^{(4)}(B)\le C_3$. It shows equality holds exactly when $B$ *attains the ceiling*, meaning

$$
\gcd(4m_2m_3-2m_3+1,\ 4m_3m_1-2m_1+1)=1\quad\text{or}\quad\gcd(4m_2m_3-2m_2+1,\ 4m_1m_2-2m_1+1)=1 ,
$$

and that the cube $m_1=m_2=m_3$ never does. For five distinct vectors spanning $\mathbb R^3$ it leaves a window of width two: $C_3-2\le D^{(5)}_{\mathrm{rk}\,3}(B)\le C_3-1$ on attaining boxes.

This study closes that window and takes the cube one step further.

## Theorems (Lean 4, every box with $2\le m_1\le m_2\le m_3$)

**Second-order gap for support four.** A support-four minimal zero-sum of length at least $C_3-1$ has length exactly $C_3$. Hence

$$
D^{(4)}(B)\le C_3-2\quad\text{whenever $B$ does not attain the ceiling, and}\quad D^{(4)}([-m,m]^3)\le C_3(m,m,m)-2 .
$$

**Exact rank-three support five.** Every minimal zero-sum on five distinct vectors of $B$ that span $\mathbb R^3$ has length at most $C_3-2$. On every attaining box the value is exact:

$$
D^{(5)}_{\mathrm{rk}\,3}(B)=C_3-2 .
$$

**Two cube families.** For every $m\ge2$ the four vectors

$$
(-m,\,m-1,\,-(m-1)),\quad(-(m-1),\,-m,\,m),\quad(m,\,-(m-1),\,-m),\quad(m,m,m)
$$

with multiplicities $m(4m^2-2m+1),\ m(2m-1)^2,\ 2m(2m^2-2m+1),\ (2m-1)(2m^2-2m+1)$ form a minimal zero-sum of length $16m^3-16m^2+8m-1=C_3-2m(2m-1)$. For odd $m\ge3$ the vectors

$$
(-m,\,-(m-2),\,-m),\quad(-(m-1),\,m,\,m),\quad(m,\,-m,\,m-1),\quad(m,m,-m)
$$

with multiplicities $m(4m^2-2m+1),\ 2m(2m^2-2m+1),\ 2m(2m^2-m+1),\ 4m^3-8m^2+5m-2$ give length $16m^3-16m^2+10m-2=C_3-(2m-1)^2$. Together with the gap:

$$
C_3-2m(2m-1)\ \le\ D^{(4)}([-m,m]^3)\ \le\ C_3-2,\qquad C_3-(2m-1)^2\le D^{(4)}([-m,m]^3)\ \text{for odd } m .
$$

In both families the Cramer cofactors of the four vectors are exactly the multiplicities, and an explicit Bézout identity shows they are coprime. Minimality then follows because any sub-zero-sum is a rational multiple of the multiplicity vector.

## How the support-five bound is proved

1. *Second-order gap.* Assume a support-four atom has length $C_3-1$. Volume and projection estimates show it is not degenerate (rank at most two, or support at most three) and is not a shifted near-ceiling tetrahedron. So its length is $C_3$. The same holds for atoms supported on four of the five vectors.
2. *A ceiling circuit inside.* A support-five atom $a$ of length at least $C_3-1$ is decomposed along the two extreme rays of its two-dimensional kernel cone, so $d\,a=u\,r+v\,s$ with $u+v\le d$. The second-order gap forces one extreme ray $r$ to be a chiral ceiling tetrahedron of length exactly $C_3$, and every other near-ceiling configuration is ruled out.
3. *Levels.* The kernel is $\mathbb Z y\oplus\mathbb Z r$, where $y$ has multiplicity one on the fifth vector $w$; $y$ comes from Cramer cofactors and a Bézout identity for $r$. Atomicity, a pigeonhole count over residues and an integer least-element argument force $a$ to sit at level one: $a=y+k\,r$.
4. *Leaving the box.* At level one the length condition pins $w=\sum e_i v_i$ with $\sum e_i=2$ over the ceiling tetrahedron. A three-variable Diophantine lemma (`dio3`) shows every such $w$ has a coordinate outside $B$. So length $C_3-1$ is impossible, and $C_3$ was already excluded.

## Computations (not theorems)

These are exhaustive finite searches. They are evidence for conjectures and are not part of the Lean development.

**Cube, support four.** The maximum over tetrahedral (rank-three) four-point sets of $[-m,m]^3$ was computed for $2\le m\le13$:

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| maximum | 79 | 316 | 799 | 1648 | 2927 | 4772 | 7231 | 10456 | 14479 | 19468 | 25439 | 32576 |
| $C_3-\max$ | 12 | 25 | 56 | 81 | 132 | 169 | 240 | 289 | 380 | 441 | 552 | 625 |

Every value equals the family length above: $C_3-\max=(2m-1)^2$ for odd $m$ and $2m(2m-1)$ for even $m$. For $m\ge9$ each maximum is attained by exactly 48 sets, the size of the cube's symmetry group. Conjecture: $D^{(4)}([-m,m]^3)$ equals the family length for every $m\ge2$. The upper bound $C_3-2$ proved here is far from this. The search does not cover coplanar four-point sets; the Lean bound $C_3-2$ does cover them.

**Rectangles, support five.** Write $R=[-m,m]\times[-n,n]$. The base study proves $D^{(3)}(R)=4mn-\delta(m,n)$ and $D^{(4)}(R)=D^{(3)}(R)-1$, where $\delta(m,n)$ is the least $ij$ with $1\le i<2m$, $1\le j<2n$, $\gcd(i,m)=\gcd(j,n)=\gcd(2m-i,2n-j)=1$. An exhaustive search over all five-point subsets gives

$$
D^{(5)}(R)=D^{(3)}(R)-3
$$

on all 27 rectangles $(2,2..12)$, $(3,3..10)$, $(4,4..8)$, $(5,5)$, $(5,6)$, $(6,6)$. A Lean certificate for even one concrete five-term witness did not close within the decision procedures of core Lean. So this pattern is recorded only as a conjecture with certified witnesses.

## Files

| File | Content |
|---|---|
| `DavenportSupport4And3DBox.lean`, `Box3DDavenportSpectrum.lean`, `Box3DSupport5Collapse.lean` | Base study, vendored byte-for-byte from the open pull request (head `f779c7e`) so that this directory builds on its own |
| `Box3DSecondOrderGap.lean` | Second-order gap for support-four circuits (15 theorems) |
| `Box3DSupport5GapClosure.lean` | Level-one reduction, `dio3`, and the exact support-five theorem (26 theorems) |
| `Box3DCubeLaw.lean` | Support-four gap corollaries, the two cube families and the sandwich (9 theorems) |
| `CheckAxioms.lean` | `#print axioms` for all 50 new theorems and the five base results they extend |
| `axiom_audit.txt` | Output of `CheckAxioms.lean` |
| `verify.py` | Independent exact-integer check of the closed forms, witnesses, searches and negative controls |

Headline names: `Box3DSupport5GapClosure.box3d_rank3_support5_le_ceiling_sub_two`, `Box3DSupport5GapClosure.box3d_rank3_support5_exact`, `Box3DCubeLaw.box3d_davenport4_second_order_gap`, `Box3DCubeLaw.box3d_davenport4_nonattaining_le_sub_two`, `Box3DCubeLaw.cube3d_davenport4_sandwich`.

## Checking

Everything uses only core Lean 4.36.0 (`import Init`; no Mathlib). There is no `sorry`, no `native_decide` and no custom axiom. Every printed axiom set is contained in `[propext, Classical.choice, Quot.sound]`.

```sh
lake build -R -DwarningAsError=true     # 7 modules
lake env leanchecker -v    Box3DSupport5GapClosure </dev/null   # and each other module
lake env leanchecker --fresh Box3DSupport5GapClosure </dev/null
python3 -I -B verify.py
```

All seven modules build with warnings as errors, and both `leanchecker -v` and `leanchecker --fresh` accept each of them. `verify.py` shares no code with the Lean files. It uses integers only and raises `ValueError` on any failure. Its output is byte-identical under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. It covers:

- the 16 chiral ceiling tetrahedra on 50 boxes and the primitivity criterion;
- `dio3` on a grid;
- every (chiral tetrahedron, fifth vector) configuration on three attaining boxes: no atom of length at least $C_3-1$, and the maximum is exactly $C_3-2$;
- both cube families for $2\le m\le40$, plus an exhaustive tetrahedral search on $[-2,2]^3$;
- the 27 rectangle witnesses, with minimality checked;
- negative controls.

## Overlap

- Builds directly on the open pull request [#263](https://github.com/Foundation-0/math0/pull/263), whose three Lean files are vendored unchanged.
- The rectangle support-three formula used in the computations also appears in the open pull request [#208](https://github.com/Foundation-0/math0/pull/208).
- Other open Davenport-constant work ([#242](https://github.com/Foundation-0/math0/pull/242), [#251](https://github.com/Foundation-0/math0/pull/251)) concerns cyclic groups and weighted intervals and does not overlap in content.
