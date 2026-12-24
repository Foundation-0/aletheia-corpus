# Arithmetic and proof review

I read the three sections below and checked their uses of the projection comparison, block order, level bounds and displaced output argument. I found no blocking error in these sections. This is a line-by-line mathematical review with selected exact arithmetic checks. It does not certify the full manuscript mechanically.

| Section | SHA-256 of the file reviewed |
|---|---|
| 01-setup.md | 54ea7c3e9755259f490e3a13d75c4548540dffb5fc8a0c39df0771e8306f18af |
| 03-orientation.md | 5d4eb9c82736fb8a95d56ad4196f52661bed10c169387519ec8db22765ed0ae2 |
| 08-terminal.md | ca44fb7b415e1ea4e60992dac1f5c55917958009f4bfcbfeb86611b3304c90ab |

## Setup

* Reversing time and negating heights in the intermediate-row argument gives a body with unchanged step signs in reverse order. The last midpoint changes from $-c$ to $c$ because one reverses the whole presentation and then moves the now first row to the end with its entries exchanged. Making this operation explicit would clarify the construction of the two biases.
* The forced choices are compatible even with an infinite label family. A violation needs two opposite reference steps whose output separation exceeds the strip width. The stated existential rule does not assume extrema.
* For the translated continuation the initial loss of control is an outward step, since reversal from a controlled gap leaves it controlled. From that point the gap remains above $N-\kappa_t$, so the translation by the original distance remains legal. This gives the strict bound $Y<H-t+\tau+r$ used in the short-side exclusion.
* The improvement of the ordinary-edge bridge from $Q-6$ to $Q-4$ is essential in the supplied argument. It is justified by the smaller label under control, since both inward steps are legal once $s_0>d+Q-6$. This gives $c_0=3.99$ and $H-c_0=95.99<97.97\le d+b_0$. The exceptional gap remains above $b_0$, as needed. I checked the total step $46Q$ and that the smallest and largest absolute ordinary labels are within the prescribed interval.
* The central suffix estimate $q-2r$ is for ordinary distance $|t-s|=q$. In the uses here the labels are of the same sign and this is exactly the distance. Writing this explicitly would distinguish it from a circular distance $q$ alone.

## Orientation

* The four projections satisfy the span argument even upon reflection, with the reflected tie choices. For $\tau\le-3$ the upper bound $D\le(d+W)/2$ excludes $D>d+Q-8$, since $(W-d)/2<20$. This is the missing intermediate step in the signed discrepancy estimate.
* For the short rows the strict comparisons reduce to $2k<Q-8$ and $0<f<2$. For long rows $k>21$ or $k>29$ follows from the applicable upper bound on $|p+p'|$. In the second case $2(50+12.1)=124.2<W$. The three-price estimate retains the same central error in both terms and gives $W-3Q+12-f<4.01<4.1$.
* The use of the displaced output lemma before orientation is valid. Its assumptions with $B=42+r$ follow from input control and $e\le4.1$. In particular $Q-48+B+f=Q-4$ exactly. The close and wrapped cases use a representative of the same-sign difference and no information about the second pair. Thus they still apply to a full increment within $0.5$ of a period. They exclude equality with either signed period, and permit the negative overrun only with negative orientation and the stated retained difference.
* At $\beta=9$ the combined bound on margin and discrepancy is $35.5$. For $9<\beta<10$ it is below $37.9$. For $\beta\ge10$, $2\beta-M<2.01$. All are sufficient for the thresholds used in descent.
* In the junction estimate the direction restriction follows from using the stronger cap at the large projection if its step has the wrong direction. Reflection sends the discrepancy pair to $(-p',-p)$ and interchanges the full increments. In the $p'$ case the critical numerical bound is $M+0.2+4.6-7.8=34.99<35$. For the two-down alternative, the signed projection difference representing $-A_G$ must be $W-A_G$, since the small representative has modulus below $35$ and the opposite wrap is outside the projection interval unless $A_G\le0$. If $A_G\le0$, the other wrap would require $x_{-2}-x_{-a}\ge W-4.1$, impossible because $x_a-x_{-2}>W-q$ and all three lie in one interval of length $W$. Adding this last sentence would close an implicit choice of wrap direction in the final paragraph.

## Terminal exit

* The paired outer endpoint calculation gives $\eta<2+2e$ and each excess below $14$. For opposite labels with $e\le4$ the propagated lower bound is at least $Q-16>\gamma$. At the zero crossing the partner is within $16$ of $Q$ or $-Q$, giving price at least $Q-20>\gamma$.
* The run of length 15 uses gaps above $Q-18=31.99$ while a nonjump changes the entrance height by at most $42+19.8=61.8$. Each high endpoint of a jump is within $62$ of the common top and each low endpoint within $62$ of the bottom, so a fixed backward test contributes a constant coefficient across that run.
* On the cut the far threshold cannot change the asserted indicator by the terminal endpoint alternatives. For $t=Q-2$ a central end is above $-Q$ and an outer end is positive. For $t=-Q+2$ use reflection. This would be a clearer justification than merely noting the distance of the far threshold from zero.
* The integer window in the terminal paragraph is $a_0$ from the entrance argument. Keeping this subscript avoids reusing $a=Q-2$ as an index. Its last 24 edges have no jumps, and the two shorter runs contribute at most $-1$ in total. The single cut term is at most one. The contradiction with the period gain is strict.
* The normalized bound and decrease are $24895/19996$ and $1/999800$ respectively.

## Replay

The file `audit_inequalities.py` checks 23 selected rational linear implications by asking an exact linear arithmetic solver for counterexamples. All 23 negations were unsatisfiable. Run `python -I -B audit_inequalities.py` with `z3-solver` available, or installed into an adjacent directory `.pkg`. See `audit_inequalities.log`. These arithmetic checks are independent of the manuscript's main checker and are deliberately limited to the claims listed in the script.
