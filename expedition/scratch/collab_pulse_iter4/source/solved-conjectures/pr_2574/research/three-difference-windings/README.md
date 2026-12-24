# Windings for three distances with an arbitrary gap

*Joint work with Cinna Davis, building on [Haralambis’s three-difference theorem](../../results/haralambis-three-differences/README.md) and the [gap five and seven classification](../../results/distance-graph-densities/CLASSIFICATION.md).*

The three-difference theorem gives $`\mu(\{1,k,k+s\})`$ as a circle-rotation maximum. For every gap $s$ this note evaluates that maximum in closed form, as a minimum over finitely many windings $w\le(s+2)e_{w_0}$ of an explicit three-term function, and then asks when the smallest winding is already enough.

- The largest $k$ for which the smallest winding is wrong is $K(s)=\max(0,m(m-(m\bmod2))-2)$ at $s=2m$, $s(a-1)+2$ at $s=6a+1\ge7$, $sa-2$ at $s=6a+3$ or $6a+5$, and zero at $s=1,3,5$.
- At an even gap the exceptions are exactly $k=2mj+r$ with $0\le j\lt\lfloor m/2\rfloor$ and even $2\le r\le2m-2$, and winding two always detects them.
- At odd gaps no fixed number of windings suffices. For odd $q\ge5$, $k=4q+1$ and $s=qk+2$ the unique minimiser has winding $2q+1$.
- At gap seven and $k\equiv5\pmod9$ the formula recovers the corrected branch of the classification, which changes at $k=41$.

Read [the note](WINDINGS.md) for the statements and proofs.

## Reproduction

Run from the repository root with Python 3.10 or later:

```bash
python3 research/three-difference-windings/check.py
```

The checker uses only the standard library and exact rational arithmetic. It prints `PASS` followed by the SHA-256 digest of its deterministic record and is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Scope

Written proof with finite exact checks. It has had no independent review and no Lean verification. Nothing here changes the solved-conjecture count or any verification label.
