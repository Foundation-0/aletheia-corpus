The triangle with sides $4788,4788,5320$ admits a dissection into 14,896 copies of $(81,19,90)$. The same layout works for every coprime $0<u<v<2u$. With $b=v^2-u^2$, the tile $(u^2,b,uv)$ fills the target $(gub,gub,gvb)$ whenever

$$
g\ge v+2\left\lceil\frac{u}{v-u}\right\rceil.
$$

## Written results

[The construction](https://github.com/Foundation-0/incentre-lattices/blob/01df1e4550de07d02b2c9b9880cc0dae9ba8e22d/erdos_634/PROOF.md) uses Bonfioli's strip in three directions within the triangle. I started from the [seven-triangle dissection](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/erdos-634-double-angle). Rescaling its original widths together leaves the sign of $buv-u^4$ fixed. The turned strip meets a single scaled tile and removes this restriction.

The starting scale is sharp within the specified layout. [A separate seam argument](https://github.com/Foundation-0/incentre-lattices/blob/01df1e4550de07d02b2c9b9880cc0dae9ba8e22d/erdos_634/SEAMS.md) bounds T-junctions in arbitrary double-angle tilings. For odd $w\ge5$ every $wt^2$ occurs from $t=(3w-1)/2$. Together with earlier results of Paliy and Bonfioli the construction gives $n^3$ for every composite $n$ other than twice a prime. The unrestricted minimum and [Erdős 634](https://www.erdosproblems.com/634) remain open.

## Finite verification

[The comparison](https://github.com/Foundation-0/incentre-lattices/blob/01df1e4550de07d02b2c9b9880cc0dae9ba8e22d/erdos_634/README.md#census-comparison) gives 200 counts through one million in the filtered Bonfioli list, all residual in Paliy's December census. I checked the problem discussion, Beeson, Herdt, Bonfioli, Paliy, Davis and related public results. These comparisons establish no priority for individual counts.

```sh
cd erdos_634
python3 -I -B verify.py | cmp - ERDOS_634_CERT.json
python3 -I -O -B verify.py | cmp - ERDOS_634_CERT.json
python3 -I -B -W error verify.py | cmp - ERDOS_634_CERT.json
```

All three runs gave the same certificate. The 53,071 cases include the 200 geometric witnesses, 54 independent constructions with 1,134,928 individual tiles, 24 rejected mutations and the arithmetic checks. The proof and code are AI-assisted and await independent human review. All changes are confined to `erdos_634/`.
