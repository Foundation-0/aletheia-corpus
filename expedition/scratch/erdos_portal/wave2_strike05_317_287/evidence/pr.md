How much of a sum of reciprocals can we recover from its first digit at each prime?

For the signed sums in [Erdős 317](https://www.erdosproblems.com/317), changing a cofactor from $j$ to $p-j$ and reversing its sign gives us room to move the odd-prime corrections towards the end of the interval. The small powers of two remain available to settle the exact remainder. This gives a necessary and sufficient test for attaining $1/L_n$ at every cutoff.

Writing $B(n)$ for the least positive absolute sum multiplied by $L_n$, the upper density of $B(n)\le\exp(\alpha n)$ is at most $6\alpha$ for $0<\alpha\le1/8$. The finite calculation gives $B(n)>\sqrt n$ throughout $29\le n\le2\cdot10^9$, with $B(n)=1$ only at $1,2,3,4$ through that range.

For [Erdős 287](https://www.erdosproblems.com/287), the same digit calculation decides whether prescribed inclusions and omissions admit a completion at one prime. Combining consecutive forbidden denominators excludes every largest denominator through $\lfloor27\cdot425535101^{127}/5\rfloor>4\cdot10^{1096}$. The chain uses [Chen's prime-power construction](https://doi.org/10.5281/zenodo.25079898) and checks coverage from the smallest cases.

Both questions remain open. The density result permits isolated equalities and the finite chain gives no uniform supply of further pairs.

The proofs, witnesses and verifier are in `studies/erdos_317_287/`. All 19 mutations were rejected. The three isolated Python runs reproduced `CERT.json` byte for byte.

```sh
cd studies/erdos_317_287
python3 -I -B verify.py | cmp - CERT.json
```

Ahraz Arifuddin
