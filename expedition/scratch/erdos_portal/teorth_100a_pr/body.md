This updates the proposed upper bound for the upper Banach density of a measurable planar set avoiding unit equilateral triangles to **$C_{100a} \le 0.546303906949$** (improving [#1041](https://github.com/teorth/optimizationproblems/pull/1041) by $-0.000206256396$). The branch carries forward Devin Wright’s [#1041](https://github.com/teorth/optimizationproblems/pull/1041) with its row, reference, and credit intact, as the only open submission touching `100a`.

Every auxiliary hypermetric row with sign sum one vanishes on the all-ones vector, so reweighting those rows alone leaves $K+G$ fixed. Even raising the spectral floor all the way to $H(0)$ in Wright’s certificate yields $51089706654/93483544013$, which remains strictly above $0.54651016$.

Retaining Nakul Tiruviluamala’s three $\frac{1}{36}\mathbb{Z}[\sqrt{33}, i\sqrt{3}]$ probes, increasing the aggregate weight at distance one by $61{,}899{,}000$, redistributing the finite weights, and adding $31$ congruence tables raises the sum of the three probe maxima by $14{,}534{,}341$. Together with $19$ hypermetric inequalities, the spectral estimate gives

$$
d^2 + 93545443012\,d \le 51104240995.
$$

At $d = 0.546303906949$, the left-hand side exceeds the right-hand side by $29078249135741650488601/10^{24}$, whereas the polynomial in [#1041](https://github.com/teorth/optimizationproblems/pull/1041) remains negative there.

The [proof](https://github.com/Foundation-0/math0/blob/db92f404c697264ea192a74334d05b8296d43e06/teorth_c100a/proof.md) includes the reduction to periodic sets. Both Tiruviluamala’s integer verifier and a separately implemented exhaustive search with Arb interval verification reproduced the same probe maxima and clearing polynomial ([certificate and replay](https://github.com/Foundation-0/math0/tree/db92f404c697264ea192a74334d05b8296d43e06/teorth_c100a)), and rejected 23 negative controls.

AI assisted with the search, proof, verification code, and submission preparation. Both checks were automated on the submitter’s side. Independent review is welcome.
