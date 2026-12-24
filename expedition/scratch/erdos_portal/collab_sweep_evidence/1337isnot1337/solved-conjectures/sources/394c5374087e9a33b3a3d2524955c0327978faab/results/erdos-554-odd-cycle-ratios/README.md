# Erdős–Graham odd-cycle ratios

[Tracking issue 1454](https://github.com/1337isnot1337/solved-conjectures/issues/1454) · [Problem 554](https://www.erdosproblems.com/554) · [Triangle lower bound](triangle.md) · [Five-cycle upper bound](five.md) · [Audit](audit.md) · [Exact small checks](verify.py)

**Partial results, written proofs with author checks.** For all sufficiently large $`k`$ the triangle Ramsey number is at least $`(c\sqrt{k}/(\log k)^3)^k`$ for some constant $`c>0`$. Consequently

```math
 \lim_{k\to\infty}\frac{R_k(C_{2\ell+1})}{R_k(K_3)}=0
 \qquad\text{for every fixed }\ell\ge3 .
```

The additional case is the seven-cycle. The five-cycle remains open here. This package does not claim a new resolution of [Erdős 183](https://www.erdosproblems.com/183), whose superexponential growth question was answered by OpenAI.

The construction remembers when a colour first appears. A vertex in another block can base a guess of that time on the preceding history. Two endpoints of an old edge of that colour have identical histories up to the earlier occurrence, so a guess cannot hit both. This extra information lets a short list be covered adaptively.

For the five-cycle we also obtain

```math
 R_k(C_5)\le 1+10^6 k^4\sqrt{k!}\exp(12\sqrt k).
```

This removes an exponential loss in the previous upper bound. A random ordering uses two-edge walks whose last edge belongs to no triangle of its colour. The comparison with the triangle lower bound still has a polylogarithmic gap in the bases.

Both proofs are analytic. Run `python3 -I -O -B verify.py` from this directory to check all 987 nonempty lists of up to three summaries in the specified three-time example, and all 5,778 pairs and 204,156 triples of an explicit colouring of 108 histories. The script also tests the neighbourhood and witness properties on all 13,922 labelled six-vertex graphs containing no five-cycle. There is no Lean formalization or independent review.
