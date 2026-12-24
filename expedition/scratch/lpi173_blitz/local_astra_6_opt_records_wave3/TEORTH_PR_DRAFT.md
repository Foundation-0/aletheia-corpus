# 1d · Raise the signed third autocorrelation lower bound to $10^{12}/749999999769$*

Draft for review, 19 December 2026. The proof and replay files need a public, immutable link and human review before submission.

## Proposed pull request

I obtain $C_{1d}\ge10^{12}/749999999769$ for the two-sided norm of the signed autoconvolution. The [prior entry](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/1d.md) gives $100000000009/75000000000$. The margin above $4/3$ increases from $3/25000000000$ to $308/749999999769$.

For $M=10^{12}/749999999769$, a putative example with integral one and $|f*f|\le M$ gives a measure of density $1-(f*f)/M$ and mass $1/4+231/10^{12}$. The first crossing in Tomar's proof forces a lower bound on its mass in a short window. For example, when the real part of the crossing lies in $[1.15,1.175]$ and its imaginary part is nonnegative, more than $0.059$ of the mass lies in $[0.130,0.344]$.

In Kirschenman's quadrature, Tiruviluamala's contact polynomial is a squared monic quadratic. On a cell with mass $w$ the cumulative distribution is $2$-Lipschitz and pushes the measure to Lebesgue measure on $[0,w]$. The polynomial integral is therefore at least $1/16$ times the least squared norm of a monic quadratic on that interval, giving $w^5/2880$. Centre the order-four and order-five determinants at their respective node means. The means differ by at most a fifth of the cell width. With 26 choices of window and eight auxiliary frequency bands, the saving exceeds $231/10^{12}$ in every case. Mixing down to that amount preserves the two prescribed values with earlier errors below $997382470/10^{15}$.

The study includes the argument, the witness and two checks of the rational inequalities. It relies on [Tomar's nested certificate](https://hexagonmath.org/pdf/2611.00395v1#page=13), with the same scope as [Kir2026b] and [Tir2026-1d-v2]. The first archived part and header were authenticated. The reported acceptance of all 2,048 parts is an input. The analytic argument is on paper. The Lean check covers the finite arithmetic and algebraic reductions. I used AI assistance in research, programming and writing. Independent review is welcome.

## Catalogue edits

Append to the lower bounds in `constants/1d.md`.

| Bound | Reference | Comments |
|---|---|---|
| $1000000000000/749999999769=1.3333333337440000001264\ldots$\* | [Ari2026-1d] | 19 Dec 2026. Extends [Kir2026b] and [Tir2026-1d-v2] using [Tom2026]'s published nested certificate. The initial crossing localises mass in one or two intervals. Cumulative mass gives a quartic integral at least $w^5/2880$. Centred exponential determinants allow removal of $231/10^{12}$. All $26\cdot8$ cases have earlier error below $997382470/10^{15}$. Unrefereed, pending independent replay. |

Add the reference “A. Arifuddin, Localising the quadrature by the first crossing, 19 December 2026” with the reviewed proof and certificate link. Include the assistance disclosure in the contribution notes.

The ten-significant-figure lower bound in `README.md` is still `1 (1.333333333*)` after rounding down. The upper bound is unchanged.

Prepend to `progress.md` the following entry.

- [1d](https://teorth.github.io/optimizationproblems/constants/1d.html) **Improved lower bound (unverified)** from $100000000009/75000000000$\* to $1000000000000/749999999769$\* by A. Arifuddin, 19 December 2026, using crossing-dependent windows and a sharp quartic mass estimate.
