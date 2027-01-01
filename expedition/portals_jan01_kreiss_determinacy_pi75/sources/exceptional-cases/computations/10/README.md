# The restricted Q-systems of E₇ and E₈

[The Kuniba–Nakanishi–Suzuki Conjecture in Type E](../../papers/10-Restricted-Q-Systems.pdf) uses two finite calculations. The first tests individual levels through 800. The second bounds a polynomial on a rectangle that covers the remaining levels.

Both scripts use Python 3.12 and [python-flint](https://python-flint.readthedocs.io/) 0.9.0. Run the following commands from this directory in a Python environment with assertions enabled.

```sh
python3 -m pip install -r requirements.txt
python3 -B small.py
python3 -B large.py
```

The scripts generate all inputs and print their results. [small.log](small.log) and [large.log](large.log) contain the reference output. A failed inequality or an interval that straddles zero stops the calculation.

## Levels 1 through 800

[Proposition 3.1](../../papers/10-Restricted-Q-Systems.pdf#page=4) concerns the left half of each level, including the position at zero. [roots.py](roots.py) generates the 63 and 120 positive roots and checks the highest roots. [small.py](small.py) groups the positive roots by their coefficients at the distinguished vertices, then evaluates the sine products with 384-bit Arb balls.

Each position must pass the two tests at node 1 and all the long-arm minor tests. A minor can serve as a divisor only after its lower bound is strictly positive. The three numbers after `OK` are the rank, the last level completed and the cumulative number of positions checked. The final count is **160,800 for each type**.

## The uniform estimate above level 800

[Proposition 5.3](../../papers/10-Restricted-Q-Systems.pdf#page=8) reduces the estimate to eleven integer inequalities. [large.py](large.py) forms the Toeplitz minors by expansion over subsets of columns. It computes in pairs representing $A+DZ$ and checks that the coefficient of $Z$ vanishes in every leading principal minor. The truncation order in $X$ is 188. The substitution $X=z^{136}$ in E₇ or $X=z^{175}$ in E₈, with $Y=z$, separates the coefficients.

For the minor of order $j$, the field `leading` gives the exponent $p_j$ of $Y$ in (5.2). The field `upper permille` gives a strict upper bound on the relative error in thousandths, including the Cauchy estimate from Lemma 5.2.

| Type | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| E₇ | 15 | 28 | 40 | 52 | 64 | — |
| E₈ | 110 | 226 | 348 | 479 | 624 | 784 |

Every entry is below 1,000. The paper proves the analytic tail estimate and explains how positivity of these minors gives positivity at every vertex.
