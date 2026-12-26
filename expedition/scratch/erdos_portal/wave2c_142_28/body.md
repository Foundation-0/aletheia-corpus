A parity fibre can be replaced by a hyperplane if one character detects every direction it misses. How many such replacements are possible at once? In dimension five the maximum is 24. Classifying the completions gives a sharp 424 points in that case and counting the directions covered twice gives an unrestricted upper bound of 450.

[Four-term progressions](https://github.com/Foundation-0/math0/blob/d32f1dc4b1d88e76bc5993a7f1ece2af625dacb7/erdos_142_28/fibres.md) and [prime-length transversals](https://github.com/Foundation-0/math0/blob/d32f1dc4b1d88e76bc5993a7f1ece2af625dacb7/erdos_142_28/transversals.md) treat two finite versions of [Erdős 142](https://www.erdosproblems.com/142). For prime length $p$ the interval result gives $r_p(p(p-1)+s)=(p-1)^2$ for a growing range of $s$, with exact counts of the extremisers one step inside the range. The proof tracks the position polynomial of a run through successive residue classes modulo powers of two.

For [Erdős 28](https://www.erdosproblems.com/28) I allow both coverage and the cap to begin at $m$. For each ordered cap from four through seven the last attainable endpoint has order $(m+1)^2$. A [Sidon construction and 25 finite searches](https://github.com/Foundation-0/math0/blob/d32f1dc4b1d88e76bc5993a7f1ece2af625dacb7/erdos_142_28/horizons.md) give the lower bound and small cases. A [degree-eight certificate](https://github.com/Foundation-0/math0/blob/d32f1dc4b1d88e76bc5993a7f1ece2af625dacb7/erdos_142_28/moments.md) improves the missing-density constants in Hesse's argument and a moving averaging interval gives the upper bound through seven.

Both parent problems remain open. The general arguments are written proofs for review. The finite calculations have four independent implementations for comparison, including a second expansion of all 44 moment coefficients.

Run from `erdos_142_28/` with Python 3.11 or later.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

All three runs gave identical output and rejected all 17 altered inputs.
