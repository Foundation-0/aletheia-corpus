# PR 10 · Millennium audit and first moves

**The 1k is Birch–Swinnerton-Dyer over $\mathbb Q$.** [PR 10](https://github.com/openai/math/pull/10) claims an unconditional proof of the [Clay rank statement, p. 2](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) for every elliptic curve over $\mathbb Q$. The refined leading coefficient over $\mathbb Q$ remains outside the result. No Clay acceptance is inferred.

**Companions.** Sha finiteness over number fields, elliptic and symmetric-power RH, and Tate for divisors. Lean covers only the first power for RH and dimension at most two over finite fields for Tate. Function-field BSD includes the leading term.

**Trust verdict.** `WeierstrassCurve.Affine.Rat.weakBSD` uses an entire witness and finite cardinal rank internally. All six challenge statements elaborated. Their six `sorry` stubs account for every hit. No solution `admit`, custom axiom or `native_decide` surfaced. Six headers and 145 supporting blocks matched after normalization. Checked reductions use only `propext`, `Classical.choice` and `Quot.sound`. I scanned all sources and closely read selected passages. Full line-by-line reading, solution build and Comparator replay remain incomplete.

**How and why.** Charge each independent direction against a common budget. Coupling tests at fixed marginals exposes a quadratic loss proportional to the order of vanishing. Its second moment detects missing directions. Accumulated local losses exceed the budget under injectivity, forcing a kernel. Disjoint supports identify its label. A relation $v$ costs at least $h\|kUv\|^2/(1+hu)$ by square completion. Divide by $k^2$ to erase subquadratic errors. Lean checked that a strict gap excludes torsion relations. Each new application must supply the common tests, support and cost bound.

## First moves by impact × solvability × speed

1. **Binary Witt translation · 125.** Formalize the graph restrictions. The exact threshold rises from $\lceil4g/3\rceil$ to $\lceil7g/5\rceil$ with the pole cap. Elimination agreed through $g=50$.
2. **Weighted dependence · 100.** Test the proposed sufficient separation $4\beta(\sum |v_i|\sqrt{R_i})^2$ under the manuscript’s independent-width hypotheses.
3. **Spectral defect · 80.** Lean checked the sharp cost $2kc^2(d+2)/(d-k+2)$ for $k$ missing modes.
4. **Sparse rationality · 64.** Coverage times lower Dirichlet density above $1/2$ forces rationality. $\mathbb Q(i)$ attains the boundary.
5. **Distinct subset sums · 60.** Residue moments rejected 6,768 additional sets among 8,568, with zero false rejections and 264 missed collisions.

[Full report](HARD_PEEL_1K_REPORT.md) · [Source statements](SPECIFICATIONS.md) · [Probes](probe_key_transfer.py) · [Results](probe.json) · [Corpus output](interpose_key.json)
