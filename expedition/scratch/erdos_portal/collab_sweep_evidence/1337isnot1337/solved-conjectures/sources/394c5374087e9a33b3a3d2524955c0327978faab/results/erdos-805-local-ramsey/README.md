# The Alon–Bucić–Sudakov fixed-power question for locally Ramsey graphs

**Written solution, 11 December 2026.** Cinna Davis with OpenAI Codex. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1370) · [Lower bound](LOWER.md) · [Upper bound](PROOF.md) · [Source checks and self-review](REVIEW.md) · [Finite checks](check.py)

Let $`r=\lceil\log_2 n\rceil`$. How large must $`m`$ be for some graph on $`n`$ vertices to have both a clique and an independent set of size $`r`$ in **every** set of $`m`$ vertices? Denote the least possible $`m`$ by $`m(n)`$.

**It grows faster than every fixed power of the logarithm.** This proves the assertion in the [concluding remarks of Alon, Bucić and Sudakov](https://arxiv.org/pdf/2004.04718#page=10). It also answers the [power-100 question of Alon and Sudakov](https://arxiv.org/pdf/0706.4099#page=7) negatively. The cubic case of [Erdős 805](https://www.erdosproblems.com/805) had already been settled by [Balogh, Bucić, Luo and Methuku](https://github.com/methuku-git-hub/locally-ramsey-lean).

## The bounds

With natural logarithms in the first inequality, we obtain

```math
\log m(n)\ge\frac{(\log r)^{3/2}}{32\sqrt{\log\log r}},
\qquad
\log_2 m(n)\le(65/24+o(1))(\log_2 r)^2 .
```

The [lower bound](LOWER.md) builds a large set missing one of the required cliques in an arbitrary graph. It uses a finite minimax argument, a relative entropy bound for vertices drawn from different branches of a tree, and a pruning argument. It applies also when the target order is any fixed positive constant times $`\log n`$, rounded up.

The [upper bound](PROOF.md) improves the earlier coefficient $`9/2`$ by merging four cliques at a time in a construction based on the tree of Balogh, Bucić, Luo and Methuku. Fix $`\varepsilon>0`$. Throughout the range

```math
2^{(65/24+\varepsilon)(\log_2 r)^2}\le m\le n ,
```

the smallest possible maximum of the two global orders is $`\Theta_\varepsilon(r^2/\log_2 m)`$. Here the upper bound proof denotes $`r`$ by $`T`$. The exact growth of $`m(n)`$ between the two bounds is still open.

## Verification

These are written proofs with self-review. They have no independent review, peer review or Lean verification. Run `python3 check.py` here for supplementary finite checks on the entropy argument, the minimax estimates and the upper-bound calculations.
