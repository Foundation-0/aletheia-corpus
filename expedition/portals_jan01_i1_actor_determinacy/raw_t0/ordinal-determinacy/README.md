# Determinacy on Every Ordinal and the Ultrapower Axiom

[Serafim Batzoglou](https://orcid.org/0009-0009-1513-8452) · 31 December 2026 · Version 3 · 101 pages

**[Read the paper](paper/determinacy.pdf)** · [LaTeX](paper/main.tex) · [Joint Lean proof](lean/V3Becker/Review.lean) · [Statement guide](evidence/v3/CORRESPONDENCE.md) · [Verification](VERIFICATION.md) · [Build and replay](BUILDING.md)

Can full choice coexist with determinacy for ordinal-definable games on every ordinal? Assuming a Vopěnka cardinal, we construct a countable transitive model $W$ of ZFC with this property. In fact, the payoff may be defined from ordinals and a countable sequence of ordinals. The games have length $\omega$ and the set of moves can be any nonzero ordinal.

## Two universes with the same plays

The [Berkeley Inner Model Theory Group’s canonical model](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) $D=N^W$ and $W$ share all countable sequences of ordinals. Both have unboundedly many extendible cardinals. Their strategies and comparisons of measures reveal substantial differences.

| Property | Inner model $D$ | Outer model $W$ |
| --- | --- | --- |
| Choice | Dependent choice, failure of full choice | Full choice |
| Games | On every nonempty set of moves, one player can win with a referee for every payoff | Ordinary determinacy for the definable ordinal games above |
| Ultrapower Axiom on ordinals | Holds on every ordinal | Fails at every measurable cardinal |

The referee can make arbitrary legal choices for the player. The proof that Taranovsky’s referee axiom implies comparison on ordinal domains requires only ZF with dependent choice in the background. The restriction to ordinals matters. For spaces of countable subsets, projection need not give comparison. At each measurable $\kappa$ of $W$, every normal measure has a normal trace in $D$. At least $2^\kappa$ pairwise incomparable normal measures in $W$ share its trace and Mitchell rank.

## What changes under forcing

Version 3 adds [Part VIII](paper/determinacy.pdf#page=76). Its three sections address different questions.

* **[Adding plays](paper/determinacy.pdf#page=76).** A set forcing extension of a ZFC ground that adds a countable sequence of ordinals has an undetermined ordinal-definable game on every sufficiently large regular cardinal.
* **[Changing the continuum](paper/determinacy.pdf#page=83).** Over any countable transitive ZFC model with unboundedly many extendibles, one can force CH while preserving the canonical model, the ordinal-definable payoffs on old sets of moves, the outcomes of all old games and the Mitchell orders on normal measures. In the application $W\subseteq B\subseteq C$, the continuum is $\aleph_2$ in $B$ and $\aleph_1$ in $C$. These two models share an undetermined ordinal-definable game. Only $W$ in this diagram has ordinal-definable determinacy on all ordinals.
* **[An invariant inner model](paper/determinacy.pdf#page=91).** Intersecting the HODs of the canonical models across set forcing extensions gives a forcing-invariant ZFC inner model $I$ contained in $D$ and properly contained in the generic HOD of $W$. Every uncountable regular cardinal $\chi$ of $W$ is Ramsey in $I$ and $V_\chi^I\prec I$.

## Reading and checking the results

Start with the [table and diagram](paper/determinacy.pdf#page=2) and [Theorem A](paper/determinacy.pdf#page=3). The [joint Lean statement](lean/V3Becker/Review.lean#L49) keeps the same witnesses for the construction and its applications. The [statement guide](evidence/v3/CORRESPONDENCE.md) maps the additions to declarations with their own hypotheses. [Corollary 24.3](checks/v3/Corollary243.lean) also has a dedicated check.

Lean 4.36.0, Doppio and Nanoda checked the exported formal proofs. [Section 25](paper/determinacy.pdf#page=95) specifies the interpretation and its limits. Run `python3 -B verify.py` to check the release files and recorded verdicts. [BUILDING.md](BUILDING.md) gives the commands for fresh kernel replay.

## Authorship and reuse

Serafim Batzoglou directed the investigation. OpenAI Codex, including GPT 6.3 Astra, developed the proofs, prepared the manuscript and produced the Lean formalization. The paper and documentation use CC BY 4.0. The code uses Apache 2.0. See [licenses and attribution](LICENSE.md) and [citation metadata](CITATION.cff).
