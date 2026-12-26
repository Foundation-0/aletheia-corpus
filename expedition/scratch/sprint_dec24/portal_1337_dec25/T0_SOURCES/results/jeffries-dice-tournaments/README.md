# One set of dice for any finite sequence of tournaments

Can A beat B after one roll, tie B after two, lose after three, and tie again after four? Can every pair in a large set of dice follow its own schedule at the same time?

**Yes, for any finite list.** Choose any number of dice and prescribe, independently for each pair and each of the first $m$ roll counts, which die should win or whether they should tie. One set of fair dice with positive integer labels does it all. Each die has the same number of faces, which can be very large. At time $r$ each player rolls their chosen die $r$ times independently and adds the scores. A prescribed win has probability greater than one half. A prescribed tie means equal chances of winning, even if an individual play can end in a draw.

This answers [Joel Jeffries's prescribed-roll question](https://arxiv.org/abs/2604.08790v1). It also gives one set of dice realizing **every partial tournament** on a fixed vertex set, by putting them all in a finite list. Buhler, Graham and Hales asked about this extension with ties in [Remark 1 of their 2018 paper](https://doi.org/10.1080/00029890.2018.1427392).

There is a sharp distinction for **infinitely many occurrences**. For two bounded integer-valued dice, infinitely many tied comparisons force a tie at every roll count. Thus no set of two or more dice can realize every partial tournament infinitely often. This is compatible with Buhler, Graham and Hales's theorem that all *strict* tournaments can recur infinitely often.

## How the proofs work

The [finite construction](proof.md) gives each pair a comparison that needs at least $r$ rolls before it can change the winner. Its contribution at exactly $r$ rolls is linear in an adjustable probability. An auxiliary face cancels all unwanted effects at earlier times. This allows exact ties as well as strict wins.

The [recurrence obstruction](ties.md) applies to every bounded integer-valued random variable. For its independent sums the difference between the probabilities of a positive and a negative total has an eventually fixed nonzero sign on each lattice residue class, unless the variable is symmetric. The proof covers the case where the first term of the asymptotic expansion vanishes.

## Record

[Sources and priority check](prior-art.md) · [Proof review and checks](review.md) · [Exact examples](verify.py) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1448)

**Lean status:** full for both questions. [`JeffriesDiceTournaments.lean`](../../lean/Conjectures/JeffriesDiceTournaments.lean) proves the finite construction, including exact realization of small rational margins. The recurrence theorem is formalized as `JeffriesDiceTournaments.Ties.jeffries_dice_ties` in the [`Ties*.lean`](../../lean/Conjectures/JeffriesDiceTournaments/) modules, for a finitely supported integer law, with the statement of the Prove2Me mission. Only the standard axioms are used. The reduction from two dice to their difference law is not part of the Lean statement. The eventual sign on each residue class is not formalized. See the [formalization scope](FORMALIZATION.md).

Both proofs are mathematical arguments. The exact examples illustrate the construction. The results are self-reviewed, with no independent review. They do not determine the minimum number of faces or the minimum order of a tournament with Schütte's property.

If you use these proofs, please credit the authors, cite [Cinna Davis](https://itsdavis.com/) and the [particular argument or check](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/jeffries-dice-tournaments) you use, and cite the original questions. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
