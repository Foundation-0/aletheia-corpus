# Rota’s basis conjecture: prescribed flag blocks

**Status:** Partial result on an open problem.

**Lean status:** none.

An elementary Hall criterion tiles a bipartite grid by square blocks respecting specified row groups. The criterion is sharp under separate bounds on missing row and column adjacencies. It converts local square rearrangements of quotient bases into a full transversal decomposition for bases adapted to a common flag, subject to stated resource conditions. Neither an arbitrary flag instance nor the full conjecture is resolved.

[Proof, attribution and written audit](PROOF.md) · [Coordination issue #298](https://github.com/1337isnot1337/solved-conjectures/issues/298)

[Irregular block factors](IRREGULAR-BLOCKS.md) remove rank divisibility in the stated local setting, and [multiplicity transfer](MULTIPLICITY-TRANSFER.md) combines exact local repeated-copy arrangements. Neither resolves arbitrary one-copy instances.

The [last-row cofactor transfer](UNRESTRICTED-LAST-ROW.md) and the [matroid witness transfer](MATROID-WITNESSES.md) cover noncoset schedules with stated local completion data. The unrestricted one-copy conjecture remains open.

[Grade switches](GRADE-SWITCH-CYCLES.md), the [two-row cycle coefficient](TWO-LATE-CYCLE-COEFFICIENT.md), the [one-sided sign formula](ONE-SIDED-SIGNED-COEFFICIENT.md), and [paired-factor tests](PAIRED-FACTOR-SIGNS.md) characterize aspects of the frozen alternating certificate. The [small-cut formula](SIGNED-SMALL-CUTS.md) gives odd-shore cancellation, exact two-edge splicing, and connected nonzero masks at the stated already-known block-sum ranks. They do not establish the unrestricted one-copy conjecture.

## Repetition and two prescribed final rows

For an arbitrary matroid of rank $n$, the [exchange and rounding argument](TRANSVERSAL-REPAIR.md) gives an exact rainbow decomposition whenever every element is repeated $k$ times for any integer $`k\ge Cn^{5/2}(\log(2n))^{3/2}`$, with an absolute constant $C$. This estimate needs no common flag.

At one copy, the [two-row theorem](TWO-ROW-COMPLETION.md) keeps an early placement fixed when the column flats come from deleting pairs of a reference basis and each reference element is missing twice. Every cycle pattern works if the two remaining bases are known together. A [Hall test](HALL-REPAIR.md) gives a short repair for another class of prescribed placements.

The [review, sources and checks](REPAIR-AUDIT.md) distinguish these statements from the earlier alternating certificate. The one-copy problem for arbitrary inputs remains open.
