# Corollary 24.3

The [Lean statement](../../checks/v3/Corollary243.lean) combines the two parts of [Corollary 24.3](../../paper/determinacy.pdf#page=93) for the same models. It uses the ambient hypothesis and the forcing extension relation of §24. Elementarity and Ramseyness hold for all the indicated parameters. Strict inclusion in generic HOD uses the empty parameter.

The joint proof has its own [records](../v3/). This directory records a separate export of exactly the revised corollary, checked after the editorial changes. The [live comparison](report.txt) matches the export with Lean. The explicit dependency walk reaches 18,664 declarations and excludes the conditional derivation from the external lower bound. The only axioms reached are `propext`, `Classical.choice` and `Quot.sound`. The [differences](live/differences.tsv) concern cached summaries. The three explicit traversals agree at every record, and the stored summary at the [root](live/roots.tsv) also agrees.

Lean, Nanoda and Doppio each accepted the proof. Each rejected the export with the proof of the root replaced by its type. The [receipt](acceptance.json) identifies both streams and the source. For reproduction see the [replay script](../../verification/replay_corollary.py) and [commands](../../BUILDING.md).
