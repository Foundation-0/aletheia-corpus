# MLC: status

**`MLC.mlc_unconditional : LocallyConnectedSpace M` (`MLC/Main.lean`): the Mandelbrot set is locally connected. No hypotheses.** Axioms: `propext`, `Classical.choice`, `Quot.sound`. First reached on 23 December 2026.

* **The statement in the words of Mathlib only:** `Challenge.lean`, `mandelbrot_locallyConnected`; a second form there uses only `‖w - c‖` and connected subsets of `ℂ`.
* **To check it:** read `Challenge.lean`, then run `lake comparator`; see "Checks" below, and [the main README](../README.md#how-far-to-trust-this) for what passed when. Build and axioms alone: `./check.sh --build MLC`, `./audit.sh`.

## What the proof is

* **Jaswal's papers.** Every result of the preprints that the proof uses is proved in Lean, some by another route than in the text (that the Lean statements say what the papers say was not compared systematically). No fatal error was found in them, only small gaps (steps stated without an argument), all filled where the proof needs them.
* **Dudko and Lyubich, Theorem B (Publ. Math. IHES 2026), which Jaswal cites for the parameters of bounded satellite type.** It is NOT formalized. It is replaced by our own proof of what is needed (`Wr.DLFib`, rigidity): widths of rectangles on average (`Ct.countGoal_53`), a rectangle that reproduces itself (`Nc.al`), the wave argument (`MLC.waveBd`), uniform data at all levels (`Bus.deliver`), equality of parameters with the same data (`Re.end_holds`). Paper version: `notes-review/AL-proof.md`, `Chain.md`, `PartB-*.md`; where Lean and the notes differ, Lean counts.
* **The older literature** (tuning theorem of Douady and Hubbard, Yoccoz's theorem outside a countable set, Milnor's facts on rays, what was used of [Lyu99]) is proved too.
* **Used from other projects:** Mathlib, Tau Ceti (as a dependency), and ported files of `no-wandering-domains` and Carleson (`ported/`, licences there).

Who checked: the proofs were written by AI agents and are checked by Lean. The paper notes have been read by AI agents only, by no human expert.

## Conditional forms that are kept

`MLC.mlc₈₁`, `mlc_of_dudko_lyubich`, `mlc_iff` (`MLC/LyTop.lean`), `Ck.mlc_of_thmB` (hypothesis: Theorem B of Dudko and Lyubich with the definitions of their paper), `mlc_of_rigid`, `Bus.mlc_of_wave`: they show what follows from which statement. `mlc_unconditional` needs none of their hypotheses.

## Checks

**What passed, on which version, and how the statements were evaluated: [the main README](../README.md#how-far-to-trust-this).** This section has the commands.

* `lake comparator`: configuration `comparator.json`, Lean's kernel only; needs `bwrap`. With nanoda and con-ron too: `./comparator.sh --config comparator-checkers.json` (about 17 minutes, memory limit 10 GB, temporary files on disk). A solution with the proof missing is rejected (`sorryAx`).
* nanoda and con-ron separately, with negative controls: `notes-review/Check-report.md`, section 1.3.
* `./check.sh --build MLC`, `./audit.sh`, `./recheck-own.sh` (`leanchecker`).
* Trusted: Lean's exporter and the compiled Mathlib. The meaning of the statement is for the reader: `Challenge.lean`.

## Where things are

* `MLC/`: the proof; `PLAN.md` says which file belongs to which section of the papers.
* `ported/`: files of other people's libraries, with their licences and the list of our changes. Tau Ceti is a dependency, pinned in `lakefile.toml`; `vendor/`: prebuilt files and their check.
* `notes-review/`: the paper proofs behind the Lean files, readings of them, and `Check-report.md`. Its `README.md` has a guide and the list of references.
* `MLC.lean` imports everything; `MLC/Main.lean` has the final theorem.

Memory: call Lean only through `./check.sh`, `./audit.sh`, `./recheck-own.sh`, `./comparator.sh`; they keep it under a fixed limit.
