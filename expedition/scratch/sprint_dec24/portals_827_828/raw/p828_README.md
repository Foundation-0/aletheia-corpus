# The Mandelbrot set is locally connected, in Lean 4

A Lean 4 formalization that began as a check of Manvir Jaswal's preprint *The Mandelbrot set is locally connected* and the papers it builds on. The final theorem has no hypotheses:

```lean
theorem mandelbrot_locallyConnected :
    LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

It is stated with Mathlib alone in [`lean/Challenge.lean`](lean/Challenge.lean) and proved in [`lean/Solution.lean`](lean/Solution.lean).

## How far to trust this

**In short:** that the theorem above is proved rests on Lean and on reading one line. That the Lean text follows the *papers* rests on reading by AI agents. No human expert has reviewed any of it, as far as this repository records.

### What is claimed, and on what basis

| Claim | Basis | Not covered |
|---|---|---|
| The Mandelbrot set is locally connected | Checked by Lean; axioms `propext`, `Classical.choice`, `Quot.sound` only. Two checkers that do not use Lean's kernel accept it too (table below) | Trusted: Lean, its exporter, the compiled Mathlib |
| The formal statement means that | It uses only Mathlib's definitions. A second form uses only `‖w - c‖` and connected subsets of `ℂ`. Read "as a hostile referee" by an AI agent ([report](lean/notes-review/Check-report.md), section 2) | It is short: please read it yourself |
| The results of Jaswal's papers that the proof uses are correct | Proved in Lean, some by another route than in the text. No fatal error was found, only steps stated without an argument, which are filled in | That each Lean statement says what the paper says: see "Statements" below |

**Different from the papers.** Jaswal cites Theorem B of Dudko and Lyubich for one class of parameters. That theorem is not formalized. The proof here uses an argument of our own in its place, written by AI agents and checked by Lean.

**Not formalized.** The preprint's other conclusions: that the boundary of the Mandelbrot set has zero area, that hyperbolic polynomials are dense in the family, and that almost every `c` is hyperbolic. Nothing here says whether those proofs hold.

### Which check ran on this version

Run on 25 December 2026, after the port to Lean's module system (`module` headers) and a clean-up of imports.

| Check | Result |
|---|---|
| Full build | passed |
| Axioms of the final theorem | `propext`, `Classical.choice`, `Quot.sound` |
| Axiom audit of the main results (`audit.sh`) | 933 of 933 use only these three |
| `lake comparator`: `Solution` proves exactly `Challenge` | accepted by Lean's kernel |
| The same with the independent checkers `nanoda` and `con-ron` | accepted by both |
| `leanchecker` on each compiled file | **not run on this version.** The comparator checks everything that the final theorem uses, but not the declarations it does not use |

An earlier version, of 23 December, passed the same checks and `leanchecker` on all its modules. There the independent checkers were also given deliberately broken proofs, and rejected them: [`Check-report.md`](lean/notes-review/Check-report.md), section 1. The port did not change the text of any statement; in 20 files a step of a proof or the visibility of an instance had to be adapted.

### Statements

* **Written by:** AI agents (Claude), like the proofs, from the text of the papers.
* **The final statement** is the only one that the truth of the theorem depends on. An error in a definition inside the library cannot make it false. It could only mean that an inner lemma says something else than its name or comment.
* **Links to the papers:** about 100 numbered results are cited in the comments (`[Jas26b, Lemma 5.2]`). The map from sections to files is [`PLAN.md`](lean/PLAN.md).
* **How they were evaluated:** many were compared with their source while they were being written, by the author or by a second AI agent, and some false or contradictory first versions were found and repaired that way. There has been **no systematic comparison** of all cited statements with the papers.
* **Our own argument:** its paper version was read by further AI agents, who found and repaired errors (the `*-check*.md` files in [`notes-review/`](lean/notes-review)). Where notes and Lean differ, Lean counts.
* **Labels in comments:** `NEW` is from the papers under review. `ACCEPTED` is older literature. It once meant "assumed"; for the final theorem nothing is assumed, so read it as the origin of a statement. Some theorems still take such facts as hypotheses, and these are supplied by proofs later on.

### Check it yourself

Read `lean/Challenge.lean`, then in `lean/`:

```sh
lake comparator               # Solution proves exactly Challenge; needs bwrap
./check.sh --build MLC        # full build
./audit.sh                    # axioms
```

Lake fetches Mathlib and Tau Ceti; `lake exe cache get` gets the compiled Mathlib. Prebuilt files of Tau Ceti are optional: [`lean/vendor/README.md`](lean/vendor/README.md). The scripts cap memory (5 GB for each Lean job, 12 GB together) and need systemd. More, with the independent checkers: [`lean/README.md`](lean/README.md).

## Where things are

* [`lean/`](lean): the formalization. [`README`](lean/README.md) (what the proof is), [`PLAN.md`](lean/PLAN.md) (papers to files, open points).
* `lean/ported/`: files of other people's libraries, with their licences and our changes. `lean/vendor/`: how the dependency Tau Ceti is fetched and was checked.
* `numerics/`: numerical experiments. They are not part of the proof.
* The papers are not included, for copyright reasons.
* Licence: Apache 2.0 ([`LICENSE`](LICENSE)), also for the ported files, whose authors are named in their headers.
