# Lean Proof

This folder contains a formal proof of the main results of the [paper](../paper/paper.pdf) in Lean 4. It uses only Lean and its core library, not Mathlib. It has about 16,000 lines, not counting the data of the compiled programs.

* [Building](#building)
* [What is proved](#what-is-proved)
* [What is not proved](#what-is-not-proved)
* [What you have to trust](#what-you-have-to-trust)
* [The two specifications](#the-two-specifications)
* [Directory structure](#directory-structure)

## Building

Install [elan](https://github.com/leanprover/elan), which downloads the right version of Lean, and run this in the folder `lean`.

```bash
lake build
```

| Command | Memory | Time |
|---|---|---|
| `lake build` | 10 GB | about 2 minutes |
| `sh tools/build_low_memory.sh` | 3.5 GB | about 5 minutes |

Most of this is the finite check of the programs. The second command runs these checks one after the other. The build prints the axioms that each result uses.

It also builds `.lake/build/bin/extractor`, a small extractor made from the definitions of the proof. The tests compare it with zlib and `zipfile`. They also check that the files in the theorems are, byte for byte, the files in `examples/`, and that the data of the proof is what the Python compilers write. Run them in the main folder.

```bash
python -m pytest -n auto tests/test_lean.py
```

## What is proved

### .gz files

`extract` is the extraction of a file, and `chain F i` is the result of `i` extractions of `F`. `D.file M t` is the compiled file for the machine `M` and the tape `t`. `D` stands for the pieces that the Python compiler has computed for `M`, and `D.check M` is the finite check of Section 5.2.

| Paper | Lean | File |
|---|---|---|
| Lemmas 1 to 4 (2 to 4 only for the stored names that occur in the chains) | `check_spec`, `act`, `shift`, `two_rounds`, `Checked.step` | `Round`, `Step`, `Chain` |
| Theorem 1 | `theorem1_part1` to `theorem1_part4`, `theorem1_part4_exact` | `Theorem1` |
| Lemma 5 | `Universal.no_data`, `halt_word`, `delete_zero`, `delete_one`, and for the whole run `lemma5`, `lemma5_space`, `final_tape` | `Cyclic` |
| Lemma 6 | `TwoSymbolMachine.lemma6` | `TwoSymbol` |
| Lemma 7 | `TagSystem.lemma7`, `lemma7_halt` | `Tag` |
| Theorem 2 | `Machine.theorem2`, `theorem2_first_byte`, `theorem2_result`, `gzFile_valid` | `General` |
| Theorems 1 and 2 for other extractors | `same_chain`, `Machine.theorem2_read` | `Transfer` |
| Theorem 3, the reduction for part 2 | `Machine.theorem3_part2` | `Growing` |
| Lemma 8 | `BoundedMachine.lemma8`, `toCyclic_halts`, `toCyclic_bound` | `Bounded` |
| Theorem 4, the reduction | `BoundedMachine.theorem4_reduction`, `maxBytes_le` | `Theorem4` |

**Theorem 1** holds for every machine `M`, all pieces `D` with `D.check M = true`, and every tape `t` with `Admissible M t`. This means that `t` is not empty, consists of symbols of `M`, and never gets `M` stuck. Nothing about the Python compiler is assumed.

**Theorem 2** holds for every machine as in Section 2.2 and every input.

```lean
theorem Machine.theorem2 (M : Machine) (t : List Char) :
    M.Halts t ↔ ∃ i, chain (M.gzFile t) i = none
```

`Machine.gzFile` is an ordinary function that is written out in Lean. It goes from the machine to a machine with two symbols, to a 2-tag system, to a cyclic tag system, to a tape of the universal machine, and to the file.

### Raw DEFLATE

| Paper | Lean | File |
|---|---|---|
| Theorem 5 | `Machine.theorem5`, `Machine.theorem5_reserved`, `Machine.rawStream_valid` | `Raw/Theorem5` |

**Theorem 5** has the same form as Theorem 2. `theorem5_reserved` adds the reason why the chain ends: the decoder reaches a block of the reserved type 3.

```lean
theorem Machine.theorem5 (M : Machine) (t : List Char) :
    M.Halts t ↔ ∃ i, Raw.chain (M.rawStream t) i = none
```

The finite check in `Raw/Check.lean` is organised differently from the one in the paper. It reads the instructions of every piece once and calculates which bytes each copy reaches.

### .zip archives

| Paper | Lean | File |
|---|---|---|
| Theorem 6 | `Zip.theorem6`, `Zip.cases_of` | `Zip/Theorem6`, `Zip/Automaton` |
| Lemma 10 | `SmallUniversal.lemma10_empty`, `lemma10_step`, `next_cells`, `lemma10`, `lemma10_space` | `Zip/Lemma10` |
| Lemma 11 | `TwoSymbolMachine.lemma11` | `Zip/Theorem7` |
| Theorem 7 | `Zip.theorem7`, with the example `Zip.busyBeaver_zip` | `Zip/Theorem7` |
| The translation of Lemma 11 is always too long for a machine as in Section 2.2 | `Zip.too_long` | `Zip/Length` |

**Theorem 6** is about `Zip.unzip`, a reader for whole archives. It holds for every machine `M`, all pieces `P` with `P.Accepted M`, which is the finite check of Section 9.2, and every input as in the paper that fits into the format. The first archive is `P.firstArchive M t`. The constants are `a = P.cellSize`, and `b₀` and `b₁` are the two values of `P.baseSize`.

**Theorem 7** holds for every cyclic tag system, every start string `d` over 0 and 1, and every `n` that satisfies the conditions in the paper. The words `ws` of the system are also over 0 and 1, and there is at least one. The first archive for a tape of `n` cells is `Zip.universalArchive (tape ws d 0) n`. For a machine `N` as in Section 2.2 and an input `w`, the words and the data are `N.zipWords w` and `N.zipData w`.

### Programs and examples

| Paper | Lean | File |
|---|---|---|
| The check passes for six programs (`.gz`) | `Parity.checked`, `Universal.checked`, ... | `Checks/*` |
| The check passes for five programs (`.zip`) | `Parity.accepted`, `SmallUniversal.accepted`, ... | `Zip/Checks/*` |
| The check passes for `U` (raw DEFLATE) | `Universal.rawGood` | `Raw/Theorem5` |
| Table of Section 10 (extractions, answers) | `parity_10110`, `is_4_prime`, `is_7_prime`, `collatz_7`, `universal` | `Examples` |
| Table of Section 9.4 (sizes, extractions, answers) | `Zip.table`, `Zip.parity_10110`, `Zip.counter`, `Zip.collatz`, `Zip.is_7_prime`, `Zip.universal`, `Zip.collatz_small` | `Zip/Examples` |
| Parity, for every input | `Parity.correct` | `Examples` |
| `counter_61.gz` ends after exactly 2<sup>64</sup> extractions | `Counter.counter_61` | `Counter` |
| Lemma 9 and `goldbach.gz` | `Goldbach.lemma9`, `Goldbach.chain_ends_iff`, `Goldbach.from_9` | `Goldbach` |

The programs that are in `examples/` but not in the paper, and all `.deflate` files except `universal.deflate`, have passed only the finite check in Python.

## What is not proved

* Undecidability, the bounds that no computable function can give, and completeness (Theorem 3, Theorem 4 and the last sentence of Theorem 5). This would need a theory of computable functions and of complexity classes. What is proved is that the reductions are correct.
* The algorithm in the first half of the proof of Theorem 4.
* The argument in Section 4.5 that the equations for the checksums can be solved.
* The shorter translation at the end of Appendix F.
* The calculation with mixed loops in Section 11.
* The compilers. Only what they have produced is checked.

## What you have to trust

### Lean

The proof depends on Lean's kernel and its three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, and there are no other axioms.

The finite check of the programs is a calculation in the kernel, without compiled code (`native_decide`). For this, the folder `Kernel` contains an extractor that works on large numbers instead of lists of bytes, and a proof that it agrees with `Spec.lean`.

### The statements

Lean checks the proofs, but not that the definitions and the theorems say the same as the paper. These are the parts to read.

| Topic | Definitions | Statement |
|---|---|---|
| Formats | `Spec.lean`, about 200 lines | |
| Turing machines | first half of `Machine.lean` | |
| Theorem 1 | `Compiled.file` in `Compiled.lean`, `Statement.lean` | `Theorem1.lean` |
| Theorem 2 | `readCell` in `General.lean`, `readResult` in `Result.lean` | end of `General.lean` |
| Theorem 3, part 2 | | end of `Growing.lean` |
| Other extractors | `steps` in `Simulation.lean` | `Transfer.lean` |
| Theorem 4 | `BoundedMachine` in `Bounded.lean`, `steps` in `Simulation.lean` | `Theorem4.lean` |
| Theorem 5 | `inflate`, `chain` and `ReservedBlock` in `Raw/Stream.lean` | `Raw/Theorem5.lean` |
| Theorem 6 | `Zip/Archive.lean`, `inflate` in `Raw/Stream.lean`, and `Inside`, `NeverStuck`, `Halts` and `Leaves` in `Zip/Automaton.lean` | `Zip/Theorem6.lean` |
| Theorem 7 | as for Theorem 6, and `CyclicSystem` and `DataBound` in `Cyclic.lean`, `tape`, `programText` and `system` in `Zip/Lemma10.lean`, `Contains` and `fill` in `Zip/Theorem7.lean` | `Zip/Theorem7.lean` |
| Examples | `EndsWith` in `Examples.lean`, `Answers` in `Zip/Examples.lean`, `Conjecture` in `Goldbach.lean`, `tape` in `Counter.lean`, `busyBeaver` and `blankTape` in `Theorem2.lean` | the same files, `Zip/Theorem7.lean` and `Zip/Length.lean` |

The machines are the lists `machine` in `Data/*`. They should agree with Appendices A, E and F.

> [!NOTE]
> Theorem 2 would be worthless if `gzFile` could ask whether `M` halts. It cannot, because Lean compiles it to a program. The same holds for `countingFile`, `rawStream`, `zipWords`, `zipData`, `universalArchive`, `readCell`, `BoundedMachine.gzFile` and `maxBytes`. A function that uses the axiom of choice to decide such a question would have to be marked `noncomputable`. `readCell` also gets `M` and `t`, but uses them only for the codes of the symbols. Everything else comes from the file.

## The two specifications

### Spec.lean

This is a transcription of RFC 1951 and RFC 1952, but stricter. It rejects features that our files never use: dynamic Huffman codes, comments, header checksums, the flag for text, and extra fields with a label other than `TM`. So every file that it accepts is a valid `.gz` file, but a file that it rejects might be valid, too.

This matters only at the end of a chain, so there we prove more:

* Every `.gz` file begins with the byte 31, but the last file of our `.gz` chains does not.
* `Transfer.lean` concludes that every other extractor follows the same chain and stops at the same place, if it reads the files that `Spec.lean` accepts in the same way and refuses this last one.
* Our raw chains end at a reserved block, which no decoder accepts.

The tests compare it with zlib on seven example files, five complete chains, and 59,000 valid, damaged and random files. Whatever Lean accepts, zlib reads in the same way.

### Zip/Archive.lean

This is a transcription of the zip specification, and also stricter:

* An archive consists of the entries, the directory and the end record, without gaps.
* All numbers must be right, including the checksums and everything that is stored twice.
* All names are different and contain only letters, digits, `_`, `-` and `.`.
* Every file has the date 1 January 1980 and no attributes. An extra field has the label `TM`, and the comment consists of printable ASCII characters.

Python's `zipfile` agrees with it on all 1077 archives of three chains, and on those of 2000 damaged archives that it accepts.

## Directory structure

All paths are relative to `TuringZip/`.

| Files | Contents |
|---|---|
| `Spec`, `Machine`, `Compiled`, `Statement` | Definitions |
| `Local`, `Round`, `Step`, `Chain`, `Theorem1` | Theorem 1 |
| `Simulation`, `Unary`, `Cyclic`, `Tag`, `TwoSymbol`, `Theorem2`, `Result`, `General` | Theorem 2 |
| `Transfer` | Other extractors |
| `Growing` | Theorem 3, part 2 |
| `Bounded`, `Theorem4` | Theorem 4 and Appendix D |
| `Checks`, `Examples`, `Counter`, `Goldbach`, `Runs` | Programs |
| `Pieces`, `Data/*` | Machines and their pieces, written by `tools/export_data.py` |
| `Kernel/*` | The finite check as a calculation with numbers |
| `Axioms` | Prints the axioms of each result |

`Raw/` contains Theorem 5.

| Files | Contents |
|---|---|
| `Stream` | Definitions |
| `Parse` | The instructions of a part of a stream |
| `Layout` | One round, from the properties in the structure `Good` |
| `Check` | The finite check implies these properties |
| `Tape`, `Run` | The automaton, and when the chain ends |

`Zip/` contains Theorems 6 and 7.

| Files | Contents |
|---|---|
| `Archive` | Definitions |
| `Symbolic` | Decoding with unknown bytes |
| `Automaton` | The tape with a fixed number of cells |
| `Layout`, `Check`, `Round` | The pieces, the finite check, and one extraction for all tapes |
| `Headers`, `Checksum`, `Files`, `Valid` | Whole archives, their checksums, and why they are valid |
| `Theorem6` | The chain |
| `Checks`, `Runs`, `Examples` | Programs |
| `Lemma10`, `Theorem7`, `Length` | The universal machine `V` |
