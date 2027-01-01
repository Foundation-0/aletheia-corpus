# Turing Zip

Files that run a program when you extract them again and again. It works with `.gz`, `.zip` and raw DEFLATE.

```bash
while ls *.gz; do gunzip -N *.gz || break; done
```

This loop is only the clock. It repeats `gunzip` and never looks at the data. The program, its input and its memory are inside the file. Each extraction gives the next `.gz` file, and two extractions carry out one step of a Turing machine. When the machine halts, the last file is named after the answer. `gunzip` is unmodified, and every file on the way is valid, with correct checksums and sizes. To try it, copy one `.gz` file into an empty folder, because `gunzip` deletes the file that it extracts.

One of the programs is an interpreter, so repeated extraction of `.gz` files or raw DEFLATE is Turing-complete, and no algorithm can always tell whether unpacking a nested `.gz` file will ever end. The `.zip` format limits the size of a file, so there a program has a fixed amount of memory, like a real computer.

The proofs are in the [paper](paper/paper.pdf), and most of them are also [checked in Lean](lean/README.md). The paper has not been peer-reviewed yet. Its DOI is [10.5281/zenodo.25834904](https://doi.org/10.5281/zenodo.25834904). How AI was used is described in the section "Use of AI" of the paper.

## Requirements

* `sh`, `gunzip` and `unzip` to run the examples
* Python 3.9 or newer to compile your own programs

There is nothing to install, because the compilers use only the standard library of Python. Clone the repository and run all commands in its main folder. On Windows, use Git Bash. On Linux and macOS, write `python3` if there is no `python`.

The tests, the check in C++, the Lean proof and the paper need more tools. [CONTRIBUTING.md](CONTRIBUTING.md#requirements) lists them.

## Usage

Run an example. The script works on a copy in a temporary folder.

```bash
sh tools/run.sh examples/parity_10110.gz
```

```
24 extractions, answer: ODD
```

It uses the programs of your system. Add `-N` to use the file names stored in the files, like the loop above. `.zip` files work the same way.

```bash
sh tools/run.sh -N examples/is_4_prime.gz
sh tools/run.sh examples/parity_10110.zip
```

Python is much faster for long chains, because it does not start a program for each extraction.

```bash
python -m turingzip run examples/is_7_prime.gz
```

Compile a program and its input. The extension of the output selects the format: `.gz`, `.zip` or `.deflate`.

```bash
# Is 9 prime? {1*9} means nine ones
python -m turingzip compile programs/prime.tm "^{1*9}|AA" -o is_9_prime.gz

# The same as a .zip archive, where the tape has a fixed length.
# This program wants n - 2 ones
python -m turingzip compile programs/small_prime.tm "_11|{1*7}_" -o is_9_prime.zip
```

If you want to use the command `turingzip` in other folders as well, run `python -m pip install .` in a virtual environment, or `pipx install .`.

The compiler simulates the program, tells you the number of extractions, and checks every pair of neighbouring cells before it writes the file. For a `.zip` archive, this can take a minute. The first lines of each file in `programs/` describe its tape.

## Examples

The last three columns show the number of extractions for each format.

| File | Question | Answer | `.gz` | `.zip` | `.deflate` |
|---|---|---|---|---|---|
| `parity_10110` | Does 10110 have an odd number of ones? | `ODD` | 24 | 15 | |
| `leap_year_2028` | Is 2028 a leap year? | `LEAP_YEAR` | 20 | 21 | |
| `brackets` | Does every bracket in `(()())` have a partner? | `BALANCED` | 60 | 75 | |
| `palindrome` | Is `racecar` a palindrome? | `PALINDROME` | 80 | 83 | |
| `is_4_prime` | Is 4 prime? | `COMPOSITE` | 124 | 53 | |
| `is_7_prime` | Is 7 prime? | `PRIME` | 1796 | 579 | |
| `coprime_4_9` | Are 4 and 9 coprime? (Euclid's algorithm) | `COPRIME` | 832 | too big | |
| `collatz_7` | Does the Collatz sequence of 7 reach 1? | `REACHED_1` | 188 | 177 | 161 |
| `busy_beaver_4` | Does the busy beaver with four states halt? | `HALTED` | 236 | 263 | 235 |
| `universal` | Does this cyclic tag system halt? | `HALTED` | 384 | 477 | 367 |
| `counter_61` | How long does it take to count from 0 to 2<sup>61</sup> − 1? | `DONE` | 2<sup>64</sup> | 2<sup>64</sup> − 123 | 2<sup>64</sup> − 125 |
| `goldbach` | Is Goldbach's conjecture false? | `NO_PRIME_PAIR` | unknown | too big | unknown |

You can also extract `parity_10110.zip` by hand, by opening one archive after the other. The last one contains `ODD.txt`.

> [!NOTE]
> The first line of the last file in a `.gz` chain is the answer, and the rest of it is binary data. A `.zip` archive always contains the next archive, so there the answer appears next to it, for example as `ODD.txt`. A chain of `.deflate` files only ends, without an answer, so there are only examples where the end says enough. They need Python, because there is no common program for files without headers.

> [!NOTE]
> Nobody has extracted `counter_61` to the end. At a million extractions per second, it would take more than 500,000 years. The numbers follow from the program, and the one for `.gz` is also proved in Lean. The `.gz` and `.zip` files stay below 1 MB all the way, but a `.deflate` file grows with every extraction.

## Writing programs

A program is a text file with one rule per line. This one flips every bit of its input.

```
start: flip
halt:  DONE

# state  symbols  write  move  next
flip     0        1      R     flip
flip     1        0      R     flip
flip     _        _      L     DONE
DONE     01       =      L     DONE
```

Save it as `flip.tm` and compile it with the tape `0110`, or `0110_` for `.zip`. The answer is only `DONE`, because the tools do not show the tape. A program must put its result into the name of a halting state.

* `_` is a blank, unless a line like `blank: 0` chooses another symbol.
* `=` writes back the symbol that was read.
* `#` starts a comment, so it cannot be a symbol.
* The tape is unbounded to the right, and the machine starts on its first cell.
* The machine halts when it walks off the left end in one of the states after `halt:`. The name of this state is the answer. It may contain letters, digits, `_` and `-`.
* If there is no rule for what the machine reads, it gets stuck. The compiler reports this only for the steps that it simulates, one million by default (`--steps`). If it happens later, the files after that contain garbage.

For `.zip` and `.deflate`, the machine halts as soon as it enters a halting state. The tape of a `.zip` archive cannot grow, so write it with all its blanks. If it is too short, the answer is `TAPE_FULL.txt`. A chain of `.deflate` files ends with an invalid stream.

The rules must fit into the 32 KB window of the format, and the compiler tells you if they do not. In our tests, all random programs with up to 32 rules fitted into `.gz` files, and most of them into `.zip` archives. Larger ones can fit if their rules are regular: `universal.tm` has 57 rules and fits into `.gz`, but not into `.zip`.

The names of the halting states need space, too. A `.zip` archive has room for at least 30 characters, and small programs in `.gz` files for hundreds. With `gunzip -N` the answer becomes a file name, and most systems allow only 255 characters there.

## Tested extractors

* `.gz`: GNU gzip, pigz, the `gzip` of FreeBSD and macOS, 7-Zip, WinRAR, Go, Java, .NET, Node.js, Perl, Python and Ruby
* `.zip`: Info-ZIP, 7-Zip, WinRAR, libarchive, BusyBox, Java, .NET, Python, PowerShell and Windows Explorer

BusyBox runs only small `.gz` programs, because it cannot skip more than 16 KB at once. libarchive extracts up to 24 layers in one call, so two of the examples (`parity_10110` and `leap_year_2028`) need no loop.

```bash
bsdcat examples/parity_10110.gz | head -n 1
```

## Directory structure

```
turingzip/     the compilers for .gz, .zip and raw DEFLATE, and their checks
programs/      Turing machines
examples/      compiled files
tools/         scripts to run a file, and to build the examples and the paper
tests/         tests in Python
experiments/   measurements of the paper, and an independent check in C++
lean/          formal proof in Lean 4
paper/         the paper
```

## Related work

[Kwert](https://esolangs.org/wiki/Kwert) by Arctenik was first to compute with raw DEFLATE streams that are inflated again and again. The paper compares the two constructions.

## Development

See [CONTRIBUTING.md](CONTRIBUTING.md) for the tests and the build of the paper, [experiments](experiments/README.md) for the measurements and the check in C++, and [lean](lean/README.md) for the formal proof.

## License

Copyright &copy; 2026 Anar Bastanov <br>
Source code and examples are distributed under the [MIT License](LICENSE). <br>
The paper and its figures are licensed under [CC BY 4.0](paper/LICENSE).
