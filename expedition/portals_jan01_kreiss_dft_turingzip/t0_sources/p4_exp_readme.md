# Experiments

These programs repeat the measurements of the paper. None of them is needed to compile or run a file. Run all commands in the main folder of the repository.

| File | Purpose | Needs |
|---|---|---|
| `extractors.py` | Runs the examples through every extractor that is installed | gzip, 7-Zip, Java, ... |
| `drivers/` | Small loops for extractors that are libraries, used by `extractors.py` | Go, Java, Node.js, Perl, PowerShell, Ruby |
| `bsd_gzip.sh` | Builds the `gzip` of FreeBSD and macOS on Linux | gcc, zlib headers, internet |
| `recheck/` | Repeats the finite check of the paper with separate programs | g++ with C++17 |
| `program_size.py` | Counts how many random programs fit into the format | |
| `busy_beaver.py` | Measures the universal machines | |
| `rule_110.py` | Draws Rule 110 from a raw DEFLATE stream | |

All of them also need Python 3.9 or newer.

## Extractors

`contents` extracts `.gz` files until the result is not gzip. `names` uses the names that are stored in the files, and `zip` extracts `.zip` archives.

```bash
python experiments/extractors.py contents
python experiments/extractors.py names
python experiments/extractors.py zip
```

Programs that are not installed are left out. You can also choose the examples, skip a slow program, or add another one.

```bash
python experiments/extractors.py zip parity_10110 --skip "BusyBox unzip"
python experiments/extractors.py contents --also "my gzip=/path/to/gzip -dc"
```

In the loops `names` and `zip`, write `{}` in the place of the file. This tests the `gzip` of FreeBSD on Linux. The one of macOS is `gzip-apple` in the same folder.

```bash
sh experiments/bsd_gzip.sh build/bsd
python experiments/extractors.py names --also "FreeBSD=$PWD/build/bsd/gzip-bsd -d -N {}"
```

> [!NOTE]
> The `unzip` of BusyBox needs about a second for each archive, so all examples together take more than ten minutes.

## Independent check in C++

The correctness of the `.gz` files depends on a finite check (Section 5.2 of the paper), which `turingzip` carries out in Python. If the compiler and the check had a mistake in common, nobody would notice it. So the programs in `recheck/` repeat it in another language, and share no code with the compiler.

```bash
sh experiments/recheck/run.sh
```

* `check.cpp` repeats the finite check for six programs.
* `chain.cpp` follows five examples from the first file to the last, and compares every file with its own simulation.
* `decoder_test.cpp` compares its gzip reader with the one of Python.
* `dump.py` writes the compiled parts of a program to a file for them. This is the only thing that they take from the compiler.

## Other measurements

```bash
# How many rules can a program have?
python experiments/program_size.py

# How slow are the universal machines, and what fits into an archive?
python experiments/busy_beaver.py

# The first 24 rows of Rule 110
python experiments/rule_110.py
```
