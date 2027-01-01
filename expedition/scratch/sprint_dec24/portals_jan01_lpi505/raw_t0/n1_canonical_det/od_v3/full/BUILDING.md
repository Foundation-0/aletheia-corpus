# Building the paper and checking the proofs

Use a clean checkout of tag `v3.0.0`. Run the commands from its root in a POSIX shell. The paper build and the proof checks are independent.

## Check the release files

With Python 3.11 or later and only the standard library, run

```sh
python3 -B verify.py
```

This checks the [release manifest](SOURCES.sha256), exact paper inputs and PDF, two historical replay archives, 3,390 production sources and 31 separately packaged Lean checks. It compares the recorded Lean, Doppio and Nanoda verdicts for the nine v2 integration selections, [14 v3 selections](evidence/v3/) and the [dedicated export of Corollary 24.3](evidence/corollary243/). A successful file check authenticates the supplied records. Run the commands below for new kernel checks.

## Build the paper

Use pdfLaTeX with the packages listed in [main.tex](paper/main.tex), including `newtxtext` and `newtxmath`. A full TeX Live installation provides these.

```sh
sh paper/build.sh
```

The script runs four passes, checks the final log and writes [paper/determinacy.pdf](paper/determinacy.pdf). It leaves intermediate files in `paper/build/`. TeX installations can produce different PDF bytes. Run the release file check before rebuilding in place.

## Check the current Lean statements

Use Lean 4.36.0 and the package revisions in [lake-manifest.json](lake-manifest.json). Lake needs network access if dependencies are missing. After making the pinned mathlib revision available, its cache can be populated with `lake exe cache get`. Building the entire development can take considerable time and disk space.

```sh
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true checks/v3/Corollary243.lean
lake env python3 -B verification/statement_tests.py
```

The [statement tests](verification/statement_tests.py) check the intended signatures and reproduce 46 rejections of altered signatures. They include changes to the original witnesses, omitted premises and two attempts to assert an additional conclusion for the intersection.

## Replay v3 with three kernels

Follow the [dependency guide](verification/DEPENDENCIES.md) to prepare the Lean installation, the offline Doppio guest and the Nanoda executable. Use the variables `LEAN`, `VM` and `CHECKER` as there. Use absolute paths and fresh output directories. The replay scripts use the authenticated comparator, guest launcher inputs and corruption generator from the core archive. Run after the Lake build above.

```sh
lake env python3 -B verification/replay_corollary.py --toolchain "$LEAN" \
    --guest "$VM" --nanoda "$CHECKER" --out "$PWD/.verification/corollary243"
lake env python3 -B verification/replay_v3.py --toolchain "$LEAN" \
    --guest "$VM" --nanoda "$CHECKER" --out "$PWD/.verification/joint"
```

The first command compiles and exports [the corollary](checks/v3/Corollary243.lean) itself. The second rebuilds the audit and type modules, runs fresh Lean replay, exports [the joint theorem](lean/V3Becker/Review.lean) and checks the recorded hashes. Both commands compare the declarations with the live Lean environment, traverse the proof dependencies and require each kernel to accept the proof and reject the corrupted export. Doppio runs three trials per verdict.

For all 14 v3 selections, append `--all` to the second command and choose a new output directory. To replay a single stage, use `--stage v3a`, `--stage v3b` or `--stage final`. The optional `--keep` retains the exported proof streams. By default the joint theorem at each stage also undergoes six well-typed substitution tests and a duplicate-root test. The option `--skip-substitutions` omits only those extra tests.

## Historical core and Goldberg proof builds

The archives preserve the original verification inputs byte for byte. This includes historical working titles, prepublication wording and earlier verification notes. For the released text, licensing and final scope see the [paper](paper/determinacy.pdf), [license](LICENSE.md) and [verification guide](VERIFICATION.md).

| Input | SHA-256 |
| --- | --- |
| [Core](verification/core.tar.gz) | `ba75643f96a709d88d08e6917b955b1c4ae789a6ca6e500b675fea6c6360f3ef` |
| [Goldberg and integration](verification/goldberg-full.tar.gz) | `fd609d50bd23beb43c667c243f368baf5334e0bf2450f0fed4b2fd7e7a5f5f6d` |

Use new directories, absolute paths without colons and Python with assertions enabled. The following steps only require Python.

```sh
python3 -B verify.py --unpack .verification/v2
P="$PWD/.verification/v2/core"
F="$PWD/.verification/v2/full"
OUT="$PWD/.verification/base-run"
RUN="$PWD/.verification/full-run"
python3 -B "$P/verify.py" files
python3 -B "$F/verify_full.py" files
```

### Rebuild the two archived stages

Follow the [dependency guide](verification/DEPENDENCIES.md) to set `LEAN` to the Lean 4.36.0 installation, `PKGS` to the built packages directory, `VM` to the prepared Doppio guest directory and `CHECKER` to the Nanoda executable. The tested configuration uses Apple silicon, macOS and local virtualization. The verifiers check exact toolchain, dependency and checker identities. The repository omits these external binaries. Allow tens of gigabytes for dependencies and temporary data.

```sh
python3 -B "$P/verify.py" extract --out "$OUT"
python3 -B "$P/verify.py" build --out "$OUT" --toolchain "$LEAN" --packages "$PKGS" --jobs 2
python3 -B "$P/verify.py" check --out "$OUT" --toolchain "$LEAN" --packages "$PKGS" \
    --guest "$VM" --nanoda "$CHECKER" --label audited
python3 -B "$F/verify_full.py" --core "$P" --out "$OUT" --toolchain "$LEAN" --packages "$PKGS" \
    --guest "$VM" --nanoda "$CHECKER" --run "$RUN"
```

The core check replays 19 proof and corruption pairs. The final command builds the extension and checks nine pairs including the joint theorem, the relative comparison and their combination. Look for the final success reports and compare `$RUN/evidence` with the [recorded results](evidence/clean-logs/). To retain regenerated proof streams, pass `--keep` to the respective check commands. Use fresh output directories for interrupted builds.
