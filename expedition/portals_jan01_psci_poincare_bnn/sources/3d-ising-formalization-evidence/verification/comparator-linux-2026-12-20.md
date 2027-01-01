# Linux comparator result

[Reproduce the run](README.md) · [Theorem index](../docs/theorems.md) · [Configuration](../3d-ising-lean/comparator.json) · [Source manifest](SHA256SUMS)

**Accepted, 20 of 20 targets.** The combined profile ran on Linux from 22:42 to 23:13 UTC on 20 December 2026. The source snapshot is labeled 21 December 2026. These dates refer to the same run.

This document summarizes the operator’s run report. The operator retained the original JSON reports, logs and evidence archive on the verification machine. The table of digests below identifies those files. A fresh run produces its own evidence with different timestamps.

## What the run established

The comparator compared `Verification.Statements` with `Verification.Proofs` for the full list in `comparator.json`. It found matching statements and definitions, checked the permitted axioms, and replayed all 20 proofs in Lean’s default kernel. The list of definition holes was empty. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Recorded field | Value |
| --- | --- |
| Profile | `all`, 10 targets from each paper |
| Sandbox | `sandboxed = true` |
| Judgement | `accepted` |
| Default kernel | `success` |
| Exit code | `0` |
| Runner review | Accepted, including a separate `--review` |
| Elapsed time | 1,840.78 seconds, about 30 min 41 s |
| Peak job memory | 40.6 GB, measured by the job cgroup including page cache |

## Stages

The runner verified all 2,077 source files, copied them to a fresh workspace with no `.lake/`, and ran `lake comparator --config comparator.json --json`. The sandbox allowed network access only for dependency resolution. All packages were built from source without a prebuilt cache.

| Stage | Result | Recorded detail |
| --- | --- | --- |
| Resolve dependencies | Success | Nine packages at the pinned revisions |
| Build statements | Success | 28 verification modules plus dependencies |
| Export statements | Success | `leanexport` |
| Build proofs | Success | 1,649 proof modules and three verification modules |
| Export proofs | Success | `leanexport` |
| Compare statements | Success | All 20 targets |
| Check axioms | Success | Only the three permitted axioms |
| Replay proofs | Success | `leanchecker --silent --from-export`, Lean default kernel |

The statement build produced the 20 expected placeholder warnings, ten per paper. The solution build produced no warnings. The run reported no errors and an empty `stderr.log`.

## Environment

| Component | Recorded value |
| --- | --- |
| Platform | Rocky Linux 8, x86-64, non-root account, node-local workspace |
| Allocation | 32 CPU cores, 512 GB of RAM allocated, unlimited stack |
| Lean | `leanprover/lean4:v4.37.0-rc1` at `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| Mathlib | `e62b985f6c61653ebb17cb81d85565022fb1103d` |
| Lake and elan | `5.0.0-src+0b77e12` and `4.2.4` |
| Other tools | bubblewrap 0.11.2, Git 2.43.7, Python 3.12.14 |

The allocation describes this machine. The peak measurement is more informative for planning a rerun. It varies with the build, operating system and thread count.

## File identities

| File | SHA-256 |
| --- | --- |
| [`SHA256SUMS`](SHA256SUMS) | `c88420c319396697d1f391c57967d2ee6d7b453587b4161dee2cf03ffddf598d` |
| [Runner](run.py) | `510756fc018e768e1a86105b7556e706254273b841fb3c00c7ff808f0c3fd01b` |
| [`comparator.json`](../3d-ising-lean/comparator.json), copied as `config.json` | `7ee4cbd9da722b7c9740e9a974fdb63151a7211d931905d83885d9af3853b079` |
| `report.json`, 789,384 bytes | `8c12bb830927487bbc0a0d2fd1395e1927fdcf29e1bcbbe9901371085bab195e` |
| `run.json` | `49110fd4b4662d17d6f2849e5fc8d5338118a33d049a56ccfb2b3fb2e22bf8fe` |
| `stderr.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `evidence.zip` | `09b0cda7669ccacd763034225c804e09e89007f288a4f8c86961c446ab298f11` |

The source manifest covers the files under [`3d-ising-lean/`](../3d-ising-lean/). The additional documentation, [computed coefficients](../data/b_nk_n1_to_34.csv) and repository-level checks sit outside that manifest. The SHA-256 of the operator’s original Markdown report is `b0459f0f7ef4130b9e0bf2136ae89e155fbc47f96447da63cb7ab911a9c64ef0`.

## Limits of the verdict

The comparison applies to the [selected formal statements](../docs/theorems.md) with their hypotheses intact. In particular, C110 and the final part of C106 assume the one-sided power law (8.10). Matching the manuscripts to the formal statements is a separate mathematical review.

This run did not test the individual paper profiles or `--paranoid`. It did not build the entire library, certify the Appendix D estimates or check the external 34-order CSV. The [local Lean checks](README.md#local-lean-records) cover additional parts of the library.
