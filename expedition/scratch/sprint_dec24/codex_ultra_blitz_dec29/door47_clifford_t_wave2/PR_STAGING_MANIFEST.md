# PR staging manifest

**Target** [Foundation-0/math0](https://github.com/Foundation-0/math0), under `studies/clifford-t-wave2/` only. The [preceding study](https://github.com/Foundation-0/math0/pull/454) remains unchanged.

**Suggested title** — Verify original-width Clifford+T schedules for all 45 Feynman QC inputs

**Suggested summary** — Add 45 primitive Clifford+T circuits with exact full-space verification. Fifteen unambiguous inputs improve count against the audited comparisons, including one software-only comparison. A further 25 tie the count threshold and improve a measured pair. Three reproduce a pair. Two inputs use repeated operands and are reported separately. Include the dated literature audit, an independent checker, deterministic synthesis, mutation tests and a joint T-count and T-depth comparison.

## Staged files

[clifford-t-wave2.zip](clifford-t-wave2.zip) contains a single study directory. Its `SHA256SUMS` lists each staged file except itself, with the hashes of the final public names and contents. [stage.py](stage.py) reproduces the archive from the working study.

| Public path | Contents |
|---|---|
| `README.md` | Full report, scorecard, proofs, links and commands. The working report is `DOOR47_CLIFFORD_T_WAVE2_REPORT.md`. |
| `verify.py` | Byte-identical copy of `verify_door47_clifford_t_wave2.py`. References in the scripts and documentation use the public filename. |
| `circuits/*.qc`, `splits/*.tsv` | 45 final primitive programs and five lists of gate lengths. |
| `metrics.tsv`, `scorecard.tsv`, `frontier.tsv` | Measured operator costs, comparison results and nondominated pairs. |
| `engine/`, `extras/`, `special/` | C11 search, Python synthesis, tests and construction notes. |
| `prior/` | Source citations, audit scripts, paper hashes, previous results and external file evidence. |
| `seeds/` | Ten CC BY 4.0 submissions with licenses, nine earlier input listings and attribution. |
| `reference/PINNED`, `reference/LICENSE.md`, `fetch.py` | Input digests, upstream license and download helper. |
| `run_r4.sh`, `rebuild.sh`, `check_multipliers.py`, `scorecard.py`, `receipts/` | Reproducibility checks and saved results. |
| `.gitignore`, `SHA256SUMS` | Exclusions and integrity check. |

The archive omits local logs, caches, binaries, trial outputs, packaging tools and the downloaded QC and TfP reference files. Ten upstream QC files contain explicit redistribution restrictions. The [benchmark source](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc) is pinned at `cbf70f6ba1dd743c929f838cf1482f83407ee170`. The fetch helper checks each digest before use. Preserve [seed attribution](seeds/README.md) alongside the adapted circuits.

## Replay from the extracted study directory

```sh
sha256sum -c SHA256SUMS
python3 -I -B fetch.py --seeds
(cd reference && sha256sum -c PINNED)
R4_PARALLEL=1 bash run_r4.sh
python3 -I -B -W error engine/test_core.py
python3 -I -B -W error check_multipliers.py | cmp - receipts/multipliers.tsv
python3 -I -B -W error scorecard.py
bash rebuild.sh
sha256sum -c SHA256SUMS
```

For verification alone, `python3 -I -B fetch.py` obtains just the pinned QC files. The isolated verifier is offline once they are present. The archive is a local handoff. No branch, commit, push or pull request is created by the packaging script.
