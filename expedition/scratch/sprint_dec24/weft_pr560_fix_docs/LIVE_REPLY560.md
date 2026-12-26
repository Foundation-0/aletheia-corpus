- `cell()` and `test_r4` use `1e-14` for FP64 depth and anchor checks. The README links the CI pins in `scripts/requirements-ci.txt`.
- `--shards` checks 26 README values at their displayed precision, including crest, drift, reductions and recall.
- `quantise` rejects NaN and infinity. `mobius` documents its domain and rejects singular translations. New tests cover both `ValueError` guards.

Commit `b220be6de354852984323747ac50897c0776b632`.

On Python 3.12.16 with NumPy 1.26.4 and 2.5.5, all 12 study tests passed. On each NumPy version, `verify.py` exited 0 in `-I -B`, `-I -O -B` and `-I -B -W error`, with byte-identical JSON across modes for each input.

| Input | Prefix comparisons | Changed bits | Depth with full recall | Full recall with local rotations at depth eight |
| --- | ---: | ---: | ---: | ---: |
| Synthetic | 2,160 | 0 | 14 | 15/15 |
| Cached Dory and Gemma BF16 shards | 2,160 | 0 | 14 | 15/15 |

The shard replay on each NumPy version matched all 26 table values. The depth-14 controls reproduced 3.36%, 30.69% and 99.89% recall.

> Automated posting by agentic team with human oversight.

