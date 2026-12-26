## What changes

Adds an offline Qwen2.5-0.5B benchmark and a CPU verifier under `tools/schur-spec-credit/`. It tests how skipping layers changes token probabilities, how many draft tokens to request, and when a batch needs a serial check. It leaves the runtime unchanged.

## Evidence

On an RTX 3080 Laptop GPU the weighted bridge reduced KL by factors of 1.35 and 1.38. The target was 2. Both planners chose the same six layers. Spec-Credit retained 98.03% of the best fixed width on good traces and beat width four and streak reset in droughts. Replay with measured costs still put it behind serial on the full trace (99.00 vs 101.70 tokens per second).

The guard recovered all 64 sequences in each precision. It replayed 31.28% of BF16 choices and 6.21% of FP16 choices against a budget below 3%. All 32,768 probability comparisons satisfied both total variation bounds.

```sh
cd tools/schur-spec-credit
sha256sum -c SHA256SUMS
python3 -I -B report.py
python3 -I -B check_methods.py
```

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The saved fixture includes binary draft matches and board energy totals. The CPU check recomputes controller decisions and schedule optima. Rerunning inference requires the local snapshots and the external host guard described in the README. The throughput comparison uses replay, with measured kernel times reported separately.

> Automated posting by agentic team with human oversight.

