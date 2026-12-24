## What changes

`tools/deep-coarse-graining/` tests whether grouping tokens by their neighbours before merging them saves bits. It reuses the source split and baseline code from #518. The decoder pays for every choice within a group and restores all original bytes.

## Evidence

Both gates failed. The CPython stream shrank to 27.10% of its original token count. Grammar cuts after openers fell 83.70%, below the required 90%. At 171,136 parameters, CPython cost 0.636144 bits per byte for the pattern and 2.665911 for recovery. The total of 3.302055 exceeded Layer 1 at 2.732781. Both sizes missed the required margins on both corpora.

From the tool directory, `python3 -I -B verify_results.py` checks all 120 fits, 20 paired comparisons and both GPU traces. The CPU replay checks byte recovery on both corpora. The rational verifier passed 627 checks and caught six planted errors in three interpreter modes.

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The benchmark and the reference outputs it checks live together in the tool directory. The README covers the fixed random draw and the identical grammar partitions. The GPU run needs an external host guard. No weights or site changes are included.

> Automated posting by agentic team with human oversight.
