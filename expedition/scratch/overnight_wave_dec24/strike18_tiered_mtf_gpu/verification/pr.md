## What changes

This tool tests whether a model can save bits by spelling a name once per file and referring to it by recency after that. It learns common pairs of references and syntax, then predicts those patterns and the spellings in one stream. The two controls reuse the split and training schedule from #524.

## Evidence

All six methods recovered every byte of 174 CPython files and 32,048 generated functions. On held-out CPython, 83.20% of name occurrences fell in the first 256 ranks. The merged pattern used 62.08% of the original token count. Including spellings and rank digits brought it to 72.49%.

All five checks passed. At 1.51M parameters across five seeds, inline merging cost 1.9775 bits per byte. Direct prediction cost 2.4393 (paired p = 1.70e-7), entropy routing 2.3678, shuffled merges 2.0450 and separate prediction 2.0152. Merging saved 0.0659 over inline coding alone on CPython and 0.0165 on the grammar.

From `tools/tiered-mtf-inline-layer2/`, `python3 -I -B verify_results.py` checks 120 fits, 20 paired comparisons and the GPU trace. The exact tests caught 19 planted errors in three interpreter modes.

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The rates assume shared dictionaries and models. This study counts whole names where the earlier cache counted byte fragments. The separate predictor also changes capacity allocation, so the difference cannot establish how much information syntax alone supplies. The tool saves no weights.

> Automated posting by agentic team with human oversight.
