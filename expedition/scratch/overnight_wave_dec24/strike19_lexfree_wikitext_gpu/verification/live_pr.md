## What changes

This tool tests whether a model can save bits by spelling a word once and referring to it later in the same document. It applies the same rules to English articles and Python files. It extends #525 with a larger static dictionary, five paired seeds at the main size and four model sizes.

## Evidence

At 1.51 million parameters, recency with merging cost 2.2793 bits per raw byte on WikiText-2 and 1.7632 on CPython. The static dictionary with 2,048 entries cost 2.7031 and 2.3133. Four of five checks passed. English beat shuffled merges by 0.0561 bits per byte, but p = 0.0201 missed the required 0.01.

At 4.49 million parameters the savings were 0.3929 and 0.4107 bits per byte. Both comparisons used three paired seeds. The curves do not share a score range, so neither gives a multiplier at equal cost per byte.

From `tools/lexfree-mtf-layer2-scaling/`, `python3 -I -B verify_results.py` checks 120 fits and both power traces. The three interpreter modes recovered all 894 documents and rejected 34 planted faults each.

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The loader initially mistook 31 rows inside articles for titles. Requiring blank rows on both sides fixed the split. All English fits were replaced. The CPython streams matched byte for byte. Automation covered implementation, execution and verification.

> Automated posting by agentic team with human oversight.
