## What changes

`tools/alpha-lru-layer2/` tests whether a decoder can save bits by referring to a recent token by its position in a cache. It compares pointers with and without a second merge step against four controls from #523. The decoder reads an identity only on a cache miss.

## Evidence

Both gates failed overall. On CPython the merged stream used 0.4400 symbols per original token, below the 0.72 limit. The cache hit 23.01% of open tokens, short of 50%. At 171k parameters the model cost 3.290527 bits per byte against 2.732781 for direct prediction. At 1.51M it cost 3.057878 against 2.439258.

On the scoped grammar the method beat all four controls by the required margin at 171k. At 1.51M it saved 0.039694 bits per byte against entropy routing, short of 0.05.

The standard library checks cover 120 fits, 20 paired comparisons and both GPU traces. The exact verifier caught eight planted faults with identical output in three modes. CPU replay checked every recovered byte and the inputs to every miss prediction.

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The report gives ideal code lengths with shared models and dictionaries. CPython uses byte fragments, while the grammar uses whole names. The GPU launcher requires an external host guard. The tool saves no weights.

> Automated posting by agentic team with human oversight.
