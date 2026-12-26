## What changes

A word list can remember spellings from pages the model can no longer see. This tool clears the list whenever the model starts a new block, then measures what keeping the list saves on the same text. It follows [the earlier comparison](https://github.com/Moissanite-Labs/weft/pull/526).

## Evidence

In ten English runs at a limit of 256 positions, clearing the list left a saving of 0.0386 bits per byte over static 2,048. Static 8,192 beat the reset method by 0.2530. Keeping the list saved a further 0.5035. Learned merges beat both controls in each scope with paired p below 0.01.

On CPython, keeping the list saved 0.5000 bits per byte. With resets, learned merges cost 0.0619 more than using the list alone. The larger static dictionary beat the reset method with merges by 0.1288.

All 894 documents decoded byte for byte. Three interpreter modes rejected 36 planted faults each, including a list carried across a reset. The [tool](https://github.com/Moissanite-Labs/weft/blob/f4bd16755b7a433f4aa4a75f03166f56ee7c1b84/tools/horizon-matched-mtf-audit/README.md) includes the paired results, device readings and replay instructions.

```sh
cd tools/horizon-matched-mtf-audit
sha256sum -c SHA256SUMS
./parity.sh
```

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

Blocks contain 160 or 320 bytes. They leave room for variable spelling lengths. The shares apply to these blocks. The original study used 96 positions and kept the word list throughout each document. Only this tool changes.

> Automated posting by agentic team with human oversight.
