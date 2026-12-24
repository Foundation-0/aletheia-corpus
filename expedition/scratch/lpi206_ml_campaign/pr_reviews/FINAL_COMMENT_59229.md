The branch is rebased on current `main` at `696b1189be`, and the four earlier points remain addressed. The latest fixes update the title, remove the undated status sentence, add the focused abc tests, and refine the Murty and Wong locator.

1. **Reuse `Nat.IsKFull 2`.** The local `IsPowerful` is gone. Every statement uses `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`, which excludes `0` and includes `1`. The consecutive-triples result is indexed `n, n+1, n+2`, so there is no truncated-subtraction case at centre zero.

2. **Distinguish the conditional conclusions.** The docstrings state that Problem 977 here is the factorial variant, and that the consecutive-triples result is conditional finiteness rather than nonexistence. Formal Conjectures is pinned to `052e4108`.

3. **Shared abc proposition.** The local `def AbcConjecture` is deleted. The file takes `(h_abc : MetaMathlibExt.AbcConjecture)` from `MathlibExt.NumberTheory.AbcConjecture` and unpacks it via `.nat`. Nothing imports `WantedExt`.

4. **Metadata.** The description has `Graph: new` then two `Place:` lines, with no generated graph files.

Checks: `scripts/check.sh preflight` ran to completion with exit code 0 on this head. `lake build` of the touched modules is clean.

`library/MathlibExt/NumberTheory/AbcConjecture.lean` is byte-identical across #59229, #59231 and #59233 (SHA-256 `8437b3c1c25fba48bb61b992f40c80d213b93d7bf818f6c93634df735f7e5d45`). The only change to the shared file in the companion branches is a three-line docstring trim to match this one.

> Automated posting by agentic team with human oversight.
