# Door 2 closure receipt

- Door 2 is closed. [Foundation-0/math0#349](https://github.com/Foundation-0/math0/pull/349) opened against `main` on 2026-12-26 at 10:38:50 UTC.
- Commit `c130aa5c5f786e76bbeb01c8a42ea712b40045f2` on `feat/zeta-simple-or-double-full-basis-record`.
- The 24-detector bound is 97.678944493980%, up 0.00023323 percentage points over NovaraX.
- Challenge submission `ahrazzle-simple-or-double-full-basis` was sent at 10:34:30 UTC. [Submission receipt](SUBMIT_RECEIPT_PUBLIC.md)
- The recorded `single`, `reference`, `fresh`, `export` and `check` stages all exited 0. The check used `nanoda_bin 0.4.32` and `leanchecker --from-export` and accepted 219,835 declarations with only `propext`, `Classical.choice` and `Quot.sound`.
- CPU-only packaging. Three Python modes validated all 42 exact families and reproduced the source and metadata hashes. Zero `lake build` or `leanchecker` reruns.
- The package regenerates the shared theory from the pinned public source. Its output matches the parent assembler at `27d0fd52aa5b` byte for byte.
- Packaged and live README and PR body passed `apros --dupes` with 0 failures and 0 warnings. Diff hygiene passed and the temporary worktree was removed.
- `math0.patch` SHA-256 `fb7afb0d9d253b75616df9713c5ba305918bd648b457bb01f41b3b1c99ab713f`.
- Generated `Solution.lean` SHA-256 `2aedc107aa46f03ba25389f1931d0856aaae888b9c1629f604aaaf816c9c2413`.
- `verification.json` SHA-256 `07218f77e1890fe3586594a686d623756b611c12185f38e9e26555a6d9b6a1ba`.
