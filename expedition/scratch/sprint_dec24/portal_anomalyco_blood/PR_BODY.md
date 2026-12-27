Adds a self-contained, exact-rational abstract-interpretation verifier and zero-search witness checker under `studies/zerorc-abstract-interp-verifier/` with zero root-file edits. It separates forward bound inference (`mode_infer`) from linear-time certificate replay (`mode_check`) without floating-point arithmetic, external SMT solvers, or `assume` ops.

### Attribution

Clean-room Python 3 standard-library ports of bare verification mechanisms studied from [anomalyco/blood](https://github.com/anomalyco/blood) (MIT license, branch `dev`, commit `9c199f5`). No source files from that repository are copied here.

### What is included

- `verifier.py`: Exact `int` / `fractions.Fraction` intervals, IEEE-754 `binary16`/`binary32` directed rounding (`RNE`, `RU`, `RD`), linear-time difference-path and negative-cycle witness replay, `mode_infer` / `mode_check` with dead-branch checks, negative-dependency `CacheKey` + sticky `Gap`, and a 5-state `ProofState` lattice + `WRONG_FAILURE` mutation gate.

- `verify_suite.py` and `certificate.json`: Read-only deterministic verification suite locked to byte-exact parity against committed `certificate.json` (SHA-256 `1091578598b6abc69af7a9ebe829666afed39113217809b398918a1cb75b57b7`).

- `check.sh`, `README.md`, and `SHA256SUMS`: One-command isolated verifier, AST `float()`/`assert` static gate, and sealed SHA-256 manifest.

| Domain / Check | Certified | Defects Caught | Verified Summary |
|---|---:|---:|---|
| Neural networks | 3 | 2 | `Q15.16` overflow (`38448.5 > 32767`) caught and 2-spike peel (`5765.7 <= 32767`) certified; hybrid ball-box meet (`0.0003` skew) and raw simplex (`15 > 10`) refuted; Householder-Delta (`|a_t| <= 1`, `beta_t in [0, 2]`) all-step norm invariant |
| Tensor math | 3 | 3 | `binary16` RNE block-scale underestimation (`8255/65536 = 0.1259613 < 0.126`) caught and `fp16_ru` ceiling certified over 64 intervals; `binary32` reciprocal ceiling drop (`50 < 51` at `49/65536`) caught; 5D GQA stride chain (`sum = -1`) and off-by-one (`t <= 32`) caught |
| Continuum dynamics | 3 | 2 | Perturbed dissipative gradient flow (`lambda_L <= -1/4`, `R* = 1/25`) certified and unstable step (`eta > 2/L`) refuted; Steklov scale-crossing tube (`C(1, 100) in [0.2026, 0.2028]`); Bruhat-Tits subcritical Schur (`rho < p`) vs pinch (`rho = p`) |
| Forgeries & structural | 10/10 | 12 | 10/10 forged certificates rejected; `2,920/2,920` LEB128 varint checks; open-world shadowing false hits `1 -> 0`; `125/125` non-escalating lattice triples; unrelated-crash false mutation kills `1 -> 0` |

### Scope

Covers straight-line exact-rational numeric IR graphs, IEEE-754 directed rounding on bounded intervals, affine loop invariants, and integer difference constraints. Dependent-type theorem proving, full non-convex neural network weight search, and GPU kernel codegen remain out of scope.

### Verification

- `cd studies/zerorc-abstract-interp-verifier && ./check.sh` -> `ALL_CHECKS_PASS=1` (byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `float()` calls, `5/5` `SHA256SUMS` OK)

- `python3 -I -B -m unittest discover -s scripts -p test_corpus_audit.py` -> `7/7 OK`

- `python3 -I -B -m unittest discover -s scripts -p test_check_index.py` -> `7/7 OK`

- `python3 -I -B scripts/check_index.py` -> `36 records and 18 notes indexed`

> Automated posting by agentic team with human oversight.
