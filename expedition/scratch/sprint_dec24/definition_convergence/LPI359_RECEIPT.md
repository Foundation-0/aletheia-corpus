# LPI-359 scratch receipt

- Lean 4.36.0, pure `Init`, built with `-DwarningAsError=true`. The supplied `leanchecker --fresh` run exited 0 in 48.2 s.
- 77 theorems. Axiom union `propext`, `Quot.sound`. Coverage `PUBLISHED_MATCHED=145`, `SILENTLY_DROPPED=0`.
- Python `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, empty stderr, zero floats or assert statements, 95 checks.
- Identical Python stdout SHA-256 `ba0ea367a22b9c7a781cde0710104d8b3ce2bd2844ee38672952732bca585947` (8247 bytes).
- T1. `varpi = 2*phi - 1 = sqrt(5)` is a uniformizer and `phi` a unit. `[2I,2I] = 2I`, with quotient `A5` and solvable subgroup `2T`.
- T2. A shared record can block recovery. Strict increase along a monotone walk blocks any return to its starting record.
- T3. At five the assigned and computed gaps are both −2 for different inputs. The computed gap needs a Rees correction of at least two.
- O1. The tripod blocks subtraction. O2. Lattice rank supplies no probability law. O3. Rotation equivariance and thin tails leave Gaussian moments unproved.

## SHA-256 of scratch files (excluding this receipt)

- `ba0ea367a22b9c7a781cde0710104d8b3ce2bd2844ee38672952732bca585947`  `DEFINITION_CONVERGENCE_CERT.json`
- `bfe00df0334a6634628250a1f3f6941fe608a027da7bb03e8df9dd51b7d3e1b9`  `DEFINITION_CONVERGENCE_SYNTHESIS.md`
- `e0923f641757ccb644c12871abe44952d0ef93e74986205eee2a56a0ff11b70f`  `DEFINITION_LPI359_PR_BODY.md`
- `888867213b08add193f2256d19289fd4e79263033520e9221dbce7fa50bd1a2f`  `DEFINITION_PHI_QUOTIENT_LEAN_AUDIT.txt`
- `2e8ecd1920453959d06258a0eca0dd7f6ee2e2aafb67719eeb63a6bbd3a8a2f0`  `DEFINITION_STAGE_RECEIPT.md`
- `c7701bae9cb0239c94ef032f8e19b793f3d9a81f8bec83a51fbe2fbd800b5e9a`  `DefinitionPhiQuotient.lean`
- `563d986e017cc8e1dff5778f73e1c6c9f46cd31a7bc01c3eca0fcebd3696150d`  `WEAVER_LPI359_DEFINITION_CONVERGENCE.md`
- `a72c3ea32056b0d6cde5baaf9bcd05e3c5115615d27636bf9c748c208712b83f`  `ext_lpi359_finish_astra.log`
- `2fac86e8768139e48c6d40b037de29a925d39cda803fd99fe8a78ac0c02e4f0f`  `ext_lpi359_opus56.log`
- `7abae72a88a9343ff164802cc1b54bb2ebe3d6e2d0a79006a68129ca0502eea7`  `ext_stage_definition_lpi359.log`
- `64d3e963dd02cd99097092612252b31a685fef539039b62421017979c5e91ffc`  `gen_icosian_certs.py`
- `842bd374fc5e91691de0b71e4163c13517ade57bed67d90f73b4fded51c599a7`  `verify_definition_convergence.py`
