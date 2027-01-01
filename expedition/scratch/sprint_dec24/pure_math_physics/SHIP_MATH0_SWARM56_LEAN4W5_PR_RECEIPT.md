# Math0 Lean 4 wave 5 shipment receipt

- PR: [Foundation-0/math0 #612](https://github.com/Foundation-0/math0/pull/612), open at verification.
- Branch: `studies/lean4-wave5-gestalten-weil-ski-theorems`.
- Commit: `efbb2f3a2c718f7018d30eca3a706daaa6d13859`, matching the live PR head.
- Payload: 11 files; manifest passed 10/10.

- Verifiers: 6/6 returned RC=0, with identical stdout per script, 0 B stderr and `PYCACHE=0`.
- Static stdout: 418 B; SHA-256 `c4cde95a647623d3380e7ece1ebf7505f33f528b6c598fdecf7a0b28e4975730`.
- Independent stdout: 562 B; SHA-256 `7f680363e2d78319b90a73bcb049af2733254f2645a7e29aa097d7e58526e93c`.

- Prose gates: 0 failures and 0 warnings locally and on the live PR body.
- Leak scans: 0 hits locally and on the live PR body.
- Live body: byte-identical to the gated draft; automated posting line present once.

- Status: all three modules `uncompiled_source`; `lake build` and `leanchecker --fresh` not run.
- `NO_FORCED_LINK` preserved.
- Cleanup: temporary clone, verifier outputs and PR body files removed.
