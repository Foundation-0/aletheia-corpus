# Shipment receipt

- PR: https://github.com/Moissanite-Labs/kernels/pull/122
- Branch: `studies/post-transformer-deterministic-inference-monograph`
- Commit: `d9207b490fd77aae7cb1ff75bb74699a0de1c187`
- Files: 8 total, including README and manifest; sealed reference directory absent.
- Verifiers: 12/12 runs passed across two contexts and three modes.
- Output: byte-identical across six runs per script; standard error 0 B; `PYCACHE=0`.
- Output hashes: primary `1a037da45bec33008b1d7fce2178ad56b489d3c118c54f0d805f7ad54148682f` (419 B), independent `7dc23438ed8188b627ff743683cf94cb8cfdfbc8cdf21032e05d9dbb1159893b` (380 B).
- Manifest: 7/7 files passed before and after execution.
- Prose gate: 0 failures and 0 warnings locally and on the live PR body.
- Leak scans: 0 hits locally and on the live PR body.
- Live body: byte-identical to the staged body; remote head matched the commit.
- Cleanup: temporary clone and PR body files removed.
