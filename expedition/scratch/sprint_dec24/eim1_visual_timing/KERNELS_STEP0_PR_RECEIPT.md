# RTX 3080 calibration PR receipt

- PR [Moissanite-Labs/kernels #47](https://github.com/Moissanite-Labs/kernels/pull/47)
- Branch `feat/sm86-bronze-dial-step0-calibration` into `main`
- Verified head `04554ebf881ae5d7b921c0c43984f32377ae9b93`
- Package `studies/sm86-copy-calibration/` with 60 files and 2,215,919 bytes
- `sha256sum -c SHA256SUMS` passed 59/59 payload files in the committed archive
- R4 stdout SHA-256 in all three modes `2b8d7026995a930baa62f365741b94f58e5b21461310311d5d96b46c4a6715dc`
- `apros --dupes` passed with 0 violations and 0 duplicates. Live PR title and body matched.
- Staged hygiene passed with 0 host identifiers, internal IDs, secret matches, binaries or bare asserts.
- C++ accepted 1,554 schedules. Disassembly matched all 1,402 study and 182 isolation kernels.
- GitHub code scanning default setup reported `configured`. The isolated clone was removed.
- GPU runs 0. Claude calls 0.

PCIe passed with 186 held-out probes, a 1.757× median dual-stream speedup and 0/372 reversals.
Step 0 and Step 0B async copy failed. Step 0B had 6.90% median error and 1/404 reversals.
The static schedule won 294/294 cells. Automated planner deployment stays gated.
