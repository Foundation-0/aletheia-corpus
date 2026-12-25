# CrystalSpinor L6 PR receipt

- PR https://github.com/Moissanite-Labs/weft/pull/549
- Commit `57978b93629d2255a0cfcf7e80f2963487ecab19` at the live PR head.
- Original commit `85a1554`: one completed isolated-mode CPU run measured `max_future_grad == 0.0`. Stdout SHA-256 `48db9defe43cc88a9e1e09e83ab17bab0dfbe19ec90c822c3fcb9a9f817d6b4e`.
- Branch `feat/crystalspinor-l6-split-n1`
- `SHA256SUMS` passed 12/12.
- Three sequential CPU-only `-I` runs (`-B`, `-O -B`, `-B -W error`) produced byte-identical stdout.
- Stdout SHA-256 for all three runs `41be147f2c84923d807d02e718a98d46c5f2f09d85da36e920913c6786948c06`
- `max_future_grad_nz == 0` over 23 weighted backward passes. Exact checks 6/6. Mutants killed 6/6.
- `apros --dupes` exited 0 with 0 failures and 0 warnings before and after posting. Checked the local and remote README and the draft and live PR body.
- `WEIGHTS=0`, `PYCACHE=0`, `HOME_LEAKS=0`.
