# CrystalSpinor L6 PR receipt

- PR https://github.com/Moissanite-Labs/weft/pull/549
- Branch `feat/crystalspinor-l6-split-n1`
- Commit `57978b93629d2255a0cfcf7e80f2963487ecab19` verified at the live PR head.
- `sha256sum -c SHA256SUMS` passed for all 12 files.
- CPU-only runs exited 0 in 4.802 s (`-I -B`), 6.964 s (`-I -O -B`) and 4.859 s (`-I -B -W error`).
- Identical stdout SHA-256 for all three runs: `41be147f2c84923d807d02e718a98d46c5f2f09d85da36e920913c6786948c06`.
- The 23 weighted backward passes gave `max_future_grad_nz == 0`. Six suffix cutoffs gave `future_flip == 0.0`. Channel A stayed bit-exact under the Channel B precession shift, and Channel B responded.
- Exact rational checks passed 6/6. The separate CPU mutant run rejected 6/6 in 4.446 s.
- `apros --dupes` exited 0 with 0 failures and 0 warnings on README before and after posting, the PR draft before posting, and the live PR body after posting.
- `WEIGHTS=0` `PYCACHE=0` `HOME_LEAKS=0`
