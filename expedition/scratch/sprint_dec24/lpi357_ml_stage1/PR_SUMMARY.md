# Packed Inkling CPU study

Local DCO commit `ab46b4d0db8623e15b4f288eda1d421c188408c2`. The worktree is clean.

## Changed files

- `.github/workflows/verify-inkling-cpu-packed-w4.yml`
- `studies/inkling-cpu-packed-w4/README.md`
- `studies/inkling-cpu-packed-w4/cpu/inkling_w4_kernel.c`
- `studies/inkling-cpu-packed-w4/cpu/o5_wy_crossover.c`
- `studies/inkling-cpu-packed-w4/verify_kernels.py`

## Verification

- `-I -B` SHA-256 `27a26cc2d0a8b43238136c89515b2a393c9f557fc7e8607c218bef750fa67d58`
- `-I -O -B` SHA-256 `27a26cc2d0a8b43238136c89515b2a393c9f557fc7e8607c218bef750fa67d58`
- `-I -B -W error` SHA-256 `27a26cc2d0a8b43238136c89515b2a393c9f557fc7e8607c218bef750fa67d58`
- R4 JSON matched byte for byte with empty stderr in all three modes. The CI NumPy pin and UBSan passed.
- `verify_apros_gate.py --dupes` reported 0 failures and 0 warnings across the README and PR body.
- Replayed 37 CPU test and hygiene steps from 14 workflow files locally with Python 3.12.
- The staged files contained zero bare asserts, host paths, secret matches or binary artefacts.
- The cached eight-thread replay measured 1.914 ms NVFP4 and 3.788 ms MXFP8 with a maximum error of 6.10e-5.
