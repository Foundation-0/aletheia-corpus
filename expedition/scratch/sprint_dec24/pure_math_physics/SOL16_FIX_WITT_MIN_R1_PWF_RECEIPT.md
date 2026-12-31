# Witt carry audit receipt

- P1-1 `mutate_witt_minimality.py` and `run_r4.py` enforce the registered 36-ID inventory, 36 clean kills per verifier and 12 crash controls. Failures, crashes, survivors, untested runs and `crash_as_kill` are zero. The degree-only mutant changes marker construction.

- P1-2 Default and `--check` verify sealed files in place and compare fingerprints. `--probe` and resealing exercise every refusal on writable temporary copies.
- P1-3 `independent_checks.py` uses inverse-transpose cofactors for dual bases, direct character sums by orbit for masses and characteristic coefficients for projector signs and ranks.

- P2-1 `MANUSCRIPT.md` restores `$E(Q)\in\mathcal D_L$` and `$E(Q)\in\mathcal W_L$`.
- P2-2 The divided pairing fixes the integer lift of $x$ and allows changes to the two kernel lifts. The lifted kernel bases extend to ambient bases over $\mathbb Z/4$.

- P2-3 `run_r4.py` rejects direct and dangling root symlinks before resolution. Inventory entries are checked with `lstat`. Relative roots and symlinked ancestors passed.
- P2-4 The manuscript credits Lovitz and Petrov's splitting theorem. Both documents define Outcome II locally and give the scope of the zero-variance obstruction to a 75-label extension.

- `--write --force`, `--write` and `--probe` passed. `SHA256SUMS.txt` verified all 8 files in its inventory, which excludes the manifest itself.
- `-I -B`, `-I -O -B` and `-I -B -W error` each exited 0 with empty stderr and identical stdout. SHA256 `cd841ed96a9aed0a3bd83e83f2378d573bf6192d2ee6631b734d721cb1a6a6b6`.

- File inventory, modification times and content hashes stayed fixed. The `0444`/`0555` temp copy passed with filesystem writes blocked and was removed.
- apros reported 0 failures and 0 warnings. `PYCACHE=0`.
