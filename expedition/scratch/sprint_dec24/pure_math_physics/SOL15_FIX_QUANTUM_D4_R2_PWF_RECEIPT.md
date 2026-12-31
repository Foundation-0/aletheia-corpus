# SOL-15 audit closure

- **P1-1** `independent_oracle.py` uses a multiplicative binomial calculation, a grouped dual field specification, indexed Givens projector tests and an exact fiber threshold. The verifiers have no identical function bodies or cross-imports. `README.md` describes the separate implementations.

- **P1-2** `mutate_records.py` reduces the altered length-19 gap and requires a numerical mismatch from each verifier. Both killed 60 of 60 mutants and rejected all 12 boundary probes. All 10 exception controls registered as crashes, with zero unexpected crashes and `crash_as_kill=0`.

- **P2-1** Both verifiers distinguish unavailable endpoint gaps from numerical values and require exact $G\le0$ before flooring. Both reject an unavailable gap and a positive gap whose floor is zero.

- **P2-2** The primary module docstring, `moment_construct` and `prove_moment` identify $D=4$ as the fourth-moment norm bound for the distance-two refinement.

- **P2-3** `MANUSCRIPT.md` and `README.md` state the spectral LP constraint $x_1=\cdots=x_5=0$.

- **P2-4** `README.md` specifies Python 3.9 or newer.

- `run_r4.py --write` and all three `--check` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exited 0 on Python 3.14.8. The checks had identical stdout, empty stderr and zero file, mtime or SHA changes. Shared stdout SHA256 `ad517480c0369488d841f548c9e064fda1aef2c9cf63e4cdfb255db82174f9ad`.

- The `0444` file and `0555` directory copy passed `--check` with the same stdout, empty stderr and zero changes. The temporary copy was removed.

- `SHA256SUMS.txt` verified all 17 entries and covered every file except itself. Both bundle Markdown files passed strict apros with 0 failures and 0 warnings. `PYCACHE=0`.
