# VERDICT: READY_FOR_DELTA_AUDIT

R4 exit codes are in order `-I -B`, `-I -O -B`, `-I -B -W error`.

| Gate | Verification | Result |
| --- | --- | --- |
| 1 | Bundled `search/curve_factor.py` with both README search bounds | `0/0/0`. Identical stdout and zero hits for `9≤A≤10000, 9≤m≤20` and `A=8, 9≤m≤10000000`, for every `k≥A`. |
| 1 | Relative links and source hygiene | All local README links resolve inside the deliverable. Zero `../` references. The curve checker has zero host paths or internal IDs. |
| 4 | `krawtchouk_oracle.py` | `0/0/0`. 14 certificates, 18,928 cross-checks, 1,673,711 box triples, zero box zeros. |
| 4 | `root_search.py` self-test and both grids | `0/0/0` each. Endpoint roots `[0, 13]`. The grids covered 95,744 and 49,992 pairs and found zero roots. |
| 4 | `thue_seven.py`, GP absent from PATH | Default `0/0/0` with `WITNESS_OK` and `PARI_GP_UNAVAILABLE`. `--require-gp` `1/1/1` with a clean notice. |
| 4 | `thue_seven.py`, PARI/GP 2.19.1 available | Automatic PATH discovery and `--require-gp --gp` each `0/0/0`. Full external replay returned exactly `(2,47,21)` and `(3,14,5)`. |
| 4 | Python syntax audit | Zero bare asserts across all four search scripts. |
| 5 | Prior art and formal statement | Verified MathOverflow 515696, Habsieger and Stanton (1993), Krasikov and Litsyn (1996), and the Formal Conjectures pull request #12691. The README cites all four. |
| 6 | README and comment, `verify_apros_gate.py --dupes --strict` | Each exited 0 with 0 failures and 0 warnings. Both have zero em dashes, host paths or internal IDs. |
| 7 | `sha256sum -c --strict SHA256SUMS` | Exit 0, all 21 sorted entries OK. Full file coverage excluding the manifest. Zero `.lake`, `__pycache__` or symlinks. |
| 7 | Lean hash comparison | `LEAN_UNCHANGED=true` for all 13 `.lean` files. |

- GP was absent from the original PATH and available at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/work/.pari-tmp/usr/bin/gp-2.19`. The replay used the bundled `work/.pari-tmp/usr/lib` via `LD_LIBRARY_PATH`.
- The curve replay used Python 3.12.16 with SymPy 1.14.0. Its optional GP branch also passed `0/0/0` with identical stdout.
- `SHA256SUMS` SHA-256 is `149f90964929405c5084780d7b8051c5500aab840b1d8214a7037aff729c83cd`.
- [FORMAL_CONJECTURES_12691_COMMENT.md]([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/FORMAL_CONJECTURES_12691_COMMENT.md) is 22 lines. Apros exited 0 with 0 failures and 0 warnings. The draft links the math0 studies directory and gives `studies/krawtchouk-zero` as the planned path.
