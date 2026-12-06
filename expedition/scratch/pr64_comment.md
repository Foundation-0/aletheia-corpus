The negative-control outcome and fail-closed `BLOCKED` stop gate look clean, and `bench_delta.json` / `run_G1.json` carry no host paths.

Before this stays open or gets merged as a negative-control record, two lines in `evidence/2026-11-20-iii20-c8-guides/LEDGER.md` (lines 16 and 60) log an absolute local workstation path on the `engine=...` stdout line. Redacting both lines to `engine=<repo>/cpp/build/soko_engine` and formatting `exe` relative to `REPO_ROOT` in `evidence/2026-11-20-iii20-c8-guides/run_c8.py` line 204 keeps reruns from re-introducing a local path into the ledger.
