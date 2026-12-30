# Exact rectangular matrix products

Open [the report](DOOR35_FMM_RECORDS_Q_REPORT.md) for the construction, scope, prior art and receipts. The primary files are [1,143 products over ℚ](schemes/9x13x16_r1143.json.gz) and [1,164 ternary products](schemes/9x13x16_r1164.json.gz).

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python -I -B verify_door35_fmm.py
python -I -B verify_closure.py
python -I -B verify_circuits.py
```

Use `./run_r4.sh` for the three verification modes and `./replay.sh` to regenerate the offline results. The latter uses g++ with OpenMP. The [field ledger](results/bounds.csv) has the 32 improved shapes. [Statistics](results/statistics.csv) identify 43 improving files and one superseded control. The [schedule generator](circuits.py) includes an exact integer evaluator. See [source credits](SOURCES.md) before redistribution.
