# PR Receipt: Poseidon2 + PQC AVX-512 kernels to Moissanite-Labs/kernels

## PR Details

- **URL**: https://github.com/Moissanite-Labs/kernels/pull/89
- **Branch**: `feat/poseidon2-pqc-delayed-avx512`
- **Base**: `main`
- **Commit SHA**: `cd3fbc4efd134a846a1561bbdfe73c18ff90b3a0`
- **Files changed**: 40 (all under `studies/poseidon2-pqc-avx512/`)

## Verification Results (run inside final staged clone before commit)

| Check | Result |
|---|---|
| `make all` (CUDA_VISIBLE_DEVICES="") | Exit 0 |
| `./run_r4.sh` (3-mode Python parity) | Exit 0, byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B audit.py libposeidon2_pqc.so` | Exit 0, output matches `benchmarks/assembly.csv` |
| `python3 -I -B loop_counts.py` | Exit 0, output matches `benchmarks/loops.csv` |
| `./sanitize.sh` (UBSan differential + residue sweep) | Exit 0, "UBSan PASS on full differential suite and rounding sweep" |
| `make clean` | Exit 0, all `.o`, `.so`, binary, generated include removed |
| `sha256sum -c SHA256SUMS` | Exit 0, 39/39 files OK |
| `git grep -iE 'door.?52\|LPI-\|SOP-\|CS-[0-9]\|Track S\|KG-\|[REDACTED_SECRET:unix_home_path]\|codex\|astra\|claude\|opus\|gemini\|mistral\|vibe'` | Zero matches (exit 1) |

## Apros Gate Results

All files passed with 0 failures and 0 warnings using `verify_apros_gate.py --dupes --strict`:

| File | Result |
|---|---|
| PR title (local) | PASS, 0 failures, 0 warnings |
| PR body (local) | PASS, 0 failures, 0 warnings |
| `studies/poseidon2-pqc-avx512/README.md` | PASS, 0 failures, 0 warnings |
| `studies/poseidon2-pqc-avx512/REPORT.md` | PASS, 0 failures, 0 warnings |
| `studies/poseidon2-pqc-avx512/STAGING.md` | PASS, 0 failures, 0 warnings |
| Live PR title (re-fetched) | PASS, 0 failures, 0 warnings |
| Live PR body (re-fetched) | PASS, 0 failures, 0 warnings |

## Renames and Scrubs Applied

- `DOOR52_POSEIDON2_PQC_AVX512_REPORT.md` -> `REPORT.md`
- `verify_door52_exact.py` -> `verify_exact.py`
- `libdoor52.so` -> `libposeidon2_pqc.so`
- `door52` (binary) -> `poseidon2_pqc_bench`
- `DOOR52_CPU` -> `PQC_BENCH_CPU`
- Header guards: `DOOR52_*_H` -> `POSEIDON2_PQC_*_H`
- All `door52`/`Door 52`/`DOOR52`/`Door 36` references scrubbed from source, scripts, headers, and prose
- R4.txt hash updated in REPORT.md to reflect scrubbed verifier output
- Driver SHA-256 updated in REPORT.md and `benchmarks/host.json` to reflect renamed binary
- Long paragraphs in REPORT.md and STAGING.md split at sentence boundaries to satisfy A8 paragraph-length gate

## Preserved Data

- All benchmark CSVs (`raw.csv`, `metrics.csv`, `ratios.csv`, `assembly.csv`, `loops.csv`) preserved byte-for-byte
- `benchmarks/host.json` preserved with updated filename keys and binary hash
- All wins and falsified regressions documented in README.md and REPORT.md

## Staging Cleanup

Staging clone at `$HOME/.cache/pr_stage/kernels-poseidon2-pqc/` deleted after live PR verification.