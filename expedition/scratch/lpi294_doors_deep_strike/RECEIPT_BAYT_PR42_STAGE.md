# Receipt: Bayt Follow-On PR Stage

Branch: `feat/historical-doors-bench-excavation-peel` (from `origin/main`)
Commit: `32fb87e4513d8b0987d3845c900416bf90750aa1`
Worktree: `wt_bayt_lpi294` (local only, NOT pushed)

## Files (14 total, 615,737 bytes)

| File | Bytes |
|---|---|
| `README.md` | 4,807 |
| `MANUSCRIPT_EXCAVATION_REPORT.md` | 52,495 |
| `SIX_DOORS_STRUCTURAL_WHY_PEEL.md` | 23,548 |
| `verify_6doors_why_peel.py` | 20,744 |
| `ALGEBRAIC_OBJECTS_PURE_MATH.json` | 13,458 |
| `ALG_SIEVE_RESULTS.json` | 133,520 |
| `MATCHER_RESULTS_FULL_59x18.json` | 42,504 |
| `MERGED_ALGEBRAIC_OBJECTS.json` | 22,689 |
| `MERGED_SIEVE_RESULTS_TIER3.json` | 241,462 |
| `NEW_MANUSCRIPT_CANDIDATES.json` | 9,369 |
| `madhava_cpp/MADHAVA_RESOLVENT_BENCH_REPORT.md` | 33,405 |
| `madhava_cpp/madhava_resolvent_bench.cpp` | 12,073 |
| `madhava_cpp/verify_madhava_bench.py` | 6,686 |
| `madhava_cpp/bench_results.json` | 81,041 |

## Verification Results

- C++20 compile (`g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic`): exit 0
- C++ `--self-test`: PASS (216/216 spectral <1e-12), binary removed
- `verify_madhava_bench.py` 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, identical stdout
- `verify_6doors_why_peel.py` 3-mode R4: all exit 0, identical stdout
- Tamper tests: both verifiers reject all corrupted inputs (exit 0)
- `audit_hygiene.py` on all 14 files: ok=True on EVERY file, exit 0
- `git status`: clean (zero binaries, zero `__pycache__`, zero stray files)
