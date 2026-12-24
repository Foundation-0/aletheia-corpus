# Bravais and reciprocal lattice verification — 2026-12-11

[Public repository](https://github.com/aska-physical/crystallography-bravais-reciprocal-certs) • Apache-2.0 • clean main
Remote commit `c028eb8bc677c5dbb49f183dea9967945dbfc91d` matches local HEAD and anonymous checkout.
Local and fresh public clone `make check` PASS with OMP_NUM_THREADS=1. Temporary clone removed.
Clone elapsed 8.703 s. Peak child RSS 146,520 KiB. Sampled tree peak 154,108 KiB.
Python PASS in all three modes `-I -B`, `-I -O -B`, `-I -B -W error`. Identical regeneration and SHA256SUMS.
7 JSONL files, 1,209 rows. 9 cells, 3 shell tables, 448 structure factors, 10 rotations, 5 basis changes, 3 leaks, 731 native cases.
Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F gave 0 differing bits on 274,625 grid, 1,224 boundary and 731 external rows.
Python rejected 25,336 field and 50 bundle corruptions. C detected 1,536 bit flips and rejected 67 malformed or false records.
Source mutants killed 8/8 Python and 9/9 C.
`aletheia audit-check` PASS. Extended safety and host hygiene PASS. WEIGHTS=0. No bare asserts, caches, warnings, host paths, secrets or internal identifiers.

Public clone warm medians over 9 samples of 4,096 × 1,024 rows. Speedups relative to scalar.
| Kernel | Scalar ns/row | AVX2 ns/row (speedup) | AVX-512F ns/row (speedup) |
| --- | ---: | ---: | ---: |
| Bragg | 1.719 | 0.891 (1.93×) | 0.601 (2.86×) |
| Reciprocal metric | 2.675 | 0.682 (3.92×) | 0.586 (4.56×) |
| Determinant | 2.072 | 0.810 (2.56×) | 0.523 (3.96×) |

Equal scatterers cancel NaCl (111) and zincblende (200). Zincblende (111) gives 16(f_A² + f_B²).
Diamond (200) follows from a glide. The (222) zero assumes identical point scatterers.
FCC attains the Bravais bound. HCP matches it with a two-site motif.
