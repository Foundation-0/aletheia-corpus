# Bond and site percolation verification · 2026-12-11
[Foundation-0/percolation-bond-site-duality-certs](https://github.com/Foundation-0/percolation-bond-site-duality-certs) · public · Apache-2.0
Remote main `a79e7ad7188c3a023811cb14aaecee955cd07575` matched local HEAD and anonymous HTTPS clone.
SHA256SUMS digest `ce03a59a14bcaba069ab17bdc6b5550130eab27249b554fbbac6c7620213f6e6` · 19 files checked · 205 records in four JSONL files.
Fresh public clone PASS · make check · OMP_NUM_THREADS=1 · 19.27 s · peak RSS 185,220 KiB · clean tree · clone removed.
Strict C11 PASS · -Wall -Wextra -Werror -Wpedantic · ASan + UBSan PASS · output matched optimised build.
Python PASS · python3 -I -B · python3 -I -O -B · python3 -I -B -W error · generator and independent reader.
aletheia audit-check PASS · 20 files · 2/2 scripts · WEIGHTS=0 · leaks, host paths, bare assertions, caches and safety findings all zero.
Square bonds 1, 5, 13, 25 · 33,562,658 configurations · 419,483,729 edge flips · zero XOR, duality or Russo failures.
Crossing probabilities at half all 1/2 · slopes 1, 13/8, 4541/2048, 11600549/4194304.
Triangular sites 66,066 colourings · seven graphs · 20,912 bond/site states · 2,938,194 ordered splits.
FKG 140/140 · BK 140/140 · strict bond > site 28/28 · zero coefficient violations.
Star–triangle 5 labelled partitions · two complementary Sturm intervals of width 2^-56 · 5 tree thresholds.
Independent native histograms 28/28 · int64 duality 1,840 · FKG and BK 984 each · scalar, AVX2 and AVX-512F differing bits 0.
Faults rejected per run · Python 895/895 (26 generator + 869 reader) · C 156/156.
Clone benchmark medians over five runs of 4,096 batches, relative to scalar CPU time on this host.
Planar 0.069015 s scalar · AVX2 3.24× · AVX-512F 6.00×.
Bernstein 0.033842 s scalar · AVX2 1.85× · AVX-512F 2.22×.
Infinite planar thresholds use cited theorems. The supercritical tree extinction root can be irrational.
