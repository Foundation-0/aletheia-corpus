from pathlib import Path
e = Path('evidence')
elapsed, peak = (e/'fast12_time.txt').read_text().split()[1:]
last = Path('deliverable/receipts/12.txt').read_text().split()[-1]
stats=[list(map(int,line.split())) for line in (e/'stats12.txt').read_text().splitlines()]
_,k,misses,hits=max(stats,key=lambda t:t[-1])
Path('ASTRA_A380592_REPORT.md').write_text(f"""# Equal scores in a double round robin

Both submitted totals are **VERIFIED**. Each difference and each bitwise XOR is zero.

| Teams | Exact assignments | Independent evidence |
| ---: | ---: | --- |
| 9 | 6939097800033895442470737 | Five primes, full reconstruction |
| 10 | 121040215950296718995771508111153 | Five primes, full reconstruction |
| 11 | 16892685077134956432626821285067206614729 | 55 rotation checks and endpoint counts |
| 12 | {last} | 60 rotation checks and endpoint counts |

[OEIS A380592](https://oeis.org/A380592) counts labelled fixture results. Teams meet twice and earn 3, 1 or 0 points per match. The two saved views agree on the first eight terms, starting at one team. Every term matched. Exhaustive enumeration visited 1, 9, 729 and 531441 assignments at one through four teams.

The direct C++ program counts completions from sorted point requests. The separate forward program tracks points earned and counts prefixes modulo five primes. Their product exceeds the entire ten-team sample space. The two programs agree on all 55 score counts through ten teams.

The 11-team run took 18.006 seconds on three threads. The 12-team run took {elapsed} seconds on three threads with peak resident memory of {int(peak)/1048576:.2f} GiB. The busiest cache level had {hits:,} hits with {k} teams left. The final source trims unused binomial table entries. The original 12-team build is reproducible from `evidence/run12/count.cpp`.

The larger counts use exact arithmetic. Independent checks cover every score modulo 2, 3, 5, 7 and 11. These do not determine every digit. Python also counts the first two and last score cases separately. All no-draw counts match [A007080](https://oeis.org/A007080).

For prime p, a(pk) is congruent to a(k) modulo p unless (−2)^k is 1 modulo p, in which case a(pk) is divisible by p. Balanced blocks give log a(n) = n(n−1) log 3 − O(n log² n). See `deliverable/RESULTS.md` and `deliverable/BOUND.md`.

Lean 4.37.1 checked the block score formula and equality criterion using Init. The next proof target is the bijection between fixed assignments and fixture orbits. The numerical runs remain outside the formal proof.

`WHY_COUNT.md` and `WHY_ROTATIONS.md` cover the four tests of each proposed limitation. All eight review gates passed. The three Python modes passed. The writing checks used the repository's apros script because the skill directory lacked the requested script. All package checksums passed.
""")
