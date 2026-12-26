FINISH PASS for Track 1A `(s=3, p=3109)` 5-Lens Neighbor Excavation in CWD `$HOME/Projects/expedition/scratch/track1a_p3109_neighbors`.

`verify_p3109_neighbors.py` (13,478 B) is ALREADY partially written in CWD (it already has Lens 1 including the discovery `Q(m) = 2256*m^2 + 2131*m (mod 3109)`!).
Complete the remaining functions + `main()` in `verify_p3109_neighbors.py` cleanly (ZERO bare `assert`s, ZERO host paths):
1. Finish Lens 1 (`P^{(2)}_{3,3109}(m)` AND `(4, 7)` depth `r=1` mod `7^4` + depth `r=2` mod `7^6`!).
2. Lens 2 (mod-p relation/independence of `B_1(3,p)` and `B_1(4,p)` vs Fermat quotients `q_p(2), q_p(3), q_p(5)` & harmonic sums `H_{floor(p/2)}, H_{floor(p/3)}, H_{floor(p/4)}, H_{floor(p/6)}` across `5 <= p <= 400`, plus exact arithmetic invariants of `p=3109`: `3109 mod 12`, `3109 = a^2 + 3*b^2`, `q_3109(2)`, `q_3109(3)`, `H_{1036} mod 3109`, `B_{3106} mod 3109` if fast, AND check if `2256` / `2131` mod 3109 relate to `B_1(3, 3109)/3109 = 1224`!! Wait: notice `2256 * 2 = 4512 ≡ 1403`, `2131 + 2256 = 4387 ≡ 1278` — check `Q(m)` in rising-factorial basis `c_1 * m + c_2 * m*(m+1)/2`!! Check `m*(m+1)/2`: `2256 * 2 = 1403 (mod 3109)`, and `2131 - 2256 = -125 ≡ 2984 (mod 3109)` — check exact carry-binomial depth-2 formula for `Q(m)`!!).
3. Lens 3 (fast $O(p)$ Montgomery-inversion hunt of ALL primes `15,000 < p <= 40,000` for `B_1(3,p) ≡ 0 (mod p)` and `B_1(4,p) ≡ 0 (mod p)` — verify fast formula matches direct formula on `5 <= p <= 200` and hits `(4,7)` & `(3,3109)` on `<=15,000`; test any new hit mod `p^3`!).
4. Lens 4 (hunt `s = 5, 6, 7, 8`, primes `5 <= p <= 5,000` for top-bucket degree drops `B_{vmax}(s,p) ≡ 0 (mod p)` and full multi-bucket collapses `all B_v ≡ 0 (mod p)`!).
5. Lens 5 (exact reflection identity relating `B_v(p-s, p)` and `B_v(s, p)` / `P_{p-s,p}(m)` vs `P_{s,p}(m)` across `5 <= p <= 61`!).

Run `verify_p3109_neighbors.py` under all three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`), write `P3109_NEIGHBORS_CERT.json`, `P3109_NEIGHBORS_SUMMARY.md` (`<= 60` lines), and `./track1a_p3109_neighbors_receipt.txt` (`<= 28` lines, ZERO host paths, with `CHECKS_PASSED=.../...`, `CERT_SHA256=...`, `VERDICT=PASS`).
