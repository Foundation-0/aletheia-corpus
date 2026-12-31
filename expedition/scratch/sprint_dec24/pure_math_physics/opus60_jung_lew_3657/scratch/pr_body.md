This PR adds `studies/jung-lew-3657/`, an exact-arithmetic study of the Jung-Lew question on generic $d$-rigidity of complete multipartite graphs $K_{n_1,\dots,n_k}$ ([issue 3657](https://github.com/1337isnot1337/solved-conjectures/issues/3657) on solved-conjectures).

## Results

- Complete classification for every $2\le d\le 8$, every $k$ and all part sizes: after coning away singleton parts, rigidity is decided by the Maxwell count, every pair condition, and one exception.

- All $91{,}977$ window tuples are decided by exact certificates: $91{,}648$ rigid, $329$ flexible. The unique reduced exception is $K_{10,6,4}$ at $d=8$ (exact rational rank $123$ against the target $124$).

- Dimension 9: the reduced window has exactly four exceptions, $K_{12,6,5}$, $K_{13,6,5}$, $K_{14,7,4}$, $K_{15,7,4}$, plus the inherited singleton example $K_{10,6,4,1}$ (rank $143$ against $144$).

- Dimensions 10 to 12: $K_{15,7,5}$, $K_{13,7,7}$, $K_{21,8,6}$ and $K_{15,6,6,2}$ pass Maxwell and every pair condition yet are flexible.

- Dimension 13: $K_{17,7,4,4}$ passes every pair condition, has no overlap obstruction and is not Maxwell-tight, yet its exact rank is $324$ against $325$; pairwise, overlap and tight-split conditions are jointly insufficient.

- The general criterion for $d\ge10$ is left unresolved.

## Verification

- `verify_jung_lew_3657.py`: 1348 checks, 0 failures; classification-table digest `29d85b31...03703`.

- `independent_recheck.py` (zero shared code with the verifier): 3803 checks, 0 problems, 76 primal witnesses.

- `verify_extensions.py`: 74 checks, 0 failures; exact rational ranks for the four $d=9$ exceptions, the inherited examples and $K_{17,7,4,4}$, each confirmed modulo two primes.

- `mutate_jung_lew_3657.py`: 30/30 mutants killed, 0 survivors, 0 crashes.

- 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): 12/12 runs exit 0, empty stderr, byte-identical stdout; receipt in `R4_PARITY.json`. `sha256sum -c SHA256SUMS.txt` returns 0. Zero bare asserts and zero float literals across all shipped scripts (AST scan).

- `python3 -I -B verify_jung_lew_3657.py --dmax 2` exits 0.

## Attribution

The split-stress mechanism is credited to Bolker-Roth Theorem 1, with the Sun-Ye Proposition 5.3 row count (45 columns vs 44 rows for $K_{10,6,4}$). Provisional credit is kept only for the multipartite formulations, the exception lists, the classifications and the $d=13$ obstruction. The Whiteley 1984 and Raymond 1984 full texts were not checked locally. Details in `REPORT.md`.

Posted via an automated research workflow on behalf of ahrazzle.
