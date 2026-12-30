# Prior-art survey: upper bounds for small codes (live check, 2026-12-30)

All online tables were downloaded on 2026-12-30 and parsed by machine. For reproducibility, the SHA-256 of each snapshot is recorded below.
**DOI policy:** a DOI is quoted only where the survey actually saw it. Otherwise the journal reference and/or arXiv identifier is given, and the DOI is marked *not verified here*. No identifier in this file was reconstructed from memory.

## 1. Online tables consulted

| table | URL | snapshot SHA-256 | what it records |
|---|---|---|---|
| constant-weight codes A(n,d,w) | `https://www.win.tue.nl/~aeb/codes/Andw.html` | `cef981d8ded2d2444e625c9f0a1cbc010db4782a8d43f75e1d7debe6ba07cd55` | lower bounds up to n = 64+; upper bounds for d = 6..18 (none for d = 4) |
| binary codes A(n,d), n <= 28 | `https://www.win.tue.nl/~aeb/codes/binary-1.html` | `21dda8ab39fc20d696c77e1aa1c1cef94a7f1f6c4d45edd779c2d902404c678c` | full table, references to 2026-12 |
| ternary codes A_3(n,d), n <= 16 | `https://www.win.tue.nl/~aeb/codes/ternary-1.html` | `4a31b71f3e4c784fc735d736cdeab5e43c033e1bd3d23082a9c15082642b61d5` | full table, references to 2026-12 |
| quaternary codes A_4(n,d), n <= 12 | `https://www.win.tue.nl/~aeb/codes/quaternary-1.html` | `0f458d588012e0e3ff7df3ac1d65d1620fdc2fdbd3b9bd5fcf56140334fa80b4` | full table |
| 5-ary codes A_5(n,d), n <= 11 | `https://www.win.tue.nl/~aeb/codes/5ary-1.html` | `36c35b0e601cbe3b8bff58178cae511001c64f2df7647c5ca5e811e61e9d3e4e` | full table |
| constant-weight upper bounds (older) | `https://webfiles.portal.chalmers.se/s2/research/kit/bounds/cw.html` | (seen in search, not parsed) | AVZ-era table, superseded by Brouwer's page |

Parsed constant-weight table: 1373 cells, of which 566 are open intervals (L < U). The provenance marks on the upper ends of the open cells are:
unmarked (AVZ for n <= 28, Johnson bound for n > 28) 411, `Po` 70, `KKT` 20, `S` 18, `KT` 15, `L` (Delsarte LP) 15, `Cha` 7, `MEL` 4, `Ö` 3, `Mo` 2, `Rod` 1.
Seven cells (A(29,6,w), w = 8..14) list no upper bound at all.

## 2. Papers whose upper bounds appear in the tables (checked)

### Constant-weight codes A(n,d,w)
* **AVZ**: E. Agrell, A. Vardy, K. Zeger, *Upper bounds for constant-weight codes*, IEEE Trans. Inform. Theory 46 (2000) 2373–2395 (DOI not verified here). Source of the unmarked n <= 28 upper bounds.
* **S**: A. Schrijver, *New code upper bounds from the Terwilliger algebra and semidefinite programming*, IEEE Trans. Inform. Theory 51 (2005) 2859–2866. Author PDF `homepages.cwi.nl/~lex/files/codes.pdf`, SHA-256 `5cfb62f3…12f8a`, read in full. Its Table II lists the constant-weight improvements, for example A(22,6,10) <= 4415, A(26,6,12) <= 50169, A(28,8,10) <= 7016. It has **no entry for (27,6,w) or (28,6,w)**.
* **KKT**: B.G. Kang, H.K. Kim, P.T. Toan, *Improved linear programming bounds on sizes of constant-weight codes*, arXiv:1108.5104v1 (Aug 2011), PDF SHA-256 `d4ae1c4b…a043`, read. Theorem 22 includes A(27,6,11) <= 66078 (previously 66079), A(28,6,11) <= 104230 (previously 104231), A(27,6,12) <= 84573, A(28,6,13) <= 164219, A(28,6,14) <= 169739.
* **KT**: H.K. Kim, P.T. Toan, *Improved semidefinite programming bound on sizes of codes*, arXiv:1212.3467v1 (Dec 2012), PDF SHA-256 `1121bbfe…2169`, read. Its Table II adds linear constraints to Schrijver's SDP (23 constant-weight improvements, e.g. A(27,8,11) <= 7754, A(28,10,11) <= 1351).
* **Po**: S. Polak, *Semidefinite programming bounds for constant weight codes*, arXiv:1703.05171, later IEEE Trans. Inform. Theory (2019) (DOI not verified here). PDF SHA-256 `0f0e0cde…2465`, read.
  * Table 2 gives the 4-point bounds A4/B4, together with floor(A3) and the Delsarte LP for comparison: A(17,6,7) 206 [A3 228, LP 249]; A(25,8,8) 850 [A3 926, LP 948]; A(22,8,10) = 616; A(22,8,11) = 672.
  * Table 3 covers 29 <= n <= 32, d >= 10.
* **MEL**: B. Mounits, T. Etzion, S. Litsyn, *New upper bounds on A(n,d)*, arXiv:cs/0508107 (2005).
* **Mo**: B. Mounits, T. Etzion, S. Litsyn, Adv. Math. Commun. 1 (2007) 173–195.
* **Ö**: P.R.J. Östergård, *Classification of binary constant weight codes*, IEEE Trans. Inform. Theory 56 (2010) 3779–3785.
* **Cha**: J. Chang, *A new upper bound for A(19,6,8)*, arXiv:2611.00173 (Nov 2026; gives 673), plus later e-mail to the table maintainer (2026-11-05/10) with A(18,6,6) <= 183, A(18,6,7) <= 309, A(19,6,7) <= 460, A(19,6,8) <= 667. The table records these marks.
* **Rod**: S. Rodriguez, e-mail 2026-11-05 (A(32,10,7) <= 124).
* For n > 28, the table states that unmarked upper bounds come from the (two-part) Johnson bound. `L` marks Delsarte LP values.

### Binary codes A(n,d) (n <= 28)
The upper bounds trace to the following sources:
* Best–Brouwer–MacWilliams–Odlyzko–Sloane, IEEE TIT 24 (1978).
* Agrell–Vardy–Zeger, IEEE TIT 47 (2001) 3004–3006.
* Mounits–Etzion–Litsyn, IEEE TIT 48 (2002) 880–886 and AMC 1 (2007).
* Schrijver 2005 (above).
* M. Laurent, Math. Program. B 109 (2007) 239–261.
* W. Haas, Electron. J. Combin. 15 (2008) R55.
* D.C. Gijswijt, H.D. Mittelmann, A. Schrijver, *Semidefinite code bounds based on quadruple distances*, IEEE TIT 58 (2012) 2697–2705. Source of most current d >= 6 records.
* Kim–Toan arXiv:1212.3467.
* P.R.J. Östergård, Des. Codes Cryptogr. 87 (2019) 341–347 (A(18,8) = 64, A(19,8) = 128).
* P.-C. Tseng, C.-Y. Lai, W.-H. Yu, *Semidefinite programming bounds for binary codes from a split Terwilliger algebra*, Des. Codes Cryptogr. 91 (2023) 3241–3262 (A(18,4) <= 6551).

All 2026 entries on the page are **lower** bounds.

Selected open gaps (L–U), all with U from the 4-point SDP or older:
* d=4: A(17,4) 3072–3276; A(18,4) 6144–6551; A(19,4) 12288–13102; A(20,4) 24576–26168.
* d=6: A(17,6) 260–340; A(18,6) 512–673; A(19,6) 1024–1237.
* d=10: A(21,10) 42–47; A(22,10) 64–84; A(23,10) 96–150.
* d=12: A(25,12) 52–55; A(26,12) 65–96.

### Ternary / quaternary / 5-ary
* D. Gijswijt, A. Schrijver, H. Tanaka, *New upper bounds for nonbinary codes based on the Terwilliger algebra and semidefinite programming*, J. Combin. Theory Ser. A 113 (2006) 1719–1731 (GST). Ternary records include A_3(13,8) <= 95, A_3(14,9) <= 62, A_3(16,10) <= 114 and A_3(12..16, 4..7) entries. 5-ary records: A_5(10,6) <= 1855 (later improved), A_5(11,6) <= 8840.
* B. Litjens, S. Polak, A. Schrijver, *Semidefinite bounds for nonbinary codes based on quadruples*, Des. Codes Cryptogr. (2017), arXiv:1602.02531. This gives q = 4 records plus A_5(7,4) <= 489 and A_5(7,5) <= 87; it lists no ternary improvements.
* S. Polak, *New nonbinary code bounds based on divisibility arguments*, arXiv:1606.05144: A_3(16,11) <= 29, A_5(8,6) <= 65.
* B. Litjens, *Semidefinite bounds for mixed binary/ternary codes*, Discrete Math. (2018), arXiv:1606.06930 (135 new mixed bounds).
* Kapralov (ACCT 2000) and Letourneau–Houghten (JCMCC 51, 2004) give the exact values A_3(10,7) = 14, A_3(11,7) = 36 and A_3(14,10) = 13. The table **derives** A_3(12,7) <= 108 = 3·36, A_3(13,7) <= 324 and A_3(15,10) <= 39 = 3·13 from these.
* A_3(16,11) = 27 (e-mail 2026-11-30, computer search).

### Permutation codes M(n,d)
The permutation track (sub-directory `perm_track/`, separate notes) checked the following:
* Bogaerts & Dukes, *Semidefinite programming for permutation codes*, Discrete Math. 326 (2014), arXiv:1212.1185: M(7,4) <= 535, LP 543; M(7,5) SDP 134.
* Abiad, Jaramillo-Velez, Morris, Rosenthal, arXiv:2611.14819v1 (Nov 2026). Still lists 535 for (7,4) and 122 for (7,5).
* Montemanni–Barta–Smith (2014): M(7,5) <= 122.
* Barta–Montemanni, J. Optim. Theory Appl. (2022): M(6,5) = 18.
* Janiszczak–Lempken–Östergård–Staszewski, Des. Codes Cryptogr. 75 (2015) 497–507: M(7,5) >= 78.
* Tarnanen, European J. Combin. 20 (1999).
* Bogaerts, Electron. J. Combin. 17 (2010) R135.

### 2025–2026 literature search
Web searches were run on 2026-12-30 for "constant weight codes new upper bounds semidefinite 2025/2026", for "ternary A_3(n,d) new upper bound 2025/2026", and for the specific cells A(27,6,11), A(28,6,11) and A(22,6,10).
* The only 2025–2026 upper-bound item found was arXiv:2611.00173 (A(19,6,8) <= 673). The table's 667 already supersedes it.
* No 2025–2026 paper or repository improving any of the cells studied below was found. The table itself lists 2026 contributions, and all of them except `Cha` and `Rod` are lower bounds.

## 3. Open gaps targeted in this work, and why

| family | cells | current U and its source | rationale |
|---|---|---|---|
| A(n,d,w), n > 28 | all 317 open cells with 2w <= n | Johnson (unmarked) or Delsarte (`L`), some `Po` | the 3-point SDP had apparently never been run for most n > 28 cells |
| A(n,d,w), n <= 28 | all 185 open cells | AVZ / S / KKT / KT / Po / Cha | check whether the plain 3-point bound had been missed anywhere, especially large w where the SDP is numerically hard (Schrijver's table has no (27,6,w), (28,6,w)) |
| A(n,d,w), all n | 503 cells | as above | 3-point bound **plus** triple-level derived-code (Johnson-type) linear constraints using table values of A(n−s, d, w−s′) |
| A_3(n,d) | (12,7), (13,7), (13,8), (14,9), (15,10), (16,10) | 3·A_3(n−1,d) or GST | GST 3-point bound plus shortening constraints with the exact values A_3(11,7) = 36, A_3(10,7) = 14, A_3(14,10) = 13 |
| M(n,d) | n = 4..8 | Bogaerts–Dukes / Montemanni et al. | Delsarte LP on the conjugacy scheme (`perm_track/`) |

The outcome for every cell is reported in `OPUS27_CODING_BOUNDS_REPORT.md`. **None of the targeted cells was improved.**
