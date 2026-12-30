# READY-3 Sieve Wrap-Up Report — F4 Hermitian Cuts & Sub-200 Non-Abelian qLDPC Shortlist

Workspace: `vibe_ready3_f4_hermitian_metacyclic_sieve/`  
Verifier: `ready3_wrapup_verify.py` (independent wrap-up verifier; stdlib `int`/`fractions.Fraction` only, **zero floats, zero bare asserts** — every check is an explicit `require()` raising `RuntimeError`).
All numbers below were re-derived by this verifier from the raw artifacts, not copied from prior run outputs.

## 3-Mode R4 Check Receipt

`ready3_wrapup_verify.py` was run under all three R4 modes; all exited rc=0 with **byte-identical stdout** and **zero stderr**:

| Mode | Command | rc | stdout SHA-256 | stderr |
|---|---|---|---|---|
| IB | `python3 -I -B ready3_wrapup_verify.py` | 0 | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` | 0 bytes |
| IOB | `python3 -I -O -B ready3_wrapup_verify.py` | 0 | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` | 0 bytes |
| IBWerror | `python3 -I -B -W error ready3_wrapup_verify.py` | 0 | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` | 0 bytes |

Verifier script SHA-256: `6598c8460582eaa924337cb29d343dfe6c06ecf4aac61b7c77291560f9c4ac2c`

## Task A — F4 Hermitian Farkas Cuts (exact, zero-float)

### Decision on `f4_sieve_run2`

`f4_sieve_run2.log` stopped at **1900/3490 cells after 828 s** (~0.44 s/cell). The remaining ~1590 cells need ~11 min, far over the 3-minute budget, and run2 never wrote an output file. **Run2 was NOT resumed; no run2 result is claimed.** All Task A conclusions come from the completed 1150-cell sieve (`f4_sieve_results_n130_k16.jsonl`, n<=130, k<=16) plus `f4_hermitian_candidates.json`.

### Census (independently recounted from the jsonl)

- Cells screened (open Grassl q=4 cells, n<=130, 1<=k<=16): **1150**
- Strict Hermitian wins: **2**
- Near-misses (open cells where the Hermitian cuts did NOT improve the bound): **1148**
- Cells with errors: **0**

### Verified strict-win table (exact `int`/`Fraction` arithmetic)

Both wins use the **2D Hermitian license** (d odd, 16 | M=4^k, and Grassl's table already excludes [n+1,k,>=d+1]_4, so dist(C)=d exactly with a 2D nondegenerate Hermitian subspace): zero coset contributes (10 even, 6 odd) of 16, giving N_0 <= 5M/8-1, N_1 <= 5M/8-4. The ordinary Delsarte LP remains **feasible** at these d (exact rational witness re-verified), so each win is *strictly* due to the Hermitian cut.

| n | k | d_LB (Grassl) | d_UB (Grassl) | d excluded | d_UB (F4 Hermitian) | improvement | remaining gap | exact margin |
|---|---|---|---|---|---|---|---|---|
| 98 | 16 | 50 | 61 | 61 | **60** | 1 | 10 | `5973581925122048/218980673` |
| 116 | 7 | 80 | 83 | 83 | **82** | 1 | 2 | `54840/337` |

Certificate details (all re-verified with independently computed q=4 Krawtchouk matrices from the binomial definition):

- **[n=98, k=16]** M=4^16=4294967296; B0=2684354559, B1=2684354556; integer Farkas certificate objective = -1218610712724897792 (< 0, strict); margin = 5973581925122048/218980673. License dependency: no [99,16,>=62]_4 code (table hi at (99,16) = 61 <= d).
- **[n=116, k=7]** M=4^7=16384; B0=10239, B1=10236; integer Farkas certificate objective = -438720 (< 0, strict); margin = 54840/337. License dependency: no [117,7,>=84]_4 code (table hi at (117,7) = 83 <= d).

Coset-parity splits re-verified by exhaustive F4 enumeration: m=1 split (1,3) with zero-coset parities (0,1,1,1); m=2 split (6,10) with zero-coset (10 even, 6 odd).

### Honest obstruction assessment & ASTRA-2 recommendations

- Grassl's table has **not** absorbed these cuts: 2 of 1150 open cells yield strict 1-step improvements ([98,16]: 61->60; [116,7]: 83->82). The other **1148 open cells are honest near-misses** — the 1D (3M/4) and 2D (5M/8) Hermitian residue cuts alone do not close them.
- Both wins are **extension-licensed 2D cuts** (they depend on the table's own upper bound at (n+1,k)); they are conditional improvements, not unconditional new constructions. No explicit code witness is claimed.
- **Higher-order cut recommendations for ASTRA-2:** (1) general mD nondegenerate Hermitian coset splits N_r <= (1/2 + 2^(-m-1)) M for m>=3 (m=3 split (28,36) was exhaustively confirmed in the prior run's verifier); (2) combine Hermitian parity cuts with Griesmer residual zero-support excision and shifted Krawtchouk moment cones — the 1148 near-misses are the target list; (3) prioritize cells with small remaining gap (e.g. [116,7] now has gap 2) where one more cut class could close the interval to an exact k_4(n,d).

## Task B — Sub-200 Non-Abelian / Metacyclic Bilayer qLDPC Top 20 (independently verified)

Sieve background (from `metacyclic_sieve_notes.md`): 284 groups built, **199 unique non-Abelian** after dedup (146 metacyclic, 7 dicyclic, 45 product, 1 permutation); **831,257** (A,B) candidates CSS-checked; 412,986 passed CSS; 43,774 passed all strict gates (w<=6, k>=12, fc=0). Screening only — **no certified circuit distance**; d_circ and hook-contraction analysis are deferred to ASTRA-2.

**Independent verification performed by `ready3_wrapup_verify.py` for every entry below:** group rebuilt from its presentation (full axiom check: closure, associativity, identity, inverses; presentation relations checked for metacyclic entries; non-abelian confirmed by explicit commutator search); H_X=[L_A|L_B] and H_Z rebuilt from A,B per the recorded orientation; **exact CSS orthogonality H_X H_Z^T = 0 (mod 2)** verified by full integer dot products; **exact k = 2|G| - rank_F2(H_X) - rank_F2(H_Z)** with own bitset Gaussian elimination; 4-cycles recounted by brute force over all row pairs; generates_G re-derived by closure; Tanner components re-derived by union-find. **All 20/20 entries passed every check and match the shortlist's recorded values exactly.**

| # | Group | Presentation | n=2|G| | k (exact) | w | fc X+Z | rank H_X/H_Z | gen G | Tanner comps | [A,B] comm != 0 | CSS verified |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | C_24 ⋊_17 C_2 | `<x,y | x^24=1, y^2=1, y x y^-1 = x^17>` | 96 | 16 | 5 | 0+0 | 40/40 | yes | 4 | yes | yes |
| 2 | C_12 ⋊_11 C_4 | `<x,y | x^12=1, y^4=1, y x y^-1 = x^11>` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | yes | yes |
| 3 | C_24 ⋊_17 C_2 | `<x,y | x^24=1, y^2=1, y x y^-1 = x^17>` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | no (group still non-abelian) | yes |
| 4 | C_6 ⋊_5 C_8 | `<x,y | x^6=1, y^8=1, y x y^-1 = x^5>` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | no (group still non-abelian) | yes |
| 5 | C_8 ⋊_7 C_6 | `<x,y | x^8=1, y^6=1, y x y^-1 = x^7>` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | yes | yes |
| 6 | D12 × C_4 | `(<r,s | r^6=1, s^2=1, s r s^-1 = r^-1>) × (<c | c^4=1>)` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | no (group still non-abelian) | yes |
| 7 | SL23 × C_2 | `(SL(2,3): 2x2 matrices over F3 with det=1; gen [[1,1],[0,1]], [[0,1],[2,0]]) × (<c | c^2=1>)` | 96 | 12 | 4 | 0+0 | 42/42 | yes | 6 | yes | yes |
| 8 | C_27 ⋊_26 C_2 (dihedral D_54) | `<x,y | x^27=1, y^2=1, y x y^-1 = x^26>` | 108 | 12 | 4 | 0+0 | 48/48 | yes | 6 | yes | yes |
| 9 | C_3 ⋊_2 C_18 | `<x,y | x^3=1, y^18=1, y x y^-1 = x^2>` | 108 | 12 | 4 | 0+0 | 48/48 | yes | 6 | no (group still non-abelian) | yes |
| 10 | C_9 ⋊_8 C_6 | `<x,y | x^9=1, y^6=1, y x y^-1 = x^8>` | 108 | 12 | 4 | 0+0 | 48/48 | yes | 6 | yes | yes |
| 11 | C_9 ⋊_8 C_6 | `<x,y | x^9=1, y^6=1, y x y^-1 = x^8>` | 108 | 12 | 4 | 0+0 | 48/48 | yes | 6 | yes | yes |
| 12 | A4 × C_5 | `(<a,b | a^2=1, b^3=1, (ab)^3=1>) × (<c | c^5=1>)` | 120 | 12 | 4 | 0+0 | 54/54 | yes | 6 | yes | yes |
| 13 | C_30 ⋊_29 C_2 (dihedral D_60) | `<x,y | x^30=1, y^2=1, y x y^-1 = x^29>` | 120 | 12 | 4 | 0+0 | 54/54 | yes | 6 | yes | yes |
| 14 | C_21 ⋊_4 C_3 | `<x,y | x^21=1, y^3=1, y x y^-1 = x^4>` | 126 | 14 | 4 | 0+0 | 56/56 | yes | 7 | no (group still non-abelian) | yes |
| 15 | D8 × C_8 | `(<r,s | r^4=1, s^2=1, s r s^-1 = r^-1>) × (<c | c^8=1>)` | 128 | 16 | 4 | 0+0 | 56/56 | yes | 8 | no (group still non-abelian) | yes |
| 16 | D8 × C_8 | `(<r,s | r^4=1, s^2=1, s r s^-1 = r^-1>) × (<c | c^8=1>)` | 128 | 16 | 4 | 0+0 | 56/56 | yes | 8 | yes | yes |
| 17 | D8 × D8 | `(<r,s | r^4=1, s^2=1, s r s^-1 = r^-1>) × (<r,s | r^4=1, s^2=1, s r s^-1 = r^-1>)` | 128 | 16 | 4 | 0+0 | 56/56 | yes | 8 | yes | yes |
| 18 | Dic_16 (dicyclic, order 64) | `<a,b | a^32=1, b^2=a^16, b a b^-1 = a^-1>` | 128 | 16 | 4 | 0+0 | 56/56 | yes | 8 | yes | yes |
| 19 | C_11 ⋊_10 C_6 | `<x,y | x^11=1, y^6=1, y x y^-1 = x^10>` | 132 | 12 | 4 | 0+0 | 60/60 | yes | 6 | yes | yes |
| 20 | C_5 ⋊_4 C_14 | `<x,y | x^5=1, y^14=1, y x y^-1 = x^4>` | 140 | 12 | 5 | 0+0 | 64/64 | yes | 2 | yes | yes |

### Generator sets A, B (ready to feed directly into ASTRA-2)

Element encoding: metacyclic/dicyclic/dihedral factors use coordinate pairs as in the presentation (x^i y^j / a^i b^s / r^i s^j); product groups nest factor elements with the cyclic-factor exponent last; SL(2,3) uses flattened 2x2 matrices [[a,b],[c,d]] over F3; A4 uses permutations in one-line notation.

**#1 C_24 ⋊_17 C_2** (n=96, k=16, w=5, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x^5 y', 'x^15']  (elements [[5, 1], [15, 0]])
- B = ['x^5 y', 'x^7', 'x^23']  (elements [[5, 1], [7, 0], [23, 0]])

**#2 C_12 ⋊_11 C_4** (n=96, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x y', 'x^11 y^2']  (elements [[1, 1], [11, 2]])
- B = ['x^8', 'x^10 y^3']  (elements [[8, 0], [10, 3]])

**#3 C_24 ⋊_17 C_2** (n=96, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x^15', 'x^21']  (elements [[15, 0], [21, 0]])
- B = ['x^20', 'x^21 y']  (elements [[20, 0], [21, 1]])

**#4 C_6 ⋊_5 C_8** (n=96, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x^5 y^2', 'x^5 y^3']  (elements [[5, 2], [5, 3]])
- B = ['x^3 y^2', 'x^3 y^4']  (elements [[3, 2], [3, 4]])

**#5 C_8 ⋊_7 C_6** (n=96, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x^2 y^5', 'x^5 y^5']  (elements [[2, 5], [5, 5]])
- B = ['x^6 y^2', 'x^7 y^2']  (elements [[6, 2], [7, 2]])

**#6 D12 × C_4** (n=96, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['(r^4 s, c^2)', '(r^5, c)']  (elements [[[4, 1], 2], [[5, 0], 1]])
- B = ['(r^3, 1)', '(r^3, c)']  (elements [[[3, 0], 0], [[3, 0], 1]])

**#7 SL23 × C_2** (n=96, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['([[0,2],[1,2]], 1)', '([[1,0],[1,1]], 1)']  (elements [[[0, 2, 1, 2], 0], [[1, 0, 1, 1], 0]])
- B = ['([[1,1],[1,2]], c)', '([[2,0],[0,2]], c)']  (elements [[[1, 1, 1, 2], 1], [[2, 0, 0, 2], 1]])

**#8 C_27 ⋊_26 C_2 (dihedral D_54)** (n=108, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x^10 y', 'x^19 y']  (elements [[10, 1], [19, 1]])
- B = ['x^7', 'x^22']  (elements [[7, 0], [22, 0]])

**#9 C_3 ⋊_2 C_18** (n=108, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['y^9', 'x y^9']  (elements [[0, 9], [1, 9]])
- B = ['y^2', 'y^8']  (elements [[0, 2], [0, 8]])

**#10 C_9 ⋊_8 C_6** (n=108, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x^2 y', 'x^8 y']  (elements [[2, 1], [8, 1]])
- B = ['x^2 y^4', 'x^6 y^4']  (elements [[2, 4], [6, 4]])

**#11 C_9 ⋊_8 C_6** (n=108, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x^2 y^2', 'x^3 y^2']  (elements [[2, 2], [3, 2]])
- B = ['x^4 y^5', 'x^7 y^5']  (elements [[4, 5], [7, 5]])

**#12 A4 × C_5** (n=120, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['(()()(), c^4)', '(()()(), 1)']  (elements [[[1, 2, 0, 3], 4], [[2, 1, 3, 0], 0]])
- B = ['(()()(), c^3)', '(()()(), c)']  (elements [[[1, 2, 0, 3], 3], [[2, 1, 3, 0], 1]])

**#13 C_30 ⋊_29 C_2 (dihedral D_60)** (n=120, k=12, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['x^11 y', 'x^14 y']  (elements [[11, 1], [14, 1]])
- B = ['x', 'x^13']  (elements [[1, 0], [13, 0]])

**#14 C_21 ⋊_4 C_3** (n=126, k=14, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x^7', 'x^14']  (elements [[7, 0], [14, 0]])
- B = ['y', 'x^20 y^2']  (elements [[0, 1], [20, 2]])

**#15 D8 × C_8** (n=128, k=16, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['(1, c^5)', '(r^2, c^3)']  (elements [[[0, 0], 5], [[2, 0], 3]])
- B = ['(r s, c^4)', '(r^3, c^6)']  (elements [[[1, 1], 4], [[3, 0], 6]])

**#16 D8 × C_8** (n=128, k=16, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['(r^3 s, 1)', '(r^3 s, c^3)']  (elements [[[3, 1], 0], [[3, 1], 3]])
- B = ['(r, c^5)', '(r, c^6)']  (elements [[[1, 0], 5], [[1, 0], 6]])

**#17 D8 × D8** (n=128, k=16, w=4, orientation `H_Z=[L_B|L_A]`)

- A = ['(1, r^3 s)', '(r, r)']  (elements [[[0, 0], [3, 1]], [[1, 0], [1, 0]]])
- B = ['(r^2 s, r s)', '(r^3 s, r s)']  (elements [[[2, 1], [1, 1]], [[3, 1], [1, 1]]])

**#18 Dic_16 (dicyclic, order 64)** (n=128, k=16, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['a^5', 'a^29 b']  (elements [[5, 0], [29, 1]])
- B = ['a^4', 'a^28']  (elements [[4, 0], [28, 0]])

**#19 C_11 ⋊_10 C_6** (n=132, k=12, w=4, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x^5 y^5', 'x^6 y^5']  (elements [[5, 5], [6, 5]])
- B = ['x y', 'x^10 y']  (elements [[1, 1], [10, 1]])

**#20 C_5 ⋊_4 C_14** (n=140, k=12, w=5, orientation `H_Z=[L_{B^-1}|L_{A^-1}]`)

- A = ['x y^4', 'x^4 y^4']  (elements [[1, 4], [4, 4]])
- B = ['x y^3', 'x^2 y^13', 'x^3 y^5']  (elements [[1, 3], [2, 13], [3, 5]])

### Caveats carried forward (honest)

- Screening shortlist only: no certified d_Z/d_X or d_circ; `generates_G=true` does NOT imply a connected Tanner graph (components = [G:K], K=<AA^-1 ∪ BB^-1>) — component counts are listed per entry and range 2..8, so ASTRA-2 must treat distance as capped by component size until hook-contraction analysis runs.
- Entries with `[A,B]` commutator vanishing (ranks 3,4,6,9,14,15) still sit in non-Abelian groups (verified), but the specific A,B pairs commute elementwise — flag for the non-Abelian hook-contraction search.
- The sieve's subgroup/(A,B) enumeration was capped per group (deterministic, seeded); this is not an exhaustive search. Dedup key is an approximate isomorphism filter.

## SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `f4_hermitian_candidates.json` | `c34668f019131fbf3bcc8071c9dcc04e0ca7915dcf1aab46e7e07c7936146e7a` |
| `metacyclic_sub200_shortlist.json` | `7827130b55ca2e882a03728cba44c7abebf2957c0dbe7661583a52bf2e07e584` |
| `f4_sieve_results_n130_k16.jsonl` | `e5a474fb651651284687dee1808000abf4da1b55832db6158a508b54093cdca1` |
| `pinned_gf4_grassl.csv` | `1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba` |
| `metacyclic_sieve_notes.md` | `4305f5e386ae05feb7ef2df42c48a684eee46e9a662af95b1a42eee2806d3044` |
| `ready3_wrapup_verify.py` | `6598c8460582eaa924337cb29d343dfe6c06ecf4aac61b7c77291560f9c4ac2c` |
| `ready3_verify_out_IB.json` | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` |
| `ready3_verify_out_IOB.json` | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` |
| `ready3_verify_out_IBWerror.json` | `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a` |

3-mode R4 receipt: all three modes rc=0, stdout byte-identical (SHA-256 `5748b47f79ec6967272d0060ed591698ba6a8d1af7fe91b6e44d88e2c2ba962a`), stderr 0 bytes in every mode.
