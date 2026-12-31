VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:4

# 1. Executive summary and custody receipt

No mathematical error was found. Every displayed number and theorem that was tested reproduced under fresh exact arithmetic that shares no code with the bundle. The proofs of Theorems 1 to 6 were also read step by step, and no gap was found. The open items concern what the software gates actually test, one leaked username, and documentation. None of them changes a theorem.

**Highest-stakes claim (Theorem 5): holds on every compact real Albert triple.** No counterexample, zero division or hidden hypothesis was found. Positivity, trace normalization and genericity of C are not needed.

| Custody check | Result |
|---|---|
| `sha256sum -c SHA256SUMS.txt`, before and after all tests | 8/8 OK both times |
| `__pycache__` / `*.pyc`, before and after | 0 |
| AST: bare asserts / float or complex literals / numpy, scipy | 0 / 0 / 0 |
| Hidden floats: every `/` in the verifier and second route instrumented at run time | 0 divisions produced a float |
| Manuscript, report, certificate: host paths, internal IDs, en/em dashes, non-ASCII | 0 |
| Scripts: identity leak | **1** (`run_r4.py:55`, finding P2-1) |

Exact output of `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (Python 3.14.8, exit 0, about 6 s, identical before and after testing):

```
PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 text=2 total=143 independent=PASS
mutants=181 killed=181 survivors=0 misattributions=0 exception_only=0
modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0
R4 CHECK PASS files=8
```

# 2. Independent mathematical audit

"Proof" means the written argument was checked by hand. "Exact" means it was recomputed with `int`/`Fraction`. Sampled tests are labelled with their size and are not proofs; where sampling was used, the general statement rests on the proof.

| Claim | What was checked | Result |
|---|---|---|
| **Thm 1** fusion, height, truncation | Proof. Exact: dominance `b_k(UT) <= b_k(U)+b_k(T)` with equality at full rank on up to 450 random integer pairs (sizes 2 to 4, p=2,3,5; singular draws skipped); truncated index by image counting mod 2^n on 40 maps; k=1 equality criterion over all primitive vectors mod 2^9; height identity on random singular maps; envelope law on all 15 subgroups of (Z/4)^2 | Holds. Displayed types (0,1,2), (2,2,2), (0,2,4) and weighted totals 6,6,9,3 reproduced |
| **Thm 2** flags versus Frobenius | Proof. Exact: brute force mod 3 and 9 gives 3 and 9 marked classes, separated exactly by `c+sigma(c)`; without marking, 2 and 3 classes, i.e. the valuation classes. Kernel lines (2,1), (3,1), Gram 5I, and the depth-two pair (3 of 9 points) | Holds. The flag suffices for one framed minuscule leg; the closing operator is still required for the extension |
| **Thm 3** divided powers with cyclotomic gluing | Proof. Exact: matrices rebuilt from words and polynomial reduction for C_2, C_4, C_8, C_3, C_9, C_5 with several m, at primes 2, 3, 5; denominator formula for all m < 200; Adams compatibility | Holds. C_8, m=4 profile is (0,32,56,68,73,75,75), exponent 5. Tensoring with the genus-one lattice doubles 75 to 150 |
| **Thm 4** feasibility at (7,30,75) | Proof. Exact from (177705, 921510, 116235) only: t=683/13505, v=-147/13505, 32055 negative triples; primitive kernel rederived by brute projection from `d! det` in d=4,5; three eigenvalues 1620/18033911, 433350/45395707, 208360944/226978535, confirmed on explicit eigenvectors; all 0, 1 and 2 anchor blocks through degree 60; tail margins 7717/18125, 641/1152, 194323/308357 | Holds |
| Thm 4, margin 630 | Spectral inequalities on all four eigenvalues; `M = 3J mod 4` and the common residue of `Q_ii` mod 8 proved by hand and confirmed on 2 random order-75 switchings; at least 45 vertices; margin minimal at 45 | Contradiction holds, margin exactly 630 |
| Thm 4, scope | Text review | Honest. It states that the tests are averaged, that this spectrum is impossible, that size 75 is excluded elsewhere, and that stronger pair-function moment extensions are open |
| **Thm 5** determinants | Proof (bidegree (9,9), rank at most 6 on each of six hyperplanes). Exact: 1 calibration and 25 random points with coordinates up to 10^6; 24 points on the six hyperplanes | Genuinely `-512 h^3` and `-8192 h^3` |
| Thm 5, `Q_8 = 2h Im det Z` | Proof. Exact on 60 chart triples, zeros included | Holds, constant 2 confirmed |
| Thm 5, end to end | Reconstruction from the 84 numbers **alone**, with random eigenvalue order, after random rational F4 rotations: 14 dense triples | 14/14 equal `Q_8^2` |
| Thm 5, singular loci | 36 rotated triples over 12 strata: each repeated eigenvalue pair, scalar A, zero A, rank-one A, zero slots, v=0, B diagonal, C=1. Also 8 cases with the pair nondegenerate and Z degenerate or special | `Q_8=0` wherever `h=0`; formula exact elsewhere; no division by zero |
| Thm 5, why all triples are covered | If `h=0` the pair can be made real, which forces `Q_8=0`. If `h != 0` both linear systems are invertible. The table itself decides which case applies | Complete case split, no sampling assumption |
| Thm 5, four entries and sign | 40 random rational points of the collision family; the pair (+1,0,0), (-1,0,0) | Entries 033, 036, 066, 333 suffice there. All 84 entries agree while `Q_8 = +4, -4`, so the sign is unrecoverable |
| **Thm 6** 51 rays | Exhaustive enumeration over the stated lattice: r=1 or 2 only; 54 candidates, 3 imprimitive | Exactly 51 = 3 + 48, spanning Z^27 |
| Thm 6, 196608 facets | All 3 x 2^16 functionals tested against all rays (each valid, each tight on 34 rays); 60 random faces have rank 26; inequality and ray descriptions matched constructively on 300 points; slot-dimension-1 analogue gives 12 by brute force | Holds. Interior sum (16,25,25), cube 57600 |
| Thm 6, walls | Hessian ranks 10, 18, 27, mixed signs included; Riemann-Roch and Wall congruences before and after the type I update | Holds. Types II and III excluded; type I is claimed only numerically |
| **Refutations** and side claims | Glennie degrees 8 and 9 vanish in free words; pair with `Q_8 = -4, 0` differs in 12 entries, all using a starred class; 8 points on E over F_5; traces -2, -6, 22; cover counts; primitive class of Chern degree 60 | All reproduced |

**Lattice note for Theorem 6.** The review brief mentions `J_3(O_Cox)`. The manuscript uses the integer *coordinate* lattice (16 units per slot), and 51 is correct there. Over a maximal order with 240 units per slot, the same trace gate gives 3 + 720 = 723 rays. The manuscript states its lattice explicitly, so this is not a finding, but 51 must not be quoted for the Coxeter order.

# 3. Software, verifier and perturbation audit

**Sound behaviour.** No silent exception catch: the one broad handler, in the mutation script, counts exceptions as failures. JSON decoding rejects floats, NaN, booleans and duplicate keys. The second route has its own octonion multiplication and imports nothing from the primary.

**24 fresh perturbations, none in the shipped suite.** They ran on copies, with `--jobs 1` inside each copy.

| Group | Perturbations | Verifier | R4 |
|---|---|---|---|
| Single prose edits (6) | sign of -512; -8192 to -8191; `2h` to `3h`; 18125 to 18225; report margin 630 to 603; report 196608 to 196680 | 6/6 caught | 6/6 caught |
| Certificate edits (6) | dense coordinate sign; two rays swapped; facets minus 1; `true` for 1; unreduced 2880/38; zero to 1/10^9 | 6/6 caught | 6/6 caught |
| Code edits (7) | sign of det L; 27/28 to 26/28; line 176 to 167; cyclotomic exponent; 19 to 18; tail coefficient 3 to 2; second-route 14 to 13 | 7/7 caught | 7/7 caught |
| **Resealed edits (5)**: stored page digests refreshed by hand, then `--write` | -512 to -521; margin 630 to 640; 51 to 53; facet constant halved in code and certificate; sentence "If h=0, return zero." deleted | **0/5 caught** | **0/5 caught** |

So accidental drift is caught reliably. A deliberate edit followed by resealing is not.

**Novelty and prior art.** Tags appear only in `STUDY_REPORT.md`, are marked provisional, and disclaim priority. N0 on standard tools and N1_prov on Theorems 1 to 4 and 6 are fair. N2_prov on Theorem 5 is defensible but see P2-3. The four arXiv links and DLMF 18.10.4 resolve and match their descriptions. `math0#527` Theorem 3 does state `N_{1/7}(30) <= 74`; that study was not re-audited. No systematic literature search for priority was made.

# 4. Findings

## P0 (soundness): 0 open

## P1 (verifier, test and scope gaps): 3 open

1. **P1-1. The facet count is a constant, not a computation.** `verify_grothendieck_bridge.py:572` stores `3 * 2**16`. The code checks only the three all-plus representatives, and never checks the inequality description of the hull. Halving the constant in code and certificate passes. The report counts this field among its "checked outputs". *Fix:* loop over all sign choices (it took seconds here) and check that the inequalities and rays describe the same cone.
2. **P1-2. Theorem 5's first step is never tested.** `recovered()` receives the normalized pair (A,B) from its caller, but the comment at line 384 says it is "read off the binary norm pencil". Recovering the pair from the 84 readings, and invariance under F4, are therefore untested; the second route does not test reconstruction either. The manuscript does disclose a "fixed normalized pair". This audit's end-to-end test passed, so this is a coverage gap, not an error. *Fix:* recover the pair from the table and add rotated and singular inputs.
3. **P1-3. Prose numbers and proof checks are guarded only by equality.** No number in either page is compared with a computed value; pages are only hashed, so all four resealed prose edits passed. The 181 mutants test only the comparison with stored values: `derive()` and the second route each run once, on clean input. The report discloses the digest limit and the reuse of reference values. *Fix:* bind key prose numbers to certificate fields, and add code or input mutants that reach the internal checks.

## P2 (polish): 4 open

1. **P2-1. Username in a shipped file.** The blacklist at `run_r4.py:55` contains a personal account name in plain text. The leak scan covers the two pages and the certificate, not the scripts, so `clean_room=PASS` misses it. *Fix:* remove the name and scan every shipped file.
2. **P2-2. Reproduction instructions are incomplete.** The report refers to "the receipt instructions", but `R4_RECEIPT.json` has none. Without the two environment variables the run stops with `FAIL CPU environment` and does not name them. *Fix:* name them in that message or in the report.
3. **P2-3. Source of the Theorem 5 question.** `math0#531` does list this question, but attributes it to `math0#523` and gives it scope N1. The manuscript does not cite #523, and the report assigns N2_prov. *Fix:* cite #523 and justify, or lower, the tag.
4. **P2-4. A few checks cannot fail.** Examples: `gcd(6, 0) == 6`, and the ray value check that follows an equality already implying it. *Fix:* remove them or replace them with real tests.

**Limits of this audit.** Cited structural theorems (spectral theorem, triality, Wilson, Wall, the K3 fibre input) were taken as stated in the literature or the cited studies. Temporary files were deleted before this verdict was written.
