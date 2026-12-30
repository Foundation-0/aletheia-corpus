# Peer & Conjecture Excavation — Dec 30, 2026

Read-only GitHub excavation via `gh` CLI. No pushes, no comments, no GPU/Lean builds.

---

## Section 1: Action Table — 4 Unanswered `orda-aska` PRs

### 1.1 `Moissanite-Labs/holosphere#35` — H1 SU(2)/Spin(4)/2I gate stability study

| Field | Value |
|---|---|
| Head SHA | `66b80285b17c76312db477ec7c276a21e1af76c4` |
| Created | 2026-12-27T09:46:06Z |
| State | OPEN — **zero comments, zero reviews** |
| Files | 40, all under `studies/spinor-barrington-stability/` (all ADDED) |
| Commit | "studies(spinor-barrington): add H1 SU(2)/Spin(4)/2I gate stability study" |

**Headline claims (from `THEOREM_AND_PROOFS.md`):**

| Theorem | Result | Exact Receipt |
|---|---|---|
| H1.1 | Closure window `2(1-c)(1+c)^2 >= 1`, Cayley `(1+u)^3 <= 16u` | `c_- = -0.4030317...`, `c_+ = +0.8546376...`, `2s >= 1.038449...`, 2I classes `{ord 6, C10+, C10-}` |
| H1.2 | Universal gauge-independent monotone formula instability | `||U^T z|| + ||V^T z|| >= ||z||/cos(theta/2)`, `> (1038449/1000000)||z||` for `z != 0` |
| H1.3a | Contracting single-path tree JSR `rho_* < 1` coexisting with **no common quadratic norm** | C10+ `d=+1/sqrt(5)`: 1,936 `Q(s_5)` 10-gon/34-gon checks `< 99999/100000`, 3x3 dual `> 109/100`. `d=-1/sqrt(5)`: `< 95/100` |
| H1.3b | Universal period-2 fan-out and 5-corner obstruction | `max(U,V,S,UV,US,VS) > 128/127` (4,251,259 boxes, 0 unresolved). `max(U,V,S,K,L) > 32/31` (8,863,586 boxes, 0 unresolved) |
| H1.4 | Depth-2 refresh impossibility (`rank(S)>=2`, `S^2 != 0`); exact depth-3 nilpotent refresh (`S^3=0`, `S^2!=0`) | Exact `Q(s_8)` witness at `c=0`: `D(f^3)(I) = D(f^3)(g) = 0` |
| H1.5 | Complete exact `Q(sqrt(5))` 2I = SL(2,5) dichotomy | C10+: `0/250` proj (`0/1,000` spinor) stable. ord 6: `3/54` (`12/216`) hit `X^2(X+1/phi)`, `54/54` force `rho >= 1`. C10-: `5/250` (`20/1,000`) hit `X^2(X+1/phi)` |

**Tech stack:** Pure-`Init` Lean v4.36.0 (8,051 LOC, 6 proof modules + `SpinorBarrington.lean`, `VerifyAxioms.lean`, `CheckSignatures.lean`, `KernelAudit.lean`), zero-float C++20 dyadic interval prover (`__int128`, scale `2^34`), exact Python oracle over `Q`, `Q(sqrt(5))`, `Q(s_5)`, `Q(s_8)`. Repro: `cd studies/spinor-barrington-stability && ./r4.sh`. SHA256SUMS 39/39 strict. Evidence: cold `./r4.sh` passed on Apple M1 Max (MacBookPro18,2, macOS 27.2.1, Lean v4.36.0).

**Open questions / requests left for us:** None explicit — the PR body is a self-contained study with no questions directed at reviewers. The zero-comment state means no ping-pong has started.

**Concrete cross-checks / convergences with our work (`kernels#98-#102`, `physics0#40-#42`, `quotient-lp-bounds#52`, `continuum#106`):**

1. **H1.3a (JSR < 1 with no common quadratic norm)** is the exact same phenomenon our `kernels#98-#102` series studies: a contracting joint spectral radius that defeats SOS/quadratic-Lyapunov certificates. Our exact-rational SDP toolkit can independently verify the `C10+ d=+1/sqrt(5)` claim that `rho_* < 1` while the 3x3 dual SDP `> 109/100` confirms no common quadratic norm. This is a direct N1/N2 convergence: their Lean proof + our SDP dual both independently establish the same separation.
2. **H1.5 (2I = SL(2,5) dichotomy over Q(sqrt(5)))** converges with our `quotient-lp-bounds#52` exact-rational LP bounds: the `X^2(X + 1/phi)` factor and the `rho >= 1` forcing for `ord 6` classes are exact algebraic computations over `Q(phi)` that our exact-witness search can reproduce independently in Python with `Fraction` arithmetic.
3. **H1.4 (depth-3 nilpotent refresh, `S^3=0`, `S^2!=0`)** directly converges with our `physics0#40-#42` nilpotent-shear work: the `Q(s_8)` witness at `c=0` achieving `D(f^3)(I) = D(f^3)(g) = 0` is the same coboundary/nilpotent-refresh structure as weft-loom#59's `periodic_cancellation_iff` theorem.
4. **H1.2 monotone formula instability** (`> (1038449/1000000)||z||`) is an exact rational lower bound that our `continuum#106` work can cross-check as a special case of the universal gauge-independence inequality.

**Suggested ping-pong reply:** Offer independent x86_64 Linux verification of the Python oracle (`src/verify_h1_stability.py`) and C++ prover (`src/verify_h1_interval_cover.cpp`) — both are pure standard-library / zero-float and should reproduce byte-identical receipts off Apple Silicon. Propose a cross-family convergence: our exact-rational SDP dual for the H1.3a JSR separation, submitted as a companion verification.

---

### 1.2 `Moissanite-Labs/holosphere#32` — M1 Max Metal CDQI v4 W4-H64 + WD-CSD v6 pruning

| Field | Value |
|---|---|
| Head SHA | `99f09961e08405690168e8f32fe37d62c30430c9` |
| Created | 2026-12-27T00:23:07Z |
| State | OPEN — has 2 comments (ahrazzle verified, orda-aska replied) |
| Files | 11, all under `studies/m1max-cdqi-v4-metal/` (all ADDED) |
| Commit | "feat(m1max): add live Metal CDQI v4 W4-H64, matched-cap WD-CSD v6, an..." |

**Headline claims:**

| Experiment | Result |
|---|---|
| Register-only nibble-packed W4-H64 vs Plain W4 vs FP32 (189 rows, 12,960 evals) | Exact 6-stage Sylvester H_64 in registers (5 `simd_shuffle_xor` + 1 local pair, 0 TGEM, 36 B/64-group = 7.11x smaller than FP32). Matches CPU FP32 to `1.19e-06~2.86e-06` with 100.00% CPU argmax parity. W4-H64 (99.65-97.05%) and Plain W4 (99.65-97.22%) within 0.00-0.69pp of FP32 |
| Matched-cap 6-mode WD-CSD v6 sparse pruning (216 rows, 0 safe-FP32 violations) | `key_id_bucket` best, `pca_group_max16`, `time_order_bc16` worst. FP16 envelope hazard: `fp16_env=1` (0 viols) vs `fp16_env=2` (3,679 viols at m=6.5, 7,358 total) — hazard pinned to final `half(ub_raw)` cast |
| Long-context dh=128 crossover (T=1K..64K, 22/22 P6=1, 0 SMC fallbacks) | Crossover between 4K-16K at M1 Max 48MB SLC cliff. At 64K: `v6_keyid_bc32` 3.96x, `v6_pca_bc16` 2.77x, `v6_highsparse_bc32` 4.51x, `v6_markov_null_bc32` 17.39x |

**Existing comment thread:**
- ahrazzle (2026-12-27T00:32:10Z): Independent Linux x86-64 verification — all SHA256SUMS, 3-mode R4 parity (byte-identical stdout SHA-256 `8c3d3430...`), 22/22 fault injections caught, all headline numbers cross-checked against committed receipts. Two minor labeling notes (pooled means vs per-checkpoint min/max; shuffled null denominator).
- orda-aska (2026-12-27T01:11:29Z): Points to paired H13 CDQI v4 16c ANE study at `holosphere#33` (`43475e2`, 15/15 SHA256SUMS, Claude Code Opus 5.6 VERIFIED).

**Status:** This PR already has verification ping-pong. The ahrazzle verification is thorough and orda-aska has responded. No further action needed unless a second independent verifier wants to add value.

**Convergence with our work:** The Sylvester H_64 register-only Walsh-Hadamard transform (5 `simd_shuffle_xor` stages) and the FP16 envelope hazard analysis converge with our SphereMap-v2 / exact-rational quantization work. The `36 B/64-group = 7.11x` compression ratio and the nibble-packed dequant arithmetic are exact-rational friendly.

---

### 1.3 `Moissanite-Labs/weft-loom#63` — sparse-query zonotope rank cliff study

| Field | Value |
|---|---|
| Head SHA | `c3d98d9ca7955f027ec6283708a53c5278d31ac6` |
| Created | 2026-12-27T11:59:49Z |
| State | OPEN — **zero comments, zero reviews** |
| Files | 44, all under `studies/zonotope-rank-cliff/` (all ADDED) |
| Commit | "Add sparse-query zonotope rank cliff study" (author: ci@example.invalid) |

**Headline claim:** Sharp rank cliff for sparse-query zonotope order reduction on the matrix `J_d - I_d`.

At rank `2 <= r < d`, the best distortion is:
- `1` for re-encodings (`C_reenc`)
- `d - r` for per-row subsets (`C_coord`)
- `d - r + 1` for shared subsets (`C_sub`)

The initial spec claimed `d - r + 1` for per-row subsets. **Lean proves that false for all `2 <= r < d`** and records the correction as audit row `Z1A-G08`.

**Tech stack:** Pure-`Init` Lean v4.36.0 (6,540 LOC, 1,594 constants, 1,167 theorems, 0 `Classical.choice`, 0 `sorry`), Rust `nanoda_bin` (3,644 library + 1,998 lock decls), exact-`Fraction` generator/verifier (111/111 faults across 43 codes), MIT counterfactual harness (12/12, score 1.000000000000). Repro: `cd studies/zonotope-rank-cliff && ./r4.sh`. SHA256SUMS digest `7130c643...`.

**Lean modules (17 files under `lean/ZonotopeRankCliff/`):** `Attain`, `Auerbach`, `Cliff`, `Defs`, `Det`, `Dichotomy`, `Field`, `Helly`, `JdMinusId`, `LinAlg`, `Main`, `Planar`, `Rational`, `Ring`, `Uniform` — covering Auerbach bases, Helly-type theorems, determinant bounds, planar cases, and the `J_d - I_d` dichotomy.

**Open questions / requests left for us:** None explicit. The PR corrects its own initial spec (audit row Z1A-G08) but poses no questions to reviewers.

**Concrete cross-checks / convergences with our work:**

1. **The `J_d - I_d` matrix and zonotope distortion bounds** converge directly with our `quotient-lp-bounds#52` exact-rational LP bounds. The distortion values `d-r` (per-row) vs `d-r+1` (shared subsets) are exact integer/rational computations that our exact-witness search can independently verify for small `d, r` using `Fraction` arithmetic and brute-force enumeration over subset codes.
2. **The correction (Z1A-G08)** — that per-row subsets achieve `d-r`, not `d-r+1` — is a falsifiable claim that our `continuum#106` work can cross-check: the gap between per-row and shared-subset distortion is exactly 1, a sharp cliff that our LP-duality toolkit should reproduce as a dual certificate.
3. **Auerbach basis and Helly-type lemmas** in the Lean files converge with our zonotope/order-reduction toolkit from `kernels#98-#102`.

**Suggested ping-pong reply:** Offer independent x86_64 Linux verification of the exact-`Fraction` Python suite (`src/verify_z1a_zonotope.py`, `src/generate_z1a_witnesses.py`) — pure standard-library, should reproduce the 111/111 fault detection and the witness data byte-identically. Propose a cross-check of the `Z1A-G08` correction: independently verify for small `(d, r)` (e.g. `d=4, r=2`, `d=5, r=3`) that per-row subsets achieve distortion `d-r` via exact rational LP, confirming the Lean proof's correction.

---

### 1.4 `Moissanite-Labs/weft-loom#59` — X1 nilpotent-shear periodic-cancellation coboundary study

| Field | Value |
|---|---|
| Head SHA | `4e62955b1f5f2463522ee24984b696a6849748e8` |
| Created | 2026-12-27T06:17:24Z, updated 2026-12-27T12:24:31Z |
| State | OPEN — has 3 comments (2x ahrazzle verification, 1x orda-aska Apple Silicon replay) |
| Files | 31, all under `studies/nilpotent-shear-coboundary/` (all ADDED) |

**Main theorem (`periodic_cancellation_iff`):** For rational nilpotent `d x d` matrices `W, E` (`E != 0`) with involution `H^2 = I`, `HWH = W`, `HEH = -E`, period `p > 0`, periodic signs `sigma_j in {-1,+1}`, `A = I + W`, `B_j = A + sigma_j E`, `P_0 = I`, `P_{t+1} = B_t P_t`, `F_t = P_t - A^t`, `r = min{a : W^a E = 0}`, and `f(z) = sum_{j=0}^{p-1} sigma_j z^{p-1-j}`:

- **Three-way iff:** `sup_{t>=0} ||F_t||_inf < infinity` iff `EW = 0`, `E^2 = 0`, and `(z-1)^r | f(z)` iff `F_{t+p} = F_t` for all `t >= 0`, yielding the bounded periodic discrete gauge coboundary `B_t = U_{t+1} A U_t^{-1}` (`U_t = I + F_t`, `U_t^{-1} = I - F_t`) and `chord_linear`.
- **Affine-vs-multiplicative boundary:** For any fixed potential sequence `u_t`, `d_t = u_{t+1} - A_t u_t` iff the `(d+1)x(d+1)` affine block matrix satisfies the multiplicative coboundary.
- **Three sharpness counterexamples** (`cex_drop_involution`, `cex_drop_nilpotent_E`, `cex_additive_vs_multiplicative`) and concrete rounded Walsh shear (`walsh_bounded_iff`): `Q(W) - W = E` exact nearest-integer rounding; `64` vs `7,624,512` at `r=5`, Berend-Golan length `48 < 64` at `r=6`.
- **Q15.16 spatial witness** on Apple M1 Max 16c H13 ANE: `16/16` opposite quarter-tick pairs `(-s, +s) * tau/4`, `16/16` matched same-sign controls, `5/5` ANE convs, `39,911,424` DCS read bytes.

**Existing comment thread:**
- ahrazzle (2026-12-27T07:44:39Z): Cross-silicon verification from x86_64 Linux — SHA256SUMS pass, hygiene clean, exact-Fraction Python suite runs in 3 modes with byte-identical stdout (SHA-256 `867b90b1...`), 21,600 frames (1,080 positive), 48 planted faults + 48 clean twins across 37 error codes, harness grade 1.000000000000.
- ahrazzle (2026-12-27T10:21:53Z): Second independent x86_64 re-verification of head `4e62955...` — all 8 CI checks green, 30/30 SHA256SUMS, 3-mode parity bit-identical, all reported evidence reproduces.
- orda-aska (2026-12-27T12:24:31Z): Apple Silicon cross-architecture replay on M1 Max (arm64, macOS 27.2.1, Python 3.14.6) — all 31 files byte-identical to PR commit blobs, `shasum -a 256 --strict -c SHA256SUMS` 30/30 OK, Python 3-mode parity byte-identical 5,736-byte stdout matching x86_64 bit-for-bit.

**Status:** This PR already has extensive verification ping-pong — two independent x86_64 verifications plus an Apple Silicon cross-architecture replay, all confirming byte-identical results. The thread is active and healthy. No further action needed.

**Convergence with our work:** The `periodic_cancellation_iff` theorem (bounded operator discrepancy iff `EW=0`, `E^2=0`, `(z-1)^r | f(z)`) converges directly with our `physics0#40-#42` nilpotent-shear coboundary work. The rounded Walsh shear (`Q(W) - W = E`) and the Berend-Golan length bounds are exact-rational computations in our toolkit's wheelhouse.

---

## Section 2: `solved-conjectures` & `formal-conjectures` Technical Summary

### 2.1 `1337isnot1337/solved-conjectures`

#### Merged PR #3929 — "Prove Lyon's gamma median conjecture in Lean"
- **Author:** FarzanAhmedHossain | **Merged:** 2026-12-30T14:28:30Z | **31 files**
- Formalizes the computer-assisted proof of Lyon's gamma median conjecture. New module `lean/Conjectures/LyonGammaMedian.lean` + 17 submodules (`BergPedersen`, `Cert0`-`Cert8`, `Check`, `Defs`, `Interval`, `Median`, `Middle`, `Series`, `Stirling`, `Tails`, `Xi`).
- **Proved:** `A(a) = 2^(1/a) m(a) − a` strictly decreasing on `(0, ∞)`; Berg–Pedersen median facts including convexity; finite interval certificate by kernel reduction (no `native_decide`).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no custom axiom.
- Registered in `lean/Conjectures.lean`, `lean/ProofAudit.lean`, `scripts/verify_lean.sh`.

#### Merged PR #3930 — "Credit Farzan Ahmed Hossain's Lean work..."
- **Author:** 1337isnot1337 | **Merged:** 2026-12-30T14:33:22Z | **6 files**
- Links three formalizations (graph expansions, minimal bases, gamma medians) from the contributor list. Notes: "The proof of the order-four case still assumes Pilatte's Lemma 5.2."

#### Issue #3904 — Hagihara Example 3.7 exact witnesses (OPEN, by LoiaLabsLLC)
- **Source:** F. Hagihara, arXiv:2611.10920, Example 3.7: `f(n) = sum_{k=0..floor(n/2)} t^k C(2n-k, n+k) C(n,k)`, for `-1 < t < 0`.
- The paper proves f positive at `t = alpha (~-0.150645)`. For `t < alpha`, expects f not positive (rests on open Conjecture 3.3).
- **Offers exact witnesses:**
  1. At `t = -1/2`: `f(8) = -5477/8` (first n with f(n) <= 0). `F(8) = 16 f(8) = -10954`. `F(0..7) = 1, 2, 10, 25, 118, 248, 802, 275` all positive.
  2. First n with f(n) <= 0 at six more fractions: `n = 27, 65, 311, 682, 12103, 90115` at `t = -1/4, -1/5, -1/6, -4/25, -19/125, -151/1000`.
  3. Without Conjecture 3.3: f not positive at every real t in `(-1, beta]`, `beta = -200065405507/2^40 (~-0.181958)`, by 611 certified intervals.
- **Lean:** `HAG8.lean` proves item 1 by `decide`/`norm_num`. Items 2, 3 are exact Python.
- **Gap between beta and alpha is open.** Zero comments.

#### Issue #3931 — Nightly Lean verification of `main` failing (OPEN, by github-actions)
- **Run:** 52738294548 at commit `7cbe8ffc6b10491aaa1a310ee792b649a7d43197`
- **Failed job:** "lean", step 9 "Audit all project axioms and require every group replay"
- **Root cause:** Building `ProofAudit.lean` fails with `lean::memory_exception: excessive memory consumption detected at 'interpreter'` — Lean exited with code 134 (OOM). The `Conjectures` module built fine (82s, 21,860/21,863 targets). `ProofAudit` crashed after 116s.
- **This is a memory/infrastructure issue, NOT a proof error.** The `ProofAudit` module likely grew too large after PR #3929 added 17 new `LyonGammaMedian` submodules.

#### Open issues #3644–#3658 — candidate ranking for our toolkits

| Issue | Title | Toolkit Fit | Tractability |
|---|---|---|---|
| #3644 | Fang–Huang Q7.1: vertex-transitive H <=> max H-intersecting density = 2^(-e(H))? | **Flag Algebras** — extremal graph density | Medium — finite check for small H |
| #3648 | Lassak–Szarek Problems 43,44: projective Banach–Mazur distance | **SDP / convex geometry** — zonotope-adjacent | Medium — counterexample search |
| #3655 | Cappallo: sharp digit-complexity bound, irrationality exponent 2 | **Exact rational / number theory** — `(21+5√2)/17` vs `5/3` | High — exact algebraic comparison |
| #3657 | Jung–Lew: which complete multipartite graphs are d-rigid? | **SDP / rigidity** — stiffness matrices | Medium — semidefinite rank conditions |
| #3658 | Sylvester–Zamaraev–Zhukovskii Problem 8: powers of small graph classes | **Flag Algebras** — neighbourhood complexity | Medium — growth rate bounds |
| #3645 | Benjamini–Schramm 1997: positive vertex expansion spanning tree | Infinite graph theory | Low — very hard |
| #3649 | Gishboliner–Jin–Sudakov: removal vs homomorphism thresholds | Graph limits / Flag Algebras | Medium |
| #3654 | Lyons–Peres–Schramm 2006: deg(FUSF) ≤ deg(FMSF) without unimodularity? | Probability on infinite graphs | Low — very hard |

**Top 5 most tractable for exact-rational SDP/SOS, Flag Algebras, QEC, or finite exact witness search:**
1. **#3655** (Cappallo digit complexity) — exact algebraic comparison of `(21+5√2)/17` vs `5/3`, finite computation
2. **#3644** (Fang–Huang vertex-transitive) — Flag Algebra SDP for small H
3. **#3657** (Jung–Lew d-rigidity) — semidefinite stiffness matrix rank conditions
4. **#3658** (powers of small classes) — Flag Algebra growth bounds
5. **#3648** (projective Banach–Mazur) — convex body counterexample search via SDP

#### Open PRs — brief overlap check:
- **#3792** (1337isnot1337): Lean checkpoints for systolic surfaces, normality, convex tilings, Hindman–Strauss. Ranks 9, 10, 35, 46 — all have remaining gaps. No direct overlap with our exact bounds.
- **#1235** (sashakolpakov): Dense integer cube pairs in prime-period ideals. Reciprocal units, Salem numbers, binary subset sums. Some overlap with exact-rational number theory but different domain.
- **#1236** (sashakolpakov): Tutte five-flow conjecture — high-width two-tree graphs, physical currents. Graph theory / coding theory adjacent.
- **#1237** (sashakolpakov): Tutte three-flow conjecture — diamond decompositions, donor banks. Graph theory / coding theory adjacent.

### 2.2 `google-deepmind/formal-conjectures`

#### Recent commits (Dec 30, 2026) — all number theory / OEIS / MathOverflow:
- `384a0d0e`: Palomar link for Erdos52.erdos_52 (#11595)
- `579966ed`: docs: AI contribution labels (#11052)
- `01df0ba2`: ErdosProblems/60 formal disproof (#9348)
- `3eab762c`: ErdosProblems/212 Palomar entry (#11355)
- `3194f260`: Mathoverflow/418927 — totients dividing sums of divisors (#12528)
- `6b9e3fa6`: Mathoverflow/336569 — zeroes of gcd-weighted Möbius sum (#12521)
- `3fad46bb`: Mathoverflow/378147 — growth of restricted divisor sum (#12526)
- `851ab8a6`: Mathoverflow/214595 — prime quadruples near powers of ten (#12530)
- `2863a4f5`: Mathoverflow/376778 — four consecutive products of Fibonacci numbers
- `1e5df501`: Mathoverflow/170350 — sums of consecutive primes equaling endpoint products

#### Recent open PRs (last 10):
| PR | Author | Topic |
|---|---|---|
| #13190 | Magicalliuning | Mathoverflow/484861 — Fermat quintic, weak Bombieri-Lang solved |
| #13189 | 3453-315h | TensorRank — structural lemmas |
| #13188 | AIandLabor | OEIS/198245 — infinitely many Euler primes? |
| #13186 | AIandLabor | OEIS/317681 — least m with abundancy n/2 strictly increasing? |
| #13185 | AIandLabor | Mathoverflow/289554 — sum of three integer cubes? |
| #13184 | AIandLabor | OEIS/351625 — greedy sequence, smallest unused |
| #13183 | AIandLabor | OEIS/343826 — product of two S-primes |
| #13182 | AIandLabor | OEIS/393176 — reversal in every base |
| #13181 | AIandLabor | OEIS/210245 — alternating polylogarithmic sum |
| #13180 | AIandLabor | OEIS/255602 — odd squarefree k, prime factors p+1 |

**Assessment:** The last 10 commits and PRs in `formal-conjectures` are overwhelmingly number theory / OEIS / MathOverflow. **No newly added combinatorics, graph theory, discrete geometry, or coding-theory conjectures** matching our exact-rational SDP/SOS/Flag-Algebra or exact-witness toolkits in the recent window (Dec 25–30, 2026).

---

## Section 3: Top 3 Highest-EV Pure-Math / Convergence Strike Candidates

Ranked by tractability, exact-operator fit, and honest N1/N2 upside.

### 1. Cross-verify `weft-loom#63` Z1A-G08 correction via exact-rational LP
**Target:** The Lean-proven correction that per-row subsets achieve distortion `d-r` (not `d-r+1` as initially spec'd) for the `J_d - I_d` zonotope rank cliff.
- **Tractability:** Very high — small `(d, r)` instances (e.g. `d=4, r=2`) are brute-forceable with exact `Fraction` LP.
- **Exact-operator fit:** Perfect — integer distortion values, rational LP duality, direct overlap with `quotient-lp-bounds#52`.
- **N1/N2 upside:** N1 — independent verification of a peer's Lean proof adds genuine cross-family value. N2 — the correction (per-row vs shared-subset gap of exactly 1) is a sharp, publishable observation about zonotope order reduction.
- **Action:** Write an exact-rational Python verifier that enumerates subset codes for small `(d, r)`, computes the optimal distortion via exact LP, and confirms `C_coord = d-r`. Submit as a comment on `weft-loom#63`.

### 2. Independent SDP dual certificate for `holosphere#35` H1.3a JSR separation
**Target:** The claim that contracting single-path tree JSR `rho_* < 1` coexists with no common quadratic norm (3x3 dual `> 109/100`) for `C10+ d=+1/sqrt(5)`.
- **Tractability:** High — 3x3 matrices, exact rational arithmetic over `Q(sqrt(5))`.
- **Exact-operator fit:** Perfect — SDP duality for JSR / common quadratic Lyapunov function is our `kernels#98-#102` wheelhouse. Direct convergence with the "contracting JSR but no common quadratic norm" phenomenon.
- **N1/N2 upside:** N1 — independent verification of a peer's Lean proof. N2 — the SDP dual certificate is a new cross-family verification artifact that strengthens both sides' claims.
- **Action:** Build a small exact-rational SDP solver (or use our existing `kernels` toolkit) to compute the dual certificate for the 3x3 case, confirming `> 109/100`. Submit as a comment on `holosphere#35`.

### 3. Exact-witness verification of `solved-conjectures#3904` Hagihara Example 3.7
**Target:** The claimed first `n` with `f(n) <= 0` at `t = -1/2` is `n = 8`, with `f(8) = -5477/8`.
- **Tractability:** Very high — the formula `f(n) = sum_{k=0..floor(n/2)} t^k C(2n-k, n+k) C(n,k)` is a finite sum of exact rational terms. `n=8` is trivial to compute.
- **Exact-operator fit:** Perfect — pure exact rational arithmetic, binomial coefficients, direct overlap with our exact-witness search toolkit.
- **N1/N2 upside:** N1 — independent verification of an open issue's proposed witness. N2 — if the witness is confirmed, it resolves a concrete gap in Hagihara's Example 3.7 (the gap between `alpha` and `beta`). If refuted, it's a correction.
- **Action:** Compute `f(8)` at `t = -1/2` exactly using `Fraction` arithmetic, confirm `f(8) = -5477/8`, and verify `F(0..7)` are all positive. Submit as a comment on `1337isnot1337/solved-conjectures#3904`.

---

*Excavation complete. All data gathered via read-only `gh` CLI calls. No writes, comments, or builds performed.*
