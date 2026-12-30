# CONJECTURES WAVE 3 — T^0 DOSSIER

Reconnaissance timestamp: 2026-12-30T19:11Z (UTC). Strictly read-only: zero repo edits, zero GitHub comments/PRs, zero external writes. All GitHub data fetched via `gh issue view` / `gh pr list` / `gh api`; arXiv source fetched to a temp cache dir and deleted before exit.

---

## Section 1 — H4-clean pure mathematics (for proof workers)

### 1.0 Open-PR collision check (repo `1337isnot1337/solved-conjectures`)

Open PRs at fetch time (4 total): **#3792** (Lean checkpoints, geometry), **#1237**, **#1236**, **#1235** (flow/current counting). None of them targets **#3519, #3494, #1336, #337, or #599**. **ZERO collision confirmed.** (The publication PR for #3494, #3531, is already merged — it does not appear in the open list.)

---

### 1.1 PRIORITY #1 — Issue #3519 + tracker #3494 + paper arXiv:2602.01692v3 (Huang–Rao)

**Issue #3519** — state: OPEN, comments: 0, labels: none, updatedAt: 2026-12-27T16:49:05Z.
Title: "Huang–Rao Question 5.1 follow-up — does the gap of three work for every rank?"

Verbatim body:

> This is the remaining part of [Huang and Rao, Question 5.1](https://arxiv.org/pdf/2602.01692v3#page=12). The [existence tracker](#3494) records the proof for every sufficiently large `k` and every `n ≥ 2k+2`. That argument has no explicit starting rank.
>
> Does every intersecting family of `k`-sets on `n ≥ 2k+3` points have at most `k+1` points of degree strictly greater than `C(n-2, k-2)`? Here `k ≥ 2` is arbitrary. [Examples 5.2–5.4] rule out a universal gap of two. [Frankl and Wang, Theorem 1.9] covers `n ≥ 3k²` for each `k`. The [eventual bound] leaves at most finitely many pairs to check but does not identify them.
>
> This follow-up is open for a separate claim. It tracks the optimal universal gap within the same problem. No second catalogue entry is proposed.

Restated in clean notation: for every `k ≥ 2` and every `n ≥ 2k+3`, every intersecting family `F ⊆ C([n],k)` satisfies `d_{k+2}(F) ≤ binom(n-2, k-2)` (equivalently: at most `k+1` points have degree `> binom(n-2,k-2)`). This is the **universal gap-of-three** claim, with no "sufficiently large k" qualifier.

**Tracker #3494** — state: CLOSED (resolved and published), updatedAt: 2026-12-28T04:04:31Z.
Title: "Huang–Rao Question 5.1 on the (k+2)-nd largest degree in intersecting families". What it proved (per its closing comments):

- An **absolute additive gap M exists**: there is an absolute integer M such that for all `n ≥ 2k+M`, every intersecting family satisfies `d_{k+2}(F) ≤ binom(n-2,k-2)`.
- **Sharp eventual threshold**: for every sufficiently large `k`, the bound holds for all `n ≥ 2k+2`. At `n = 2k+1` the bound fails (counterexample constructed; the paper's example covers odd `k`, the proof's example covers both parities for large `k`).
- Combined with Frankl–Wang (bounded `k`) this yields the absolute-`M` assertion. The proof gives **no explicit starting rank**.
- Publication: merged via PR #3531, commit `721bd5c6e52ffbc40a1a9c5e00a3086fa5f54944`; proof file `results/intersecting-family-degree/PROOF.md`, SHA-256 `129f1aa72250c2258a23e9f33f04ce406975b4319e97877850cbd61c49feab7c`; review record at `results/intersecting-family-degree/REVIEW.md`. Two independent full readings found the argument sound. No formal verification is claimed.
- The **all-ranks gap-of-three** question remains open as #3519.

**Paper: Huang & Rao, "On the ℓ-th largest degree of an intersecting family", arXiv:2602.01692v3 [math.CO] (21 Apr 2026).**

Definitions (verbatim from §1):
- `[n] = {1,...,n}`; `C([n],k)` = family of all `k`-element subsets of `[n]`.
- `F` is **t-intersecting** if `|A ∩ B| ≥ t` for all `A,B ∈ F`; **intersecting** = 1-intersecting; `F ⊆ C([n],k)` is a **k-uniform t-intersecting family**.
- **Degree**: `d_i(F) := |{A : i ∈ A ∈ F}|`; degrees ordered `d_1 ≥ d_2 ≥ ... ≥ d_n`.
- Erdős–Ko–Rado: for `n ≥ 2k`, `|F| ≤ binom(n-1,k-1)`, equality exactly for the 1-star. In a 1-star the center has degree `binom(n-1,k-1)` and every other point has degree `binom(n-2,k-2)`.

**Question 5.1 (VERBATIM):**

> Can we find a constant M such that for every `n ≥ 2k+M`, every intersecting family `F ⊂ C([n],k)` satisfies `d_{k+2}(F) ≤ binom(n-2, k-2)?` In particular, is `M = 3` already sufficient?

**Theorems already proved in the paper:**
- **Theorem 1.1 (Huang–Zhao 2017):** if `n > 2k` and `F` is intersecting k-uniform, then `d_n(F) ≤ binom(n-2,k-2)`.
- **Theorem 1.2:** if `n ≥ 2k+1` and `F` is intersecting k-uniform, then `d_{2k+1}(F) ≤ binom(n-2,k-2)` (confirms the Frankl–Wang conjecture).
- **Theorem 1.4:** there is an absolute constant `C = 12` such that for sufficiently large `k` and `n > Ck`, every intersecting family `F ⊂ C([n],k)` satisfies `d_{k+2}(F) ≤ binom(n-2,k-2)`.
- **Theorem 1.6:** for any `ε`, there is `C_ε` such that for sufficiently large `k`, `εk ≤ ℓ ≤ k+1`, `n > C_ε k`: `d_{ℓ+1}(F) ≤ binom(n-2,k-2) + binom(n-ℓ-1, k-ℓ)`.
- **Frankl–Wang:** for `n > 6k-9`, `d_{2k+1}(F) ≤ binom(n-2,k-2)`; moreover for `t`-intersecting families, `n > binom(t+2,2)·k²` implies `d_{k+2}(F) ≤ binom(n-t-1,k-t-1)`; they conjectured a linear range `n > c·k·t`. Issue #3519 cites their Theorem 1.9 (arXiv:2511.15508v1) as covering `n ≥ 3k²` for each `k` (the `t=1` case).

**Sharpness examples (why the index `k+2` and the gap matter):**
- **Example 1.3 (Hilton–Milner):** `F = {{2,...,k+1}} ∪ {all k-sets containing 1 and meeting {2,...,k+1}}` gives `d_1 = binom(n-1,k-1) − binom(n-k-1,k-1)` and `d_2 = ... = d_{k+1} = binom(n-2,k-2) + 1`. So `d_{k+1} ≤ binom(n-2,k-2)` is impossible; index `k+2` is best possible.
- **Examples 5.2–5.4 rule out a universal gap of two (M=2)** at `n = 2k+2`:
  - `(k,n) = (4,10)`: `F = C([6],4) ∪ {A ∪ {b} : A a block of a 2-(6,3,2) design, b ∈ {7,8,9,10}}`; `d_6 = 30 > 28 = binom(8,2)`.
  - `(k,n) = (5,12)`: all 5-subsets of [12] containing at least one triple of a Fano plane on [7]; `d_7 = 125 > 120 = binom(10,3)`.
  - `(k,n) = (7,16)`: construction from the unique 2-(6,3,2) design on [6]; `d_9 = 2023 > 2002 = binom(14,7)`.
  - Also at `n = 2k+1` for odd `k ≥ 3`: all `k`-sets meeting `[k+2]` in at least `(k+3)/2` points give `d_{k+2}(F) > binom(n-2,k-2)`.

**Exact open range for #3519 (gap of three, every rank):**
The bound `d_{k+2}(F) ≤ binom(n-2,k-2)` for `n ≥ 2k+3` is currently covered only by:
1. #3494's eventual result — sufficiently large `k`, `n ≥ 2k+2` (no explicit starting rank); and
2. Frankl–Wang Theorem 1.9 — `n ≥ 3k²` for each fixed `k`.

Hence the open set is: all `k ≥ 2` with `2k+3 ≤ n < 3k²`, minus the (unidentified) sufficiently-large-`k` region of #3494. Concretely the smallest open pairs include:

| k | open n (gap 3) | covered by Frankl–Wang from |
|---|---|---|
| 2 | n ≥ 7 (FW covers n ≥ 12) | n ≥ 12 |
| 3 | n = 9 … 26 | n ≥ 27 |
| 4 | n = 11 … 47 | n ≥ 48 |
| 5 | n = 13 … 74 | n ≥ 75 |
| 7 | n = 17 … 146 | n ≥ 147 |

(At `n = 2k+2` the bound fails for `(k,n) ∈ {(4,10),(5,12),(7,16)}` by Examples 5.2–5.4, so gap three genuinely requires `n ≥ 2k+3` there.)

**Attack surfaces for #3519:**
- **Exact finite computation:** `k=3, n=9` — only `binom(9,3) = 84` triples; maximizing the 5th-largest degree over intersecting 3-uniform families on [9] is a finite exact rational LP / exhaustive shifting-reduced enumeration. Likewise `k=4, n=11` (`binom(11,4) = 330` quadruples) and `k=4, n=12`. Closing all small `k` at `n = 2k+3` by exact computation plus an exact induction on `n` (deletion of a point outside the high-degree set, à la the #3494 proof's deficit-counting method) could close entire infinite families or lower the `n`-threshold.
- **Combinatorial shifting + exact induction:** the #3494 proof already concentrates degree excess at one point via covariance/disjointness-spectrum estimates (Kruskal–Katona on exceptions, Das–Tran theorem, O'Donnell–Wimmer Corollary 1.2); making its starting rank explicit, or pushing the same deletion/counting argument through `m = n-2k = 3` for all `k`, is the shortest path to the full all-ranks statement.
- **Exact rational LP/SDP:** degree sequences `(d_1,...,d_n)` of intersecting families satisfy linear constraints from EKR-type bounds and Kruskal–Katona shadow inequalities; for fixed small `(k,n)` the feasibility LP is exactly solvable in rational arithmetic.

**Foundation-0/math0 prior-art check:** no local checkout exists under `$HOME/Projects/expedition/`. GitHub code search on `Foundation-0/math0`: `intersecting` → 53 hits (none on EKR degree problems; hits are unrelated, e.g. girth-five graphs, causal DAGs); `Hilton` → 0; `Ko-Rado` → 0; `Frankl` → 13 hits (union-closed / restricted-addition material — Frankl's union-closed conjecture, a different problem); `Kneser` → 19; `Poulsen` → 0; `Grimm` → 1. **No existing extremal set-theory / Erdős–Ko–Rado / Hilton–Milner / Frankl–Wang degree files.**

---

### 1.2 PRIORITY #2 — Issue #1336: Jeśmanowicz' conjecture, residual `4 | mn` sector

State: OPEN, comments: 0, label: `research`, updatedAt: 2026-12-19T18:21:58Z.
Title: "Jeśmanowicz' conjecture: residual 4 | mn sector remains open"

Verbatim statement:

> Jeśmanowicz' conjecture asserts that for coprime integers m>n of opposite parity, the primitive Pythagorean triple `(a,b,c) = (m²-n², 2mn, m²+n²)` has no positive-integer solution of `a^x + b^y = c^z` other than `(x,y,z) = (2,2,2)`.

Audited status (verbatim key points):

> The 2017 Bulletin of the Australian Mathematical Society paper proves the conjecture under the substantial hypotheses `4 ∤ mn` and `y ≥ 2`, but does not cover the remaining `4 | mn` sector. A 2018 Baker-method paper gives further conditional regions (including a size-ratio region when `mn ≡ 2 mod 4`), again not a uniform proof.

> The next rigorous target is a uniform exclusion theorem for the residual `4 | mn` sector, with all three exponents positive and without a hidden size or bounded-parameter hypothesis.

Reference URLs (clean list):
- 2017 theorem: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F2E32BAAA0243B4FCF716AA413DD2175/S0004972717000107a.pdf
- Baker-method partial result: https://arxiv.org/abs/1811.00654
- 2020 exceptional-solutions analysis: https://arxiv.org/abs/2010.07705
- 2021 non-primitive note: https://arxiv.org/abs/2102.10921
- Formalization tracking issue (statement only): https://github.com/google-deepmind/formal-conjectures/issues/7626

---

### 1.3 PRIORITY #3 — Issue #337: Grimm's conjecture

State: OPEN, comments: 0, labels: none, updatedAt: 2026-11-24T07:47:29Z.
Title: "Grimm's conjecture"

Verbatim body:

> Research on Grimm's original universal prime-representative conjecture for consecutive composite runs. No resolution found in primary work checked; the claimed earlier full proofs have specific unsupported steps. No counterexample is claimed.
>
> Structural partial: all semiprimes in an interval of width `< 4√N+4` starting at N have distinct prime representatives (for all sufficiently large N, including even semiprimes). On slightly larger square-root scales, explicit minimal Hall-deficient semiprime sets exist but have intervening primes. For actual runs, a wholly semiprime Hall witness would force a prime-free consecutive-square interval. Proof and exact prior-claim audit will go on `research`.

Key parameters: interval width bound `4√N + 4`; Hall-deficient semiprime sets on square-root scales; reduction of the full conjecture to excluding prime-free consecutive-square intervals.

---

### 1.4 BONUS — Issue #599: Kneser–Poulsen conjecture

State: OPEN, comments: 0, labels: none, updatedAt: 2026-11-25T00:10:50Z.
Title: "Kneser–Poulsen conjecture"

Verbatim body:

> The original union conjecture states that any pairwise expansion of finitely many labeled centers in Euclidean space weakly increases the volume of the union of congruent balls. The modern union formulation permits unequal fixed radii. The partial work here targets the union statement in all dimensions and with arbitrary cardinality.
>
> The 2026-11-25 UTC primary-source screen found no unrestricted resolution. Bezdek and Connelly establish the planar case, and Gorbovickis proves a bounded triple-incidence criterion for the union statement. Aishwarya and Li's 2026 version 2 recovers known cases by Gaussian convolution. Cheng, Tan and Zheng construct expansions requiring twice the endpoint dimension for an everywhere monotone motion, so a uniform two-extra-dimension motion cannot be assumed.
>
> I'm checking a wall-local extension of Gorbovickis's method. The proposed criterion uses the joint affine rank of the balls capable of influencing each power wall. An additional test uses radial convexity when the wall's halfspaces impose lower bounds along rays from its radical foot. The unrestricted conjecture remains open and priority for any new partial result is provisional.

Reference URLs (clean list):
- Poulsen, Problem 10: https://geodesic.mathdoc.fr/item/MS2_1954__2_165557/
- Kneser: https://doi.org/10.1007/BF01900510
- Modern formulation: https://arxiv.org/abs/math/0108098
- Gorbovickis: https://cdm.ucalgary.ca/article/download/62082/46716/177471
- Aishwarya and Li: https://arxiv.org/abs/2609.07041v2
- Cheng, Tan and Zheng: https://arxiv.org/abs/1107.0140

---

### 1.5 Crackability ranking (exact computation / exact algebra / SDP)

| Rank | Target | Why |
|---|---|---|
| 1 | **#3519** | Smallest open cases are finite exact computations: `k=3,n=9` (84 triples) and `k=4,n=11,12` (330/495 quadruples) are exactly solvable by rational LP or shifting-reduced exhaustive enumeration of degree sequences under Kruskal–Katona/shadow constraints. An exact induction on `n` (deletion outside high-degree vertices + deficit counting, the #3494 method) could close entire infinite families or lower the threshold. Best crackability of the four. |
| 2 | **#337** | Hall-deficient semiprime sets are finite objects; exact search over bounded `N` can extend the structural partial result (width `< 4√N+4`) and test the prime-free consecutive-square reduction. Universal statement still resists, but bounded exact computation yields real partial progress. |
| 3 | **#1336** | Exact algebra (Baker-type lower bounds, p-adic methods) but the residual `4 \| mn` sector requires a uniform exclusion over all coprime opposite-parity pairs — no known finite computation or SDP crack; deep transcendence machinery needed. |
| 4 | **#599** | Geometric/SDP territory: planar case already known (Bezdek–Connelly); arbitrary dimension and cardinality open; Cheng–Tan–Zheng obstruction rules out uniform two-extra-dimension motions. Hardest for exact computation. |

---

## Section 2 — User Request #80 portal coverage check (zero-drop verification)

| # | Portal URL | Status | Evidence |
|---|---|---|---|
| 1 | `https://arxiv.org/html/2612.39689v1` | **COVERED** | `cartography/frontier_portals.md` LPI-427 (line 7187, 2026-12-30T03:40Z): Zhou/Liu/Suzuki, "Gradient Descent is Optimal for Nonconvex Optimization when d≥7"; HTML/PDF/txt SHA-256 recorded; DOMAIN_CLASS `PURE_MATH_PHYSICS_H4_CLEAN`. Wave-sync table: **COMPLETED** via Foundation-0/math0#500 @ `e431540c`. Receipt: `scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/GD_HOP4_MATH0_SHIP_RECEIPT.md` (verified on disk). |
| 2 | `https://github.com/evaccorp/spinor_loop_transformer/blob/main/spinor_loop_transformer.pdf` | **COVERED** | `frontier_portals.md` LPI-427 (line 7192): commit `0430bbc2…`, PDF SHA-256 `6905849a…` (101 pp.), issue#1+gist recorded; DOMAIN_CLASS `ML_NO_CLAUDE`. Wave sync: **PARTIAL** via Moissanite-Labs/weft-loom#92. Receipt: `scratch/sprint_dec24/codex_ultra_blitz_dec29/astra09_signed_precond_align_gpu/ASTRA09_WEFT_PR_SHIP_RECEIPT.md` (verified on disk). |
| 3 | `https://github.com/evaccorp/HexODE` | **COVERED** | `frontier_portals.md` LPI-427 (line 7193): commit `e62e94ab…`, weights verified vs in-repo `SHA256SUMS.txt`, README SHA-256 recorded; DOMAIN_CLASS `ML_NO_CLAUDE`. Wave sync: **PARTIAL** via weft-loom#92 (signed gyroscopic preconditioning shipped; smooth-alignment follow-up open). Same receipt path as #2. Author-graph DAG: `scratch/sprint_dec24/codex_ultra_blitz_dec29/portal_dec30_evaccorp_jugendtraum/raw/outbound_links_dag.json` (verified on disk). |
| 4 | `https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf` | **COVERED** | `frontier_portals.md` LPI-425 (line 7093, 2026-12-29T13:35Z) and LPI-427 (line 7194): SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0` (69 pp.), byte-identical to prior harvest; DOMAIN_CLASS `PURE_MATH_PHYSICS_H4_CLEAN`. Wave sync: **COMPLETED** via Foundation-0/math0#501 @ `c011b14e` (Footnote 6 × constantterm/gln bedrock). Receipt: `scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/OPUS18_MATH0_SHIP_RECEIPT.md` (verified on disk). |

**Zero-drop verdict: 4/4 portals COVERED.** No UNEXCAVATED portals.

**Issue #3904 comment status:** YES — one new reply arrived since 19:00Z. Comment by `ahrazzle` at **2026-12-30T19:04:33Z** (issue still OPEN, updatedAt 19:04:33Z): claims a complete, unconditional proof closing the gap for all real `t < α`, where `α = -0.15064425142615...` is the unique negative root of `p(t) = t³ - 24t² + 3t + 1`, for `f(n,t) = Σ_k t^k C(2n-k, n+k) C(n,k)` (Hagihara's Example 3.7, arXiv:2611.10920), via the identity `p(t) - 27t² g(w,t) = (3tw + 1 + t)² (1 + t - 6tw)` with `g(w,t) = 2tw³ + (1+t)w² - 1`, Lagrange–Bürmann inversion, Pringsheim's theorem, plus Theorems B (exact radius `R(t)`) and C (order-3 polynomial recurrence certificate). Full proof and verifiers referenced at Foundation-0/math0 PR #511. (Summary only; not independently verified in this recon pass.)

---

## Cleanup confirmation

`$HOME/.cache/pr_stage/conjectures_t0_fetch/` (contained `hr_2602.01692v3.html` and extracted text) has been **deleted**. No other temp artifacts were created. This dossier is the only file written.
