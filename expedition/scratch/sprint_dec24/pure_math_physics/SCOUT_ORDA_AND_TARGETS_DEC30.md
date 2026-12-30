# SCOUT DIGEST — orda-aska Ping-Pong, HF Spherical-Codes v2 Audit, Fresh Pure-Math Targets

Read-only recon, 2026-12-30 ~18:55–19:05 UTC. Cutoff for "new activity": `2026-12-30T17:00Z`.
Zero repo edits, zero external posts. Methods: GitHub PR comments/commits/review-comments + branch commit lists; `hf datasets info` + file download + SHA256 comparison.

## 1. orda-aska Ping-Pong Status (action required: 1 PR)

**FLAG — Foundation-0/continuum#102** (orda-aska, "Entropic Madelung follow-up…"):
- NEW commit `513dc19a` pushed **2026-12-30T18:23:26Z** — "Bridge: settings of the counting runs and a blind test, registered before either is evaluated" — AFTER our last reply (17:53:33Z). **Follow-up required.**
- orda-aska's 17:46:02Z comment (correction re |Ric₃| and L in (0.9, 0.1, 100); "nothing in your results is affected") was already answered by us at 17:53:33Z (constant-K Kerr-Newman evolution, T1–T7 pass).

No follow-up needed (last activity is ours or none since 17:00Z):
- continuum#101 — last activity: our comment 17:53:36Z. No peer action pending.
- continuum#104 — no activity since 2026-12-29T23:40Z.
- continuum#106 — our own PR; our comments 17:53:31Z / 18:26:58Z (fourth-bounce replication `9a87dc4`, arm64 `long double`=binary64 note). No peer comments.
- weft-loom#61 — **404: PR does not exist** (closed/deleted/never existed). Nothing to ping.
- weft-loom#63 — last activity: our x86_64 verification comment 17:47:15Z (44 files SHA256 match). No peer action pending.
- holosphere#35 — last activity: our x86_64 verification comment 17:47:17Z (39 files match). No peer action pending.
- holosphere#36, kernels#51, kernels#56, kernels#64, math0#378 — zero comments/commits after 17:00Z.

New open PRs since 17:00Z (all authored by us, ahrazzle — no peer reply owed yet):
- math0#509 (17:36Z) QEC higher-distance exact-SDP certificates · math0#510 (18:39Z) hypergraph Turán + K4 Ramsey flag-algebra suite · kernels#102 (17:21Z) graph epistemic-gate 256K study.

## 2. HF `ahrazzle/spherical-codes-exact-certificates` vs `Foundation-0/quotient-lp-bounds#52`

- Live PR #52 head: **`8a6970252fce62cd122ed7bcfdbbbf0882359768`** (branch `feat/spherical-codes-exact-3pt-sdp`, last update 16:40:26Z), **52 files** under `studies/spherical-codes-exact-3pt-sdp/`.
- HF dataset: created **2026-12-30T17:02:39Z** (after PR's last update), repo sha `260649e0c2e2085405d59b213e9b2eaa26ab63fe`, **54 files** = the 52 PR files + `LICENSE` + `.gitattributes`.
- Content check: HF `SHA256SUMS` is **byte-identical to PR #52's SHA256SUMS for all 50 hashed study files** (18 certificates, 18 seeds, lp_obstructions.json, scripts, reports). Spot-verified: HF `certificates/b4.json` sha256 `f3edd81b…ba08` = PR #52's listed hash. Only README.md differs — it is the HF dataset-card wrapper and explicitly cites "pull 52 at commit `8a697025…`".
- **UPDATE_NEEDED: NO** — the dataset already contains the full audited 3-point Bachoc–Vallentin SDP suite (18 certs + 11 LP obstructions) at the live PR #52 head. No v2 publish needed.

## 3. Fresh Open Pure-Math Targets (`1337isnot1337/solved-conjectures`)

Scan: 512 open issues; excluded #3904/#3648/#3649/#3658; kept 0-comment / 0-linked-PR issues; **dropped all whose body already carries a claimed answer** (most of the Dec-27 batch — #3644, #3657, #3645, #3643, #3627, #3618, #3609, #3605, #3584, #3654, #3628, #3613, #3612, #3596, #3595, #3593, #3592, #3574, #3558, #3537, #3382, #3616 (refuted), #3415 (refuted), #3591, #3095). Top 5 clean targets:

1. **#3519 — Huang–Rao Question 5.1 follow-up: does the gap of three work for every rank?** (0 comments, 0 PRs, explicitly "open for a separate claim")
   URL: https://arxiv.org/pdf/2602.01692v3#page=12 · tracker: https://github.com/1337isnot1337/solved-conjectures/issues/3494
   Intersecting family of k-sets on n≥2k+3 points: ≤ k+1 points of degree > C(n-2,k-2)? Frankl–Wang covers n≥3k²; the eventual-bound proof leaves finitely many (k,n) pairs unidentified.
   Why crackable: per-(k,n) it is a finite extremal LP/SDP over intersecting families — **exact-rational SDP / Flag Algebras** directly; the residual finite set is exactly the kind of target exact computation finishes.

2. **#599 — Kneser–Poulsen conjecture** (0 comments, 0 PRs; unrestricted statement remains open)
   URLs: Poulsen Problem 10 https://geodesic.mathdoc.fr/item/MS2_1954__2_165557/ · modern formulation https://arxiv.org/abs/math/0108098 · Gorbovickis https://cdm.ucalgary.ca/article/download/62082/46716/177471
   Pairwise expansion of ball centers weakly increases union volume (unequal radii allowed, all dimensions).
   Why crackable: **Kneser-oscillation** / power-diagram (radical-wall) exact-rational SDP; Bezdek–Connelly planar case and Gorbovickis triple-incidence criterion give the foothold; Cheng–Tan–Zheng rules out uniform extra-dimension motions.

3. **#337 — Grimm's conjecture** (0 comments, 0 PRs; no resolution found, earlier claimed proofs have unsupported steps)
   Classic statement: consecutive composite runs admit distinct prime representatives.
   Why crackable: the issue itself frames **Hall-deficient semiprime sets** — Hall-LP / exact-rational SDP duality plus exact computation on semiprime structure can settle the structural cases.

4. **#343 — Erdős–Sierpiński conjecture: infinitude of n with σ(n)=σ(n+1)** (0 comments, 0 PRs; no full resolution claimed)
   URLs: Fatehizadeh–Luca https://arxiv.org/html/2609.04980v1#S5.SS3 · Ford positive-density shifts https://doi.org/10.1093/imrn/rnaa218
   Shift-one case retained as open since 2026-09.
   Why crackable: **analytic combinatorics / sieve** methods (Ford-style positive-density shifts, abundancy-core rational approximation) attack the shift-one gap directly.

5. **#1336 — Jeśmanowicz' conjecture: residual 4 | mn sector** (0 comments, 0 PRs)
   URLs: 2017 Bulletin AMS proof (4∤mn, y≥2) https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F2E32BAAA0243B4FCF716AA413DD2175/S0004972717000107a.pdf · Baker-method https://arxiv.org/abs/1811.00654 · exceptional-solutions https://arxiv.org/abs/2010.07705
   For primitive Pythagorean (a,b,c)=(m²-n², 2mn, m²+n²): a^x+b^y=c^z has no positive solution but (2,2,2); the 4|mn sector is the identified open remainder.
   Why crackable: **algebraic / exact-rational computation** — modular constraints plus exact search over the residual sector; creative telescoping handles the recurrence/parametric side.

Alternates if a slot opens: #301 Tarsi's conjecture (graph decompositions, separator-core lifting partial result), #358 Agrawal/Lenstra–Pomerance prime congruence conjecture.

## 4. math0#54 Tracker Cross-Link Check

**MATH0_54_NEEDS_510_UPDATE: YES.**
- math0#54 body (64,808 chars, updated 2026-12-30T18:41:35Z) and all 47 comments contain **no reference to math0#510** (hypergraph Turán / K4 Ramsey flag-algebra suite) and **no mention of `ahrazzle/hypergraph-flag-algebra-certificates`**.
- The only "510" strings are numeric coincidences (`$510 ≤ m ≤ 565$` in the affine-zpoly study, issuecomment IDs); no `pull/510` or `#510` link exists. No "hypergraph" or Hugging Face dataset links at all.
- The tracker was last touched at 18:41:35Z (our QEC-certificates v2 comment) — #510 (created 18:39Z) is not yet catalogued there.
