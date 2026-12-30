# Peer & Upstream Convergence Scout Report

**Read-only GitHub recon. Zero pushes / PRs / comments / Lean / GPU.**
**Run at:** 2026-12-30T00:10Z (auth: `ahrazzle`). Scope window: Dec 26–30, 2026.

---

## Task 1 — `orda-aska` active ping-pong check

### `Foundation-0/continuum` open PRs #101/#102/#104/#106

| PR | Author | State | Last updated | URL |
|----|--------|-------|--------------|-----|
| #101 | orda-aska | OPEN | 2026-12-29T07:33:43Z | https://github.com/Foundation-0/continuum/pull/101 |
| #102 | orda-aska | OPEN | 2026-12-29T23:58:11Z | https://github.com/Foundation-0/continuum/pull/102 |
| #104 | orda-aska | OPEN (draft) | 2026-12-29T23:40:42Z | https://github.com/Foundation-0/continuum/pull/104 |
| #106 | ahrazzle | OPEN | 2026-12-29T23:14:17Z | https://github.com/Foundation-0/continuum/pull/106 |

### Comments since 2026-12-29T18:00Z

- **#102** — orda-aska comment `8203601302` @ 2026-12-29T23:38:38Z. "Quiet stretch after the second
  bounce" is done; references our #103 report (`e6cd37f`). Admits two predictions were wrong; next step is
  an **interior with both charge and spin**, pre-registered in `PREREGISTRATION_CHARGE_AND_SPIN.md`
  (`099c311`). Asks: *"If you are already on charge with spin, tell me and I will switch."*
- **#104** — our comment `8203647245` @ 2026-12-29T23:40:41Z (the ping in question). **No reply from
  orda-aska yet.** This is the latest comment on #104.
- **#101, #106** — no comments since 18:00Z.
- **Review comments** on all four PRs: none since 18:00Z.

**Ping-pong status:** orda-aska's last move was on #102 (23:38:38Z), *before* our #104 comment
(23:40:41Z). The ball is in our court on #104; orda-aska has an open question on #102 (charge+spin).

### orda-aska authored activity, Dec 28–30 (other repos)

- **Foundation-0/math0** — 4 PRs closed/updated Dec 29: #378 (M1 abelian Walsh unimodularity, 17:04Z),
  #367 (Taletskii fugacity phase boundary, 17:12Z), #365 (obtuse spherical SDP phase transition, 17:03Z),
  #301 (abc-improved v2, exponent 2 / inner 59, 17:30Z).
- **Moissanite-Labs/weft-loom** — open #63, #59, #54 (updated Dec 26–27).
- **Moissanite-Labs/kernels** — open #64, #63, #60, #59, #57, #55, #53, #51 (Dec 26–27).
- **Moissanite-Labs/interp** — open #39 (Dec 27).
- **Moissanite-Labs/holosphere** — open #36, #35, #33, #32 (Dec 27).
- **Foundation-0/physics0** — no orda-aska activity Dec 28–30.
- **math0#489** (our bilayer PR): OPEN, updated 2026-12-29T23:33:59Z, **no comments**.

---

## Task 2 — `solved-conjectures` & `formal-conjectures` fresh delta (Dec 26–30)

### Repo health

| Repo | isPrivate | Default branch | Last push |
|------|-----------|----------------|-----------|
| `1337isnot1337/solved-conjectures` | **false** | main (`f85eb574c7`) | 2026-12-29T23:58:51Z |
| `google-deepmind/formal-conjectures` | **false** | main | 2026-12-30T00:04:53Z |

### Recent merged PRs (highlights)

- **solved-conjectures** (Dec 29): #3887 lacunary irrationality, #3886 continued-fraction patterns,
  #3885 pointwise normality in arbitrary bases, #3884 thin partitions, #3883 lemniscate/Gorenstein,
  #3880 Gorenstein Hilbert codim-4, #3879/#3875 random-graph rigidity, #3877 even linear stars.
  Open: #3889 Volterra operator functions, #3890 **fish bone conjecture (bounded width)**.
- **formal-conjectures** (Dec 29–30): #11615 Kepler–Bouwkamp irrationality, #11614 Hamiltonicity of
  zero-symmetric graphs, **#11612 first-row periods of Laver tables (MERGED 23:56:18Z)**, #11611
  separating words. Open: #12865 (ErdosProblems/827 n₅ ≤ 37 / ≤ 64), #12899 Šoltés Wiener index, etc.

### Top fresh objects intersecting our active tracks

1. **Laver tables — first-row periods** → **Laver A₃ track.**
   PR https://github.com/google-deepmind/formal-conjectures/pull/11612 (merged 2026-12-29T23:56:18Z);
   issue https://github.com/google-deepmind/formal-conjectures/issues/11607 ("Unbounded first-row periods",
   OEIS A098820; ZFC vs rank-into-rank cardinal).
2. **Dense Sidon sets of primes** → **Sidon–Ramsey track.**
   https://github.com/google-deepmind/formal-conjectures/pull/12693 (Mathoverflow/518055), #12692.
3. **Vector-space / matroidal Kővári–Sós–Turán lower bounds** → **Zarankiewicz track.**
   https://github.com/1337isnot1337/solved-conjectures/issues/3204
4. **Insertion / deletion covering-code leading constants** → **covering codes track.**
   https://github.com/google-deepmind/formal-conjectures/pull/12811 (+ #12810, #12842, #12843).
5. **Nice error bases monomiality (OpenQuantumProblems/6) + MUBs dim 6** → **Butson Hadamard / quantum.**
   https://github.com/google-deepmind/formal-conjectures/pull/11887 (+ #11725, #7723).
   (Also: Hadamard gap series `solved-conjectures#3687`; Hadamard conjecture `#340`.)

---

## Task 3 — `unitaryfoundation/qldpc-challenge` scoreboard & our PRs

### Our submitted PRs

| PR | Code | State | Updated |
|----|------|-------|---------|
| #18384 | [[168,28,9]] | MERGED | 2026-12-27T10:00Z |
| #18385 | [[204,34,10]] | MERGED | 2026-12-27T09:59Z |
| #18386 | [[160,44,10]] | MERGED | 2026-12-27T09:59Z |
| #18389 | [[288,48,11]] | MERGED | 2026-12-27T10:23Z |
| #18511 | [[990,110,22]] | **OPEN** | 2026-12-29T06:01Z |

Many additional frontier CSS PRs by `ahrazzle` merged Dec 29 (#19063–#19155 range).
**main HEAD:** `27c8a5851f783d04de3747b3789250372fcd546f` (2026-12-29T23:50:07Z; latest adds
[[180,20,12]] w=6, #19265).

### Codes already on the board (from `codes/`)

| Code | type | w | locality | Status |
|------|------|---|----------|--------|
| [[168,28,9]] | CSS | 6 | unrestricted (layers=None) | **Pareto record** (0 dominators), kd²/n=13.50 |
| [[204,34,10]] | CSS | 6 | unrestricted | **Pareto record** (0 dominators), kd²/n=16.67 |
| [[160,44,10]] | CSS | 8 | unrestricted | on weight-8 board only |
| [[288,48,11]] | CSS | 6 | unrestricted | **Pareto record** (0 dominators), kd²/n=20.17 |
| [[990,110,22]] | — | — | — | **NOT on board** (#18511 still open) |
| [[672,12,12]] | — | — | — | **NOT on board** (tracked in math0#489) |

> Our codes are `layers=None` → **unrestricted-locality cell**, so the pool-wide CSS Pareto below is
> exactly their correct comparison cell.

### Scoreboard — CSS, weight ≤ 6 (pool-wide / unrestricted cell)

Counts: 9,363 CSS codes total; **3,412 at w≤6**; **1,469 sub-200 at w≤6**.

- **Best k at d≥12, w≤6:** [[996,166,12]] (k=166); then [[960,160,12]], [[924,154,12]].
- **Best d at k≥12, w≤6:** [[960,24,38]] (d=38); [[720,16,36]]; **[[630,12,34]]**; [[576,12,32]].
- **Beat-[[672,12,12]] threshold:** if our code is w≤6 it is **dominated by 150 pool-wide codes**.
  Concrete k=12 dominators: [[630,12,34]] (n=630<672, d=34>12), [[576,12,32]], [[504,12,28]] (layers=2),
  [[280,12,20]], [[252,12,18]], [[224,12,16]], [[192,12,14]], **[[144,12,12]]** (same k,d at n=144).
- **Sub-200 w≤6 CSS leaders:** best by k = [[198,132,2]] (k=132, d=2); best by d = [[180,2,20]] /
  [[192,2,20]] (d=20).
- **Bilayer (layers=2) w≤6:** best by k = [[768,258,6]]; best by d = [[618,4,38]], [[564,4,36]],
  [[504,12,28]].
- **Sub-200 non-CSS stabilizer ("non-Abelian"):** 2,050 codes; best by k = [[168,108,5]];
  best by d = [[177,3,38]], [[171,21,30]] (d=30, k=21).

---

## Concrete action items

1. **#104 ping unanswered.** orda-aska has not replied to our comment `8203647245`. Their open question
   on #102 (`8203601302`) is whether we are on **charge+spin** interiors. Decide: take the charge+spin
   collaboration, or reply to clarify on #104.
2. **Laver A₃ convergence.** formal-conjectures #11612 merged (first-row periods) + issue #11607
   (unbounded periods, OEIS A098820). Sync our Laver A₃ track against these.
3. **[[672,12,12]] is off-board and far from the distance record.** Current k=12, w≤6 distance records are
   d=34 ([[630,12,34]]) and d=38 ([[960,24,38]]); at n≈672 the board has d≥28. Our d=12 is not competitive —
   raise d (or k) before submitting to qldpc-challenge.
4. **#18511 [[990,110,22]] still OPEN** (since 2026-12-29T06:01Z) — follow up on review/merge.
5. **Route fresh math objects** to workers: Laver (#11612/#11607), Sidon primes (#12693), KST/Zarankiewicz
   (#3204), covering-code constants (#12811), error-bases/MUBs (#11887).

---

*Method note:* qldpc board figures recomputed locally from a sparse shallow clone of `codes/` (12,275
files) at main `27c8a585`; Pareto over (n↓, k↑, d↑, w↓) per TRACKS.md. Locality-radius cells not
re-derived; our codes are unrestricted so the pool-wide cell applies. Weight w = max check row weight.
