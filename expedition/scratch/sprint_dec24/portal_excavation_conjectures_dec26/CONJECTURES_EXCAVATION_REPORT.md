# CONJECTURES EXCAVATION REPORT — SOP-9 + SOP-18 + SOP-19 Cross-Domain Convergence Sweep

**Date:** 2026-12-26 (UTC) · **Operator:** `ahrazzle` (gh authenticated, read-only) · **Mode:** `gh api` + one `--depth 1` clone (R2 only); no history clone, no writes to either repo.
**Env:** `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0` throughout.
**Interposition tool:** `~/Projects/expedition/tools/portal_ingest_interpose.py` against `cartography/epistemic_rag.sqlite` (880-node archive).

---

## 0. Executive summary

Two high-value Lean math/formal-verification repos were excavated full-branch. Both are **extremely active today (2026-12-26)**. Twelve Stage-A→Stage-B bare-operator interpositions were run through the SOP-19 Law-5 gate. **Only 3 of 12 passed with `EXACT_OPERATOR_VERIFIED`** (24 verified convergences total), and they cluster on **sphere packing / distance-graph spectral / spherical-cap discrepancy** — directly convergent with our **SiliQuant / SphereMap / CDQI**, **Foundation-0**, and **Bayt al-Ḥikma (SOP-16)** pillars. Several of our named targets (**Laver/Drápal**, **Taletskii k=4**, **EIM-1**, **HASM**) have **no convergence target** in either repo (honest negative findings, §5).

---

## 1. Repository inventory

| | R1 `1337isnot1337/solved-conjectures` | R2 `google-deepmind/formal-conjectures` |
|---|---|---|
| Default branch | `main` | `main` |
| Created | 2026-11-18 | 2025-05-12 |
| Last push | 2026-12-26T23:14:57Z | 2026-12-26T15:14:45Z |
| Language | Lean | Lean |
| Size | ~368 MB (19,519 files, tree not truncated) | ~20 MB (cloned `--depth 1` → `./r2_formal-conjectures`, 25 MB) |
| Open issues | 473 | 3571 |
| Open PRs | **36** | **≥100** (capped; 3571 open issues) |
| Branches | **4**: `main`, `research`, `review/tutte-growth-sequences-1222`, `review/10-ci-lean-balance` | **41** |
| Merged PRs (last 100 closed) | 98 | many (batched merge waves) |
| Description | "math drop, curated by OpenAI Codex and Cinna Davis" | "A collection of formalized statements of conjectures in Lean" |

---

## 2. R1 `solved-conjectures` — forensic detail

### 2.1 Recent commits (top of last 30, all 2026-12-26)
A heavy single-day merge wave, dominated by "Formalize … in Lean" PRs and Erdős-problem resolutions:

| SHA | Message |
|---|---|
| `1746e9a84c` | Formalize the induced tree result at fixed excess (#3026) |
| `758e16b9fe` | Credit the ordered-crown proof + lemmas for Erdős 23 (#3027) |
| `22551b8b32` | Formalize the symmetric root count results (#3022) |
| `d7efa1f0bb` | Formalize the planar angle distribution results (#3023) |
| `262b281e90` | Formalize the singular radii results (#3024) |
| `7d05420713` | Formalize the rearranged dot product results (#3021) |
| `22e8e8ad5f` | Prove three graph bounds + contacts in translative tilings (#3020) |
| `007f83709e` | Resolve finite coloring bound, longest-run thresholds, reciprocal approximation (#3013) |
| `24d38f4ecf` | Archive three accepted Lean proofs + higher-degree pattern counterexamples (#3018) |
| `c21cf7ce7c` | Disprove the star-number bound + three sharp extremal estimates (#2998) |

**Changed-files samples:**
- `1746e9a84c`: adds `lean/Conjectures/ErdosSaksSosInducedTrees.lean` (+2811), `results/erdos-saks-sos-induced-trees/FORMALIZATION.md`.
- `758e16b9fe`: adds `integrations/mission-proofs/live/erdos-23-vega-dense-triangle-free.lean` (+1020), `…-sparse-crown.lean` (+1097).
- `22551b8b32`: adds `lean/Conjectures/ErdosSymmetricRootCounts.lean` (+699) plus 7 submodules (Balayage/Basic/Below/Cells/Construct/Critical/Inner, ~5.6k lines).
- `22e8e8ad5f`: adds `Def_Prove2MeClawFree.lean`, `Def_Prove2MeTranslativeStar.lean`, `Def_Prove2MeErdosHajnalOrdinalPentagon.lean` + mission dirs.

### 2.2 Open PRs (36) — domain-relevant highlights
- **Fibonacci/golden/Pisot:** `#3006` Fibonacci block repetition Erdős #1100; `#2972` Komornik square-Pisot; `#3000` Alladi–Erdős–Hoggatt additive partitions.
- **Continuum/set-theory:** `#2966` continuum tree graph Erdős–Hajnal–Szemerédi; `#2965` Aharoni–Berger even-cycle blocks.
- **Diophantine/Bohr:** `#2953` Ackelsberg–Richter common-radius Bohr obstruction; `#2955` Ruzsa x+y=kz table.
- **Graph/extremal:** `#3028` line bound finite linear spaces; `#3019` connected residual graph theorem; `#2997` weak delta-system lower bound; `#2994` induced path irregular hosts; `#2989` sharp triangle degree bounds; `#2968` Conforti–Cornuéjols rank-three; `#2973` Erdős 177 entropy threshold necessity; `#2969` Erdős 509 quadratic composition.
- **`research`-branch review PRs:** `#3011` Erdős #677 finite LCM; `#3006` Erdős #1100 Fibonacci; `#3014` parking half-density + reciprocal Airy zeros; `#3015` skew Schur Ehrhart interlacing failure; `#3009` Gao–Gu valuation formula; `#3005` Searles counterexamples even dimensions.

### 2.3 Recently merged PRs (high-value)
`#3004` OEIS A401154 frequency law · `#2947` Blanco Gómez p-adic interpolation obstruction at 5 · `#2958` strong edge coloring deg 5 · `#2978` triangle-free four-thirds bound through deg 28 · `#2987` shifted runner bounds + exact phase radii (Lean) · `#2995` Letac one-light-label gap (Lean) · `#2992` Grekos exception count `h + O(log log log h)` (Lean) · `#2999` Hamiltonian orientation intervals · plus a large "mission definitions" Lean-proof wave (`#2799,#2916,#2915,#2884,#2880,#2871,#2866,#2860,#2818`).

### 2.4 Sibling repos (`1337isnot1337`, public, math-relevant, recently pushed) — SOP-10
`bsd-further` (weak BSD over ℚ, Lean, pushed 12-26) · `erdos-99` (12-23) · `conway-99` (Conway 99-graph, 12-20) · `collatz` (12-18) · `riemann-hypothesis-minimal` / `riemann-hypothesis-solved` / `quasi-riemann` / `alpoge-rh-replay` / `alpoge-lean-deobfuscated` · `integer-factoring` · `integer-mult-bounds` · `matrix-mult-bounds` · `van-der-waerden-refinement` · `catalan-constant` · `sextics` (Hodge) · `3-SAT` · `verifier` · `open-math-agents`. **No new sibling repo created since 2026-12-20** beyond the already-known set; `bsd-further` and `erdos-99` are the freshest math siblings.

---

## 3. R2 `formal-conjectures` — forensic detail

### 3.1 Recent commits (top of last 40)
Batch merge waves on 2026-12-25/26. Highlights:
- `d3dbc6f0a6` **Erdős 69 marked research-solved** [TaTe25] (#10289)
- `e004ce99ff` **KPZ Fluctuation Exponent Conjecture for 2D First-Passage Percolation** (#11423) → `FormalConjectures/Paper/FppFluctuationExponentConjecture.lean`
- `e9793aecb2` Erdős 649 proved inline · `ea21e72f32` Erdős 44 `sidon_set_lower_bound` · `5e47db66e9` Erdős 956 added + proof · `753a3e3fa7` Erdős 1199 formal proof
- `b0e07651a8` **Goldfeld's conjecture** — OpenAI proposed proof recorded (`Wikipedia/EllipticCurveRank`)
- New formalizations: `CayleyGraphHamiltonicity` · `OddGreedyExpansion` (Egyptian fractions) · `DavenportConstantRankThree` · smooth 4D Schoenflies · orientable five-cycle double cover · `PosaSeymourConjecture` · `EnomotoOtaConjecture` · `AanderaaKarpRosenberg` · `SuperEdgeMagicTree` · `MapFolding`
- `0dceb11245` KahnPermanentConjecture `char_two` proved · `3994fe53c0` Erdős 701 Chvátal proof link · `cae27b2d5a` Erdős 643 exact formula n≥2t+1 solved variant

### 3.2 Open PRs (≥100) — highlights
- `#12428` **Moore graph degree 57 `variants.card`** (spectral) · `#12429` Sands–Sauer–Woodrow two_colours · `#12427` Sprouts conjectures · `#12426` Etzion q-analog middle levels
- `#12015` **Counterexample to Ufnarovski–Åhlander conjecture 2** (arithmetic derivative) · `#10545` **Erdős 143 parts.ii is FALSE**
- ~40 `Mathoverflow/*` formalization PRs by `AIandLabor` (Ramanujan τ, primitive roots, exponential Diophantine / Zhi-Wei Sun `#12392`, etc.)

### 3.3 Recently merged PRs — highlights
`#10289` Erdős 69 solved · `#11423` KPZ FPP · `#11678` CayleyGraphHamiltonicity · `#11630` DavenportConstantRankThree · `#11588` five-cycle double cover · `#9819` Erdős 44 Sidon · `#9399` Goldfeld · `#11365` Erdős 620 lower_shearer · `#11361` Gutwirth dim-2 + Shen tournaments · `#11357` Constant 6a bounds · `#11350` KahnPermanent char_two · `#11329` Pósa–Seymour · `#11324` Enomoto–Ota · `#11191` Erdős 701 Chvátal · `#11116` Erdős 643 exact formula · `#11106` SuperEdgeMagicTree.

---

## 4. Stage-A → Stage-B interposition results (SOP-19, Law 5)

Twelve bare-operator texts were submitted to `portal_ingest_interpose.py --json`. Full JSON per item in `./interpose/*.json`. Gate statuses: `EXACT_OPERATOR_VERIFIED` (Law-5 pass) / `CANDIDATE_NEEDS_OPERATOR_PROOF` / `REJECTED_LEXICAL_SMUGGLE`.

### 4.1 Law-5 PASSED — 3 items, 24 `EXACT_OPERATOR_VERIFIED` convergences

**(a) Green 42 — Cohn–Elkies radial Fourier LP sphere-packing bound** → **8/8 verified** + pillar hit `optimization_quantization` (SiliQuant/Weft) via `convex_covering_packing`(lattice, packing) + `minimax_lp_chebyshev`.
Verified archive nodes: Track S24 (Chandrasekhar Exact-Q Operator Quintet) · Track S103 (SOP-9/10 audit of `Foundation-0/exoplanets-frontier`) · repo `Foundation-0/hawking` · Track S84 (K16 interlocking epistemic mesh) · Track S88 (`aletheia_mesh`) · Track S37 (Exact ℤ/ℚ entropy dual-scale smoothing) · PREREG_Q127/Track S259.
→ **Strongest convergence. Direct bridge to SiliQuant / SphereMap / CDQI sphere-packing + Foundation-0.**

**(b) Bukh algebraically-independent distance-graph chromatic disproof** → **8/8 verified**.
Verified nodes: repos `Foundation-0/cave-expedition`, `Foundation-0/hawking`, `Foundation-0/quantum` · Track S79 (Exact Operator & Roofline Laws, 2DSD CSR × `siliquant`) · Track S84 · Track S85 (Exact Structural Mesh Transformations T1..T6) · Mathematical Engine Tomography / Lean 4.36.0.
→ **Strong convergence to Foundation-0 + SiliQuant + spectral/independent-set machinery.**

**(c) Spherical-cap discrepancy / distance-product on S²** → **8/8 verified** — **broadest cross-domain spread**.
Verified nodes: Track S40 (Exact Pure-ℤ/ℚ/𝔽₂[x] Operator) · Pure-Init Lean 4.36.0 Kernel-Checked Certificates · Track S90 (Deep Pure-ℤ/ℚ Lean Exact-Operator Tomography) · Track S91 (Transhistorical K26 Classical-to-Modern) · Track S89 (Islamic Scientific Heritage Corpus Atlas) · **historical_tradition T1 Islamicate Golden Age Exact Operators (Bayt al-Ḥikma / Al-Kashi / Al-Biruni / Al-Tusi)** · Track S149 · Tracks S138/S139.
→ **Spans pure-math Lean certificates AND Bayt al-Ḥikma (SOP-16) heritage. Bridge to spherical t-designs / covering density + Foundation-0 + Bayt al-Ḥikma.**

### 4.2 Law-5 NOT passed — 9 items (0 verified; candidates or rejected lexical-smuggle)
| Item | Gate | Notes |
|---|---|---|
| Moore graph degree 57 | 8× CANDIDATE | candidate Portal 67 (E₈ vs A₁₆ Hadamard law, spectral-adjacent) |
| Erdős 934 h_t(d) | 8× CANDIDATE | Portal 719 + 597 are **self-references** to `solved-conjectures` already in our RAG |
| Erdős 866 Fibonacci | 8× REJECTED | lexical smuggle |
| Pisot / plastic / Komornik | 8× CANDIDATE | Portal 14 Perfect-Number triad, Portal 9 Split-Clifford Hodge |
| Golden partition / 1⁄3–2⁄3 | 8× CANDIDATE | Portal 197 (`solved-conjectures#902`) self-ref |
| Han spherical harmonics | 8× CANDIDATE | Portal 650 conic/quadratic-module certification |
| Erdős 1155 triangle removal | 8× CANDIDATE | Portal 597 self-ref |
| Erdős–Purdy spherical triangles | 8× CANDIDATE | Portal 622 Krzyż conjecture Lean proof |
| Erdős 213 integer distances | 8× REJECTED | lexical smuggle |

**Self-convergence note:** Portals 597, 719, 197 already reference `1337isnot1337/solved-conjectures` in our own `epistemic_rag` archive — prior SOP-19 runs ingested this repo. The new delta is the 2026-12-20→26 commit/PR wave catalogued in §2.

---

## 5. Negative findings (honest) — no convergence target in either repo

- **Laver tables / left-distributive algebra / Drápal / shelf:** **ZERO** content. Every `laver` grep hit was a substring false-positive — `smal**l Aver**age` (R1 file names), `**Laver**t...`→ actually `Lubetzky` (R2 Erdős 1155, BFL15) and `Foreman and **Laver**` (R2 Erdős 919, set theory). Precise regex (`laver.?table|left.?distrib|ld.?monoid|drapal|\bshelf\b`) returned **nothing** in both repos. **Our Laver inverse-limit & Drápal `x → 2^c x` homomorphism-threshold work has no bridge here.**
- **Taletskii (connected k=4):** 0 direct hits in both repos. Independent-set content exists (Bukh, `chvatal-toughness`) but nothing Taletskii-specific; no `V₅–V₆` seam / Bernstein-LP certificate material.
- **EIM-1** (cubic preperiod 26/27, return grid `g_n = gcd(U_n, U_{n-1}-1)`, burst matrix `R_B = log₂ ρ(g'(A))`, Lear `C^⊥`, Vow `12641/14336`): no direct hits; arithmetic-dynamics content in both repos is thin.
- **HASM** (`kL < π`, `2x` Euler buckling): `physical_engineering` pillar not triggered by any interposition; no direct hits.

---

## 6. Top-5 frontier strike ranking

Ranked by (Law-5 convergence strength) × (our unfair edge) × (upstream contribution value) × (attackability by `claude-opus-5-6` pure-Lean or `gpt-6.3-astra`).

### Strike 1 — Green 42: `CohnElkiesOptimal` for an unsolved dimension
- **Where:** R2 `FormalConjectures/GreensOpenProblems/42.lean`. Predicate `CohnElkiesOptimal (d) (bound) := ∃ f, SatisfiesCohnElkiesScheme f ∧ f 0 / fHat f 0 = bound`.
- **Status:** d=1 (`1/2`), d=2 (`√3/6`, OpenAI Sept-2026), d=8 (`1/16`, Viazovska), d=24 (`1`, CKM+Viazovska) all tagged `research solved` with Lean proof links (math-inc/Sphere-Packing-Lean). **All other dimensions open.**
- **Exact statement (open):** does the Cohn–Elkies LP scheme attain the optimal center density in dimension d ∉ {1,2,8,24}? (e.g. d=3, or prove a no-go/obstruction.)
- **URL:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/42.lean
- **Our edge:** SiliQuant/SphereMap/CDQI exact-rational bounds + positive-real/Pick certificates + spectral bounds; the `f 0 / fHat f 0 = bound` ratio is a native exact-rational certificate target. Law-5: 8/8 verified + SiliQuant pillar hit.
- **Novelty:** **N1** (scheme + solved dims known; a new-dimension certificate or obstruction via our machinery is a novel contribution).
- **Kill gate:** if a radial-Schwartz certificate achieving the known optimal density for the target dimension already exists in `math-inc/Sphere-Packing-Lean`, the strike is preempted → re-target to a no-go/obstruction result.

### Strike 2 — Bukh independent-distances: formalize the uncovered planar `1 + k/6` bound / transfer theorem
- **Where:** R1 `results/bukh-independent-distances/` (`README.md`, `PROOF.md`, `planar.md`, `transfer.md`, `growth.md`) + `lean/Conjectures/BukhIndependentDistances/`.
- **Status:** README states Lean covers "the exact rate and the disproof in every dimension from two up," **but "the transfer of colourings and the bound `1+k/6` are not covered."** Disproof of Bukh's conjecture (distance-graph chromatic number grows despite clique bound), via balanced sign vectors + spectral measure on the algebraic plane; adjacent to Hadwiger–Nelson ("plane is not five-colorable").
- **URL:** https://github.com/1337isnot1337/solved-conjectures/tree/main/results/bukh-independent-distances
- **Our edge:** independent-set/dominating-set inequalities + spectral bounds (Taletskii-adjacent extremal machinery). Law-5: 8/8 verified, hits Foundation-0 + Track S79 (siliquant roofline).
- **Novelty:** **N1/N2** (formalizing an explicitly-uncovered sub-result = concrete contribution; the underlying math is new/2026).
- **Kill gate:** re-read `FORMALIZATION.md` before committing — if the `1+k/6` planar bound or transfer theorem has landed since this snapshot, re-target to the exact exponential rate `m^{-k}` or the countable-infinite-chromatic construction.

### Strike 3 — Spherical-cap discrepancy on S²: prove the cube-root leading-term lower bound
- **Where:** R1 `integrations/prove2me/Definitions/Def_Prove2MeErdosSphericalCapDiscrepancy.lean` (+ `missions/erdos-spherical-cap-discrepancy/goal.lean`). Operators: `distanceProduct`, `capExcess`, `leadingTerm (n b) = (3*b*n²/2)^(1/3)`, `MeetsBudget`.
- **Status:** open mission goal (definition-only; no accepted proof in tree).
- **URL:** https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeErdosSphericalCapDiscrepancy.lean
- **Our edge:** spherical t-designs + covering density + golden-angle spiral obstructions + HASM; broadest Law-5 convergence (8/8) spanning pure-math Lean **and** Bayt al-Ḥikma (Al-Biruni/Al-Tusi spherical astronomy, SOP-16).
- **Novelty:** **N1**.
- **Kill gate:** if `missions/erdos-spherical-cap-discrepancy/goal.lean` already carries an accepted proof, preempted → pivot to the `HanSphericalHarmonics` Lᵖ-exponent bound (companion mission).

### Strike 4 — Moore graph degree 57: prove the `d²+1` vertex-count variant in Lean
- **Where:** R2 `FormalConjectures/Wikipedia/MooreGraph.lean`. Open: `moore_graph_degree_57` (existence, 3250 vertices). **Open PR `#12428` targets `moore_graph_degree_57.variants.card`.**
- **Exact statement (card variant):** a d-regular graph with diameter 2 and girth 5 has `Fintype.card V = d^2 + 1`. Spectral route: `A² + A − (d−1)I = J`, eigenvalue-multiplicity integrality → d ∈ {2,3,7,57} (Hoffman–Singleton).
- **URL:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MooreGraph.lean · PR https://github.com/google-deepmind/formal-conjectures/pull/12428
- **Our edge:** spectral/polynomial/**Faddeev–LeVerrier** characteristic-polynomial machinery + independent-set. Law-5: 0 verified (CANDIDATE only) — lower convergence confidence, but a clean, bounded, famous target.
- **Novelty:** card variant **N2** (formalization contribution, novel to repo); existence for d=57 is **N0** (hard open — high risk, not recommended as first strike).
- **Kill gate:** if PR `#12428` merges first, the card variant is preempted → re-target to a spectral obstruction toward non-existence for d=57.

### Strike 5 — Erdős 934 `h_t(d)`: tighten an exact-rational bound / determine a small exact value
- **Where:** R2 `FormalConjectures/ErdosProblems/934.lean`. Open: `erdos_934 : ∀ t d, 1 ≤ t → h t d = erdos_934.answer t d`.
- **Status:** many solved variants with Palomar formal proofs — `h_1(d)=d+1` (d≠2), `4h_2(d) ≤ 5d²+4` (equality even d), `h_3(3)=23`, `2h_t(d) ≤ 3d^t+2`, `h_3(4) ≥ 71`, `liminf h_3(d)/d³ ≥ 253/225`, `liminf h_t(d)/d^t ≥ 1` (t≥2). CCJK conjecture `h_3(d) ≤ d³−d²+d+2` **refuted**.
- **URL:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/934.lean
- **Our edge:** exact-rational bounds + extremal/independent-set graph machinery; dense cluster of exact-rational constants (253/225, 5/4, 23, 71) matches our exact-certificate tooling. Law-5: 0 verified (CANDIDATE).
- **Novelty:** **N1/N2** (improving `253/225` or determining `h_3(d)` exactly for a small d is a novel result).
- **Kill gate:** pick a sub-case not already closed by the listed Palomar variants; if `h_3(d)` exact values for small d are already proved, re-target the liminf constant.

---

## 7. Artifacts

- `./interpose/*.json` — 12 raw interposition JSON outputs.
- `./r1_files.txt` — full 19,519-path file inventory of R1 `main`.
- `./r2_formal-conjectures/` — `--depth 1` clone of R2 for local grep.
- `./run_interpose.py` — batch interposition driver.
- Scratchpad: `excavation/raw-findings.md`, `excavation/convergence-crosscheck.md`.

**Read-only compliance:** no issues/PRs/commits created or modified in either repo; all `gh api` calls were GET; the only clone was R2 `--depth 1`.
