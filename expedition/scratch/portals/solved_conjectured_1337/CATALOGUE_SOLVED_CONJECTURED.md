# CATALOGUE — `1337isnot1337/solved-conjectures` (LPI-192 Portal Census)

**Requested slug:** `1337isnot1337/solved-conjectured` — **DOES NOT EXIST** on the public account.
**Resolved slug (SOP-10):** `1337isnot1337/solved-conjectures` — exact closest public match ("math drop, curated by OpenAI Codex and Cinna Davis", created 2026-11-18, pushed 2026-12-20T05:16Z). Newly updated public siblings also noted: `bsd-further`, `cops`, `conway-99`, `alpoge-lean-deobfuscated`, `erdos-99`.

- **URL:** https://github.com/1337isnot1337/solved-conjectures
- **Default branch:** `main`
- **HEAD (cloned):** `3794f408cb58f35ddc2767a5c7a2f2fc6562272e` — "Merge pull request #2659 from 1337isnot1337/review/lean-dec19-followup" (2026-12-19T23:17:42-06:00)
- **Clone:** depth-50, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (166 MB)

## Branches (5)

| Branch | Head | Note |
| :--- | :--- | :--- |
| `main` | `3794f408` | default |
| `research` | `19eb9b2f` | ~20.6k-file delta vs main; hosts BSS/VP-VNP research notes |
| `review/shared-lean-20261218` | `98d3d058` | `scripts/verify_lean.sh` +1421 lines |
| `review/feray-prove2me-inventory` | `c1030096` | large catalogue inventory review |
| `review/feray-2433-joint-cycles` | `439e4ca9` | joint law for free-group words (Feray #2433) |

(`review/lean-dec19-followup` existed at API listing time but was merged/deleted at fetch time — its content landed on main via PR #2659.)

## PRs / Issues

- **Total PRs:** 1,483 (all states). Recent window: 19 OPEN (#2638–#2659), 21 MERGED in last 40.
- **Open issues:** 475 (repo `open_issues_count` 503 includes PRs).
- **Open PR themes (all Lean formalizations, Dec 19–20):** Nordhaus–Gaddum bounds (#2638, #2651, #2654), Plagne Conj. 28 h≥48 (#2653), Lê–Qiu order-ratio via Kneser (#2649), Matijasevich odd-target/Erdős 361 via sparse Freiman (#2650), harmonic-denominator gap via Emsalem hyperplane bound (#2648), Niho parity (#2647), Erdős 789 simultaneous congruence (#2646), bounded-gap threshold (#2645), short monochromatic odd cycles (#2644), EFX additive goods completion (#2643), sharp voter count + fractional Helly (#2642), consecutive-sum reciprocal growth via Ford (#2641), APN inverse-distance (#2640), Heinig Andrásfai bipartification (#2639), Xie–Xu quotient-chain (#2655), Erdős 425 even-order products (#2656), integration PR #2659.

## Toolchain

- `lean/lean-toolchain`: **`leanprover/lean4:v4.35.0`**
- `lean/lakefile.toml` + `lean/lake-manifest.json` present (no root lakefile)

## Content Census

| Metric | Count |
| :--- | :--- |
| `.lean` files | 4,976 (~1,043,943 lines) |
| `.md` files | 4,823 |
| `.py` files | 1,252 |
| `.json` / `.js` / `.cpp` / `.c` / `.hpp` | 314 / 55 / 55 / 6 / 4 |
| `.tex` | 3 |
| Total lines (all files) | 1,637,941 |
| `results/` problem directories | 564 |
| `lean/Conjectures` entries | 3,955 |
| **`sorry` occurrences** | **335 (in 335 files)** |
| **`admit`** | **19** |
| **custom `axiom` declarations** | **0** |

## Newest Work (last 14 days; 236 commits on main since 2026-12-06)

1. **PR #2659 merge (HEAD):** integrated 18 Lean contributions with revised catalogue + replay registrations.
2. **Dec 19–20 Lean formalization wave (#2638–#2656):** Kneser-based Lê–Qiu order-ratio, sparse-Freiman Erdős 361, Emsalem hyperplane harmonic-denominator gap, Niho parity test, EFX completion, fractional Helly/voter counts, APN inverse-distance bounds, Andrásfai bipartification — many marked partial.
3. **Erdős ledger corrections (#2652, #2657):** priority re-ranking of Erdős 197; direct statement of results with per-proof reviewer-check descriptions.
4. **Hong Haomiao's registered Lean formalization of both Erdős 611 statements** credited (Dec 20).
5. **`research` branch:** BSS computation-tree lower bound for the permanent, `2^{Ω((log m)^{4/3})}` worst case; VP≠VNP separation transfer via weighted bounded-occurrence 3-CNF → directed Hamiltonian-cycle polynomial projection (under the repo's standing research assumption of Anthropic's VP vs VNP proof).

## Headline Solved Results (rank-1 tier, `results/`)

- **Steinke–Zakynthinou agnostic threshold problem** — proper threshold learner, conditional mutual information ≤ 300 nats (Lean verified)
- **Ruzsa's uniform sets** — Fourier-uniform sets with 4-term progression density < p^b for any fixed b>0 (Lean verified)
- **Erdős 176 (Erdős–Graham proportional discrepancy)** — two-colorings keeping k-term APs nearly balanced on superexponential intervals
- **Fast Johnson–Lindenstrauss embeddings** — fast linear map preserving all pairwise distances across full parameter range
- **Németh–Seberry–Shu conjecture ★** (Lean verified), **Brown–Mol** ✅, **Haralambis three-difference** ✅, **Erdős 1075 uniformity for 4-graphs** ✅, **Kotesovec line-size asymptotic (OEIS A401948)** ✅, **Erdős one-third pinned-distance** ✅, **Davies–Kang occupancy** ✅

## Open Gaps / Bottlenecks

- 335 `sorry` + 19 `admit` across the Lean tree — the partial formalizations (many Dec-19 PRs marked "partial") are the live frontier.
- 475 open issues track unsolved problems (Linial path-partition #2344, Loebl–Komlós–Sós #2341, etc.).
- No independent kernel compile of the full tree observed; verification relies on per-result replay scripts (`scripts/verify_lean.sh`).

## SOP-19 Exact-Operator Interposition (Turn-0)

Tool: `tools/portal_ingest_interpose.py` → `interpose_turn0.json`. **4/7 pillars hit**; Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

Top exact-operator / RAG convergences with our tracks:

1. **`track-s82-vpvnp-cross-field-propagation`** — DIRECT HIT: the repo's `research` branch VP≠VNP transfer via bounded-occurrence 3-CNF weighting is the same operator family as our Track S82 cross-field propagation from `anthropics/formal-math/vp-vnp`.
2. **`track-s90-heritage-exact-operators-lean4`** — Lean 4.36 exact-operator tomography; their v4.35.0 Lean corpus is a sibling dataset for cross-repo `sorry`/axiom census comparison.
3. **`track-s164-fourier-mux-holosphere-v5`** — Fourier-uniform sets / finite-N Fourier operators (Ruzsa uniform sets result) vs our FWHT/Monarch finite-N work.
4. **`track-s204-gemma4-farkas` / `track-s77-mellin-glu-wsp-quantization-tomography`** — minimax/LP/Farkas and Mellin/quantization primitives matched via threshold-learning CMI ≤ 300 nats and covering/packing operators.
5. **`track-s149-cave-expedition-historical-theorems`** — exact gate-5 congruence boundaries; matches their quasi-polynomial power-rank / perfect-square-detection supplements.

Non-smuggling note: all intersections are exact operator matches (sumsets/Freiman/Kneser, Fourier uniformity, JL-type distance preservation, Nordhaus–Gaddum extremal bounds, permanent/circuit lower bounds, VP vs VNP transfer), no domain-label smuggling.

## Top 3–5 High-Value Opportunities

1. **VP≠VNP cross-field fusion (CRITICAL):** their `research`-branch bounded-occurrence 3-CNF → Hamiltonian-cycle polynomial projection is a concrete reduction template for our Track S82 VP-VNP propagation. Verify the reduction (`verify_reduction.py`), then attempt our own bounded-occurrence variant or propagate in the opposite direction.
2. **Erdős full-closure collab:** their repo already receives our upstream PRs (`solved-conjectures#2599` merged per queue). The 19 open Lean PRs (#2638–#2656) with `sorry` gaps are natural targets for Pure-Init Lean 4.36 contributions from our side — e.g. complete the normalized Nordhaus–Gaddum gap (#2654, marked complete) or the Lê–Qiu/Kneser order-ratio (#2649).
3. **Fourier-uniform sets × finite-N Fourier tooling:** Ruzsa uniform-set progression-density result vs our Track S164 FWHT_256/Monarch-3 finite-N infrastructure — a concrete cross-pollination for sharp finite-N progression-density bounds.
4. **Threshold learning / CMI ≤ 300 nats:** Steinke–Zakynthinou result intersects our minimax/LP/Farkas pillar (track-s204-gemma4-farkas) — information-theoretic threshold operators as a new exact-operator family for the atlas.
5. **Lean corpus census cross-check:** 4,976 files / v4.35.0 / 335 sorry / 0 axioms gives a public benchmark point for our own Lean kernel-hygiene metrics (contrast with openai/math PR #10's 23,600-file 0-sorry corpus).
