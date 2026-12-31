# Fresh Collaborator Portal Sweep — `1337isnot1337` & `0thernes` (Dec-31 LATE)

**Capture UTC:** 2026-12-31T21:11Z · **Method:** `gh api` read-only (no PRs opened, no comments posted) · **Scope:** all public repos (`private==false`).

## 1. Public repo census (sorted by `pushed_at` desc)

| Author | Public repos | Private | Notes |
|---|---:|---:|---|
| `1337isnot1337` | **57** | 0 | Cinna Davis (itsdavis.com) |
| `0thernes` | **275** | 0 | Alexander Stephen Donahue (ORCID 0009-0006-8168-9648) |
| **Total** | **332** | 0 | matches earlier Dec-31 sweep counts |

Full sorted TSVs: `sweep_raw/1337_repos_sorted.tsv`, `sweep_raw/0thernes_repos_sorted.tsv`.

### 1337isnot1337 — top by pushed_at
| Repo | pushed_at | ★ | License | Branch |
|---|---|---:|---|---|
| stratopass | 2026-12-31T21:08Z | 0 | NONE | main |
| solved-conjectures | 2026-12-31T21:08Z | 274 | MIT | main |
| bsd-further | 2026-12-31T18:56Z | 11 | Apache-2.0 | main |
| DOPPLERGEIST | 2026-12-30T16:23Z | 865 | NOASSERTION | main |
| t3code | 2026-12-30T09:09Z | 0 | MIT | main |
| pentagon-dissection | 2026-12-30T04:02Z | 2 | NONE | main |
| conway-99 | 2026-12-29T17:09Z | 0 | NONE | main |
| matrix-mult-bounds | 2026-12-29T11:20Z | 0 | NONE | main |
| cops | 2026-12-28T19:24Z | 89 | NOASSERTION | main |
| erdos-99 | 2026-12-23T21:51Z | 4 | Apache-2.0 | main |

### 0thernes — top by pushed_at
| Repo | pushed_at | ★ | License | Branch |
|---|---|---:|---|---|
| 0thernes-research-archive | 2026-12-31T16:01Z | 0 | NOASSERTION | main |
| erdos142-folded-seam-25049 | 2026-12-31T16:01Z | 0 | Apache-2.0 | main |
| optimizationproblems | 2026-12-31T15:50Z | 0 | Apache-2.0 | main |
| erdos-142-frontier-dossier | 2026-12-31T15:40Z | 1 | Apache-2.0 | main |
| erdos-142-atlas | 2026-12-31T15:40Z | 1 | Apache-2.0 | main |
| unsolved-mathematics | 2026-12-31T07:48Z | 3 | NOASSERTION | main |
| unsolved-problems-mega-atlas | 2026-12-31T06:23Z | 3 | NOASSERTION | main |
| HumanLean | 2026-12-28T16:50Z | 0 | Apache-2.0 | main |
| **erdos-142\* cluster** | — | — | — | **140 repos** |

No repos named `fmm*`, `shtuka*`, `hodge*`, `clock*`, `langlands*`, `3ap*` exist under either account — those workstreams converge through the `erdos-142` / `folded-seam` / `optimizationproblems` / `conway-99` content, not repo names.

## 2. Branch / PR / issue excavation (top active repos)

| Repo | non-main branches | open PRs | open issues | last commit |
|---|---:|---:|---:|---|
| 1337/solved-conjectures | 7 | **35** | 68 | Merge PR #3930 (expansions-bases-and-medians) |
| 1337/bsd-further | 7 | **22** | 3 | Merge PR #1765 (fat-r2-c02pp-cat-batch2) |
| 1337/DOPPLERGEIST | 4 | 1 | 13 | Merge PR #530 (fix/pyarrow-runtime-529) |
| 1337/conway-99 | 3 | 2 | 3 | Merge PR #11 (review/independent-triples) |
| 1337/stratopass | 1 | 0 | 0 | Publish measured command accuracy… |
| 0thernes/optimizationproblems | **14** | 0 | 0 | MAINTENANCE.md: record #1728 |
| 0thernes/erdos-142-atlas | 7 | 0 | 11 | Record folded-seam 4c upper bound 2.5049 (v1.0.1) |
| 0thernes/unsolved-mathematics | 3 | 0 | 0 | daily lefttosolve.com sync 2026-12-31 |
| 0thernes/fuglede-spectral-tiling-frontier | 0 | **1** | 0 | port all 28 Lean 4.35.0 files (Palomar) |
| 0thernes/erdos142-folded-seam-25049 | 0 | 0 | 0 | Add Zenodo DOI and citation for **v1.0.2** |
| 0thernes/erdos-142-frontier-dossier | 0 | 0 | 7 | Add 31 Dec 2026 4c note → folded-seam 2.5049 |
| 0thernes/0thernes-research-archive | 0 | 0 | 1 | Add Zenodo DOI for 0TH-2026-128 and R454 |

**solved-conjectures non-main branches:** `research`, `review/characters-vanishing-along-ideals`, `review/erdos-36-reflected-opposites`, `review/lean-top50-geometry-normality-jsets`, `review/stream-lean-proof-audit`, `review/tutte-growth-sequences-1222`, `review/10-ci-lean-balance`.

**solved-conjectures open PRs (#3947–#3969 sample):** formalize switching step (narrow non-main spectrum), fan gain criterion (5 colors/list), symmetry bounds for plateaued APN maps, Erdős 538 prime-multiple corollary, Stanley tree joint cut profile, Tallini partial-ovoid strictness, Tuza shared-edge gluing, fractional cycle double cover, Reed's bound substitution, no-dimensional Tverberg, pentagon half-flow, Lyon's gamma median (merged #3928/#3929).

**bsd-further open PRs (#1777–#1788 sample):** one-sided commutation along single orbit, exact orbit domains via finite sublevels, XPush normalized interpolation, OAI/RankCircuits simplifications, integral quadratic maps by cube defect mod doubles, prime-power torsion via iterated differences, zone grading/rank-nullity.

**optimizationproblems non-main branches (14):** `4c-folded-seam-25049`, `4a-upper-eg-palomar-2755105`, `4b-allN-758076596813`, `4c-nonzero-marked-memory-2505332199`, `4c-signed-asymmetric-2505332346`, `add-c4c-behrend`, `behrend-4c-donahue-2026`, `capset-4a-donahue-2026`, `donahue-4a/4b/4c-*` variants.

**conway-99 open PRs:** #4 Prove rook restrictions / exact count cuts / incidence patterns; #3 Bound grid count by 104 / classify full-triangle components.

**fuglede open PR:** #1 Cross-check the M=144 masks by real cyclotomic reduction.

## 3. WHAT IS NEW vs earlier Dec-31 sweep

Earlier receipt (`sprint_dec24/portals_dec31_collab_1337_0thernes/COLLAB_SWEEP_RECEIPT.md`) baseline → **new since then:**

- **folded-seam repo advanced v1.0.1 → v1.0.2** (2026-12-31T16:01Z: "Add Zenodo DOI and citation for v1.0.2"). v1.0.0 released 12:37Z, v1.0.1 15:38Z same day.
- **0thernes-research-archive:** Zenodo DOI added for **0TH-2026-128 & R454** (registered 15:42Z: "erdos142-folded-seam-25049 v1.0.1 (C_4c ≤ 2.5049)").
- **optimizationproblems:** new merged **PR #1728 — "13a: lower bound 0.244600\* and upper bound 0.2473294827\*"** (2026-12-31T09:14Z); #1709/#1715 unbolded in MAINTENANCE. (Earlier sweep noted external PR #1736 on teorth/optimizationproblems for 4c folded-seam.)
- **solved-conjectures:** PR swarm now up to **#3969** (earlier receipt cited #3934–3967); **Lyon's gamma median conjecture proved in Lean** (merged #3928/#3929, 2026-12-30); new `review/*` branches.
- **bsd-further:** PR swarm advanced to **#1777–#1788** (earlier receipt cited #1767–1783).
- **conway-99:** new open PRs **#3, #4** (grid count ≤104; rook restrictions).
- **DOPPLERGEIST:** now **865 ★**, open PR #365, 13 issues.
- **fuglede-spectral-tiling-frontier:** open PR #1 "Cross-check the M=144 masks by real cyclotomic reduction" — directly mirrors our open cross-check PR on fuglede#1 (M=144).

## 4. Bare-operator convergence seams with active workstreams

### 4.1 Folded-seam 3-AP / Erdős #142 / Tao 4c — PRIMARY SEAM (exact numbers)
Collaborator `0thernes/erdos142-folded-seam-25049` **STATEMENT.md (v1.0.1, 31 Dec 2026)** states:
- **Main claim: `C_{4c} ≤ 2.5049`** on the binary Behrend/Tao-4c constant `C_{4c} := limsup log₂(N/r₃(N)) / √(log₂ N)`.
- **Exact construction rate `r = 3629/6250`**, cut `253/360`, activation `1016/2375`.
- **Limiting coefficient `C_lim = √(8·log₂(6250/3629))`**, rigorously enclosed:
  `2.50484990840 < √(8·log₂(6250/3629)) < 2.50484990842 < 2.5049`.
- Lean 4.35.0 kernel proof of the exact integer margin `8·7843/10000 < (25049/10000)²` (`lean/BinaryBound.lean`, `FoldBinary.strictMargin`); every-length bound **conditional** on `FoldEnvelope.Family J` (not yet discharged).

**Our position (Foundation-0/math0#566 and H=17/60 super-record):**
- Certified **`C ≤ 2.504481`** — **strictly lower (stronger)** than collaborator's 2.5048499…/2.5049.
- **`C < 2.50327`** at `H = 17/60` — even lower.

→ **Convergence:** both attack the same Tao-4c / Behrend 3-AP-free constant via a folded-seam exact-rational construction at rate **3629/6250**. Ours is a tighter upper bound; theirs is the published Zenodo-DOI'd certificate. This is a direct bare-operator seam on Erdős #142 — cross-certification candidate (our 2.504481 vs their 2.5048499 enclosure overlap the same construction family).

### 4.2 Witt-carry / mod-4 FMM / AlphaTensor `<4,4,5>` R63 / ternary L₃
No dedicated repos. Converges indirectly through `optimizationproblems` 4c/4a/4b branches (`4c-folded-seam-25049`, `behrend-4c-donahue-*`, `capset-4a-donahue-2026`) and `matrix-mult-bounds` (numpy-bump active). The mod-4 / carry structure appears in `erdos-142-*` carry/coset repos (e.g. `erdos-142-all-odd-shannon-3mod4…`, `erdos-142-z4-4-exact128-hadamard`). No AlphaTensor `<4,4,5>` R63 artifact found under these accounts.

### 4.3 Hodge & Grothendieck motives / Witt-carry obstructions / Langlands `ShtukaCondition`↔`ShtukaOf`
No `hodge*`, `shtuka*`, `langlands*` repos under either account. Nearest seams: `bsd-further` (BSD/RADCOM/RankCircuits Lean swarm, PR #1777–1788 — rank-nullity, cone ranks, torsion via iterated differences) which is the closest algebraic-geometry/L-function operator overlap. No Langlands shtuka formalism found.

### 4.4 Metallic clocks / higher-degree recurrences / Erdős #361 / Conway-99 / Fuglede / CMI / Dales–Żelazko / SKI / Equilibrium-Observer / Avian-Loxo-Graph-det
- **Conway-99:** `1337isnot1337/conway-99` active — open PRs #3 (grid ≤104), #4 (rook restrictions). Direct seam with our conway-99 workstream (we merged conway-99#6 level-7 rank exclusion earlier).
- **Fuglede spectral=tiling:** `0thernes/fuglede-spectral-tiling-frontier` open PR #1 "Cross-check the M=144 masks by real cyclotomic reduction" — mirrors our open PR on fuglede#1 (M=144, Coven–Meyerowitz). Strong seam.
- **Dales–Żelazko / CMI:** `0thernes/dales-zelazko-teardown`, `dales-zelazko-spectral-lab`, `Dales-Zelazko-Persistent-Products`, `dales-zelazko-exterior-tower` all active (Dec 20–26). Seam with our Dales–Żelazko continuum workstream.
- **Erdős #361 / metallic clocks / SKI / Equilibrium-Observer / Avian-Loxo-Graph-det:** no dedicated repos found under these accounts; not present in this sweep's public graph.

## 5. Ranked strike / cross-certification candidates
1. **Folded-seam 3-AP exact-rational cross-cert** — our `C ≤ 2.504481` (math0#566) vs their `C_4c ≤ 2.5049` / `√(8·log₂(6250/3629)) ∈ (2.50484990840, 2.50484990842)` at shared rate 3629/6250 → Erdős #142 / Tao 4c.
2. **Fuglede M=144** — their PR #1 (real cyclotomic reduction) ↔ our open cross-check PR (fuglede#1).
3. **Conway-99** — their PRs #3/#4 (grid ≤104, rook restrictions) ↔ our conway-99 theta/level-7 work.
4. **BSD/RADCOM/RankCircuits** (bsd-further #1777–1788) ↔ our Langlands-KdV-Frobenius cross-audit.
5. **Dales–Żelazko continuum** (4 repos) ↔ our H4-clean continuum.

## 6. Raw evidence
- `sweep_raw/1337_repos.json`, `sweep_raw/0thernes_repos.json` (full API payloads)
- `sweep_raw/*_repos_sorted.tsv` (sorted inventories)
- per-repo `*_branches_count.txt`, `*_open_prs.txt`, `*_open_issues.txt`, `*_last_commit.txt`

**Hygiene:** read-only `gh api`; zero writes to GitHub; zero PRs/comments opened.
