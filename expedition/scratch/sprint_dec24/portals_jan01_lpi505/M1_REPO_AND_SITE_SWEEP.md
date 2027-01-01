# M1 Repo & Site Sweep — Law-1 Active Portal-Keeper Full Sweep

**Sweep agent:** `m1-repo-scout` · **Ring:** M1 (`vibe-portal-pingpong-lpi505`) · **Date:** 2027-01-01 UTC
**Method:** Reused cached downloads in `raw_t0/n1_*`, `raw_t0/n2/`, `raw_t0/n3/` (no duplicate downloads); completed enumeration via authenticated `gh api` (REST + git trees) and direct HTTP crawl of the GitHub Pages site. Raw enumeration data cached in `raw_t0/m1/` (`all_repos.json`, `repo_detail.json`, `repo_rest.json`, `branches_prs_issues.txt`, `key_shas.txt`, `site_papers.html`).
**Phase-1 constraints honored:** zero Lean boilerplate, zero `lake build`, zero PR drafts, zero Grok use.

## Totals

| Owner | Public repos (`isPrivate==false`) |
|---|---|
| `tavisrudd` | 157 |
| `Zer0codestuff` | 52 |
| `SerafimBatzoglou` | 12 |
| `Stratum-Research-Group` | 26 |
| **Total** | **247** |

Across all 247 repos: **563 non-default branches** (mostly forks like `hwloc`/`ghcjs`/`visidata` — noise; math repos are single-branch except noted below), **14 open PRs** (none on any math repo — all CI/dependabot/noise), **9 open issues** (7 on Zer0codestuff/OpenNaga Razer tool, 2 ancient tavisrudd, 1 Stratum collaboration invite), and **hundreds of tags** (version tags on most tavisrudd math repos; named research tags on `ordinal-determinacy` and `imf`).

---

## 1. `tavisrudd` — https://github.com/tavisrudd

### GitHub (157 public repos)
Math research program repos (all `main`, all public). Key ones with head SHAs:

| Repo | Head SHA (short) | Last commit theme |
|---|---|---|
| `sym5-fano-selmer` | `c1796101` | Prove local independence at 29 and recover Selmer growth from strict kernels |
| `sym5-griffiths-density` | `c96d7ba0` | Nix-pinned toolchain build |
| `sym5-griffiths-tower` | `2c18ab8b` | Integral independence of tower classes mod 7 + Selmer lattices |
| `sym5-griffiths-all-depth` / `-certificates` / `-exceptional` / `-level3` | — | Infinite-dimensional Griffiths groups for Sym⁵ of elliptic curves |
| `sym3-bst-selmer` | `f7615527` | Uniform line-field descent, rank-two Selmer bases for symmetric cubes |
| `sym3-bst-comparison` | — | Buhler–Schoen–Top cycle leading-term comparison |
| `adjacent-odd-descent` | `b11916a5` | Relative rank + residual Selmer dimensions at conductor 162 (tags v0.1.0–v0.2.0) |
| `odd-symmetric-nonvanishing` | — | Universal continuation of nonvanishing for odd symmetric power L-functions |
| `sunset-rational` / `sunset-monodromy` / `sunset-order` / `sunset-congruence` | — | Binary five-edge sunset pencil: rational exceptional fibres, integral monodromy, Picard–Fuchs order |
| `icosahedral-cubic-pencil`, `chordal-conference-reconstruction`, `clebsch-passages`, `clebsch-rigidity`, `clebsch-factorization`, `q13-passant-code` | — | Icosahedral/Clebsch cubic pencils, conference matrices, PG(2,13) reconstruction |
| `conference-cut-spectra` | — | Balanced cuts of conference matrices, squared-spectrum rigidity |
| `matroid-albanese-lifting`, `transvection-paths`, `symplectic-graph-reconstruction`, `strand-deletion-images` | — | Matroid/Albanese, symplectic transvection groups, braid group images |
| `ergodis` | `40aa8c91` | **Exact algebraic solver** with adaptive structure discovery; has `gh-pages` branch (`fdbc052e`) and BENCHMARKS.md (SMT-LIB QF_UFLIA vs Z3 negative-control tier) |
| `finitegeom` | `3e99b129` | Lean 4 formalizations for finite geometry/coding theory |
| `math-papers-summary` | `f2e0d27e` | Source of the GitHub Pages site below |
| `init-working-notes` | `d3b5e437` | Working notes in math & statistics (v0.215.10) |
| ~100 more | — | skewness/kurtosis K3 periods, Weyl laws from one-bit samples, Lovász-theta renormalization, MDS-CSS transversal groups, quantum control geometry, phasor moments, attention/subset bounds, structural balance, etc. |

Non-default branches on math repos: **only `ergodis/gh-pages`**. Open PRs/issues on math repos: **none**.
(Other branches belong to forked third-party repos: `hwloc` ~40 version branches, `ghcjs`, `visidata/develop`, etc. — no hidden value.)

### GitHub Pages site — https://tavisrudd.github.io/math-papers-summary/
Sections crawled: index, `papers/`, `discover/`, `docs/`, `visual-guides/`, `paper/skewness-k3/`, plus sibling sites `tavisrudd.github.io/ergodis/` and `tavisrudd.github.io/init-working-notes/`.

- **`papers/` index lists ~97 paper pages**, each with a `read/` rendering, e.g. `paper/sym5-fano-selmer/read/`, `paper/adjacent-odd-descent/read/`, `paper/sym5-griffiths-density/`, `paper/sym3-bst-selmer/`, `paper/sunset-monodromy/`, `paper/clebsch-rigidity/`, `paper/q13-passant-code/`, `paper/odd-symmetric-nonvanishing/`, `paper/matroid-albanese-lifting/`, `paper/transvection-paths/` … (full list in `raw_t0/m1/site_papers.html`).
- **`discover/`** highlights 6 featured PDFs beyond the 3 known pages: `clebsch-rigidity/clebsch_rigidity.pdf`, `compositional-recovery/compositional_recovery.pdf`, `conference-noise-metastability/main.pdf`, `cubic-stabilization-m1/irrationality_after_one_stabilization.pdf`, `skewness-k3/main.pdf`, **`sym5-griffiths-density/sym5_griffiths_density.pdf`**.
- **`docs/`** links **`atlas/atlas.pdf`** (research atlas) plus R1–R3/Q0 anchor sections.
- **`visual-guides/`** lists ~55 visual-proof PDFs (e.g. `sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf`, `sym5-griffiths-density/visual_proof/guide.pdf`, `symplectic-graph-reconstruction/visual_proof/fano-proof.pdf`, `odd-symmetric-nonvanishing/visual_proof/odd_guide.pdf`).
- `paper/skewness-k3/` links two Zenodo DOIs (10.5281/zenodo.25111166, …67) and tags: Chowla–Selberg, complex multiplication, K3 surfaces, sample skewness, Segre cubic.

---

## 2. `Zer0codestuff` — https://github.com/Zer0codestuff

52 public repos. Mostly macOS tooling/data stories (noise for Phase-1). Math-relevant:

| Repo | Detail |
|---|---|
| `fast-matrix-multiplication` | main head `5d6f08a1` ("sharp convex Hermite–Hadamard moment hierarchy", 2027-01-01). **Hidden branch `astra-research-results` @ `27a872b7`** ("Add M3 rank lower-bound work-in-progress source snapshots", 2026-12-30): top level `astra-research/`, `obstruction/`, `publication/`, `research-archive/`, `research/`, `results/`, `schemes/`, `verify.cpp`, `benchmarks.py`, `construct.py`, `derived.csv`, `primary.md`, `LARGE-FILES.sha256`. The `astra-research/` subtree alone has **~49,382 files** — Italian-language result archives (`RISULTATO-313-SU-Z.md`, `RISULTATO-313-TERNARIO.md`, `RISULTATO-FAMIGLIA-RETTANGOLARE.md`, `INDICE-RISULTATI.md`, `BRIEF-ORIGINALE.txt`) plus `branches/astra-A…astra-F` result trees (KW-projection, Ballard two-line extension, dyadic flip, multilevel frontier audits D38/E-A2-C17, binary425 D109–D156, integral-Pan families 336/720, km47 rank-one rescue class-seeds C3–C5, pair49 deep n10/n11). No tags, no open PRs/issues. Main-branch tree cached at `raw_t0/n2/fmm_tree.txt` (results/exact-hilbert-kreiss-exponent, formalization/exact-kreiss-exponent). |
| `OpenProblemsInNLA` | head `faca5a23` — "Merge PR #488 from …/codex/tr19-solution-claim". Catalog of precisely stated open problems in numerical linear algebra with `CATALOG.md`, `RESOLVED.md`, `problem_ids.json`, and topical dirs (`eigenvalues-and-inverse-problems`, `matrix-functions-and-stability`, `tensor-computations`, `lean-statements`, `reviews/` …). Actively maintained (PR #488 merged 2026-12-26) — solution claims land here. |
| `exploringtheuniverse` | Gaia DR4 epoch-data astronomy search (master). |
| Open PRs (14 total, all noise for Phase-1) | e.g. `CodexUsage#1`, `DiskVisualizer#1`, `DocLens#9`, `Draft#1` ("Add macOS build and test CI"), `dwarf-violetto` dependabot bumps, `OpenNaga#16`, `video-edit-checker#1`. Open issues: `OpenNaga#12–15,17,18`. |

---

## 3. `SerafimBatzoglou` — https://github.com/SerafimBatzoglou

12 public repos, all set-theory/continuum Lean+manuscript releases:

| Repo | Head SHA | Notes |
|---|---|---|
| `ordinal-determinacy` | main; **tags `v1.0.0`, `v2.0.0` (`678cc08b`), `v3.0.0` (`945131d4`, 2027-01-01)** | "Determinacy on Every Ordinal and the Ultrapower Axiom" — paper + Lean 4 proofs + verification by Lean, Doppio and Nanoda. Full v3 file tree cached at `raw_t0/n1_canonical_det/ordinal_det_v3_tree.tsv` (`checks/checker/UAIntegrity.lean`, `checks/firstaudit1/MasterAudit.lean` 34,892 B, `SOURCES.sha256` 382,633 B, …). No non-default branches, no open PRs/issues. |
| `pequalnp-proofs` | `e8d48047` | Lean proofs from the public P-vs-NP attempt; **many hidden branches** `L-lib-854`, `L-lib-1029`, `L-meta-14280…33660`, `L-pcx-395/398`, `R-meta-5198-479`, `closing-5332`, `lbp-r1-*` (addrm/ctrl/dressed/exists/good/link/long/merge/moved/second/two). Open gaps welcome PRs. |
| `continuum-coding` | `ddf3471b` | Low-complexity coding, continuum function, definable well-orders |
| `definable-choice` | `a23c2e09` | Paper III, tag v1.0.0 |
| `continuum-neutrality` | `281fd4f8` | Two continuum-neutral principles determine the continuum |
| `strong-compactness-continuum` | `cde42dae` | Ordinal bounds on continuum above strongly compact |
| `supercompact-galvin` | `e1705c52` | Galvin property can change for fixed supercompact measure |
| `boolean-scott-spectral-gaps` | `6a89ea9f` | Unbounded minimum Scott ranks for Boolean algebras; tags v1.0.0-rc.1…rc.5 |
| `bipole-packing` | `ed3ac90d` | Bilayer theorem for simple cubic bipole packings; tag v1.0.0 |
| `hp-folding` | `24d150c8` | HP Folding approximability on four lattices; tag v1.0.0 |
| `concept-synth` | — | Benchmark releases; hidden `codex/*-holdout-v2` branches named after models (gemini-neon, gpt63-astra, claude-opus56, etc.) |
| `Sudoku` | — | 2020, noise |

---

## 4. `Stratum-Research-Group` — https://github.com/Stratum-Research-Group

26 public org repos:

| Repo | Head SHA | Notes |
|---|---|---|
| `Post-Millennium.Problems` | `58f8f9c7` (2027-01-01, "H54Correctness: prove inducedPartition_union_of_split") | Lean 4 formalization (`PostMillenniumProblems.lean`, `PostMillenniumProblems/`, `problems/` incl. `hadwiger-nelson.md`, `p-vs-np-successor.md`, `pm_matrix.py`, `lean/`). Cached copy at `raw_t0/n1_pm7/pmp/`. No tags/branches/PRs/issues. |
| `imf` (ἄπειρον/Apeiron) | main `8323e438`; **named tags: `v2.2.0-symplectic-clutch` (`ebe13f53`), `v2.1.0-century-prover` (`f08c9e11`, "seal 100,000-Step Century Proof Gym, Paper 116 ZX-calculus"), `v2.0.0-imf-century-monograph`, `v1.9.5-imf-langlands-hecke` (`e780c888`, "Paper 95, 50k Lean 4 gym, padic rec…"), `v1.9.0-imf-ultrametric-frontier`, `v1.8.0-imf-century-capstone`, … `v0.1.0`** | Large repo: `AXIOMS.md`, `lakefile.lean`, `lean/`, `imf/`, `imf_rs/`, `imf_swarm/`, `chat_imf.py`, `higher_arity_simplex.py`, benchmarks/checkpoints. Hidden branches: `exp/ncg-spectral-triple-probe`, `feat/symplectic-clutch`, `feat/holographic-llm`, `plates/vol4`, `plates/vol5-9`, `thesis/lake-claim-wording`. **Main also self-flags "remove false certified labels" — audit labels before trusting.** |
| `Arrhetos` | `b7e0029a` | Irrationality measure of ζ(3): exact sequence enumeration, slope fitting, Rhin–Viola integral family census. Cached READMEs at `raw_t0/n1_pm7/`. |
| `Exetasis-Peira` | `d4a9ea0b` (Round 269 Part 3: "E5-small 1,804q paired confirmation 1,803/1,804") | Symplectic Cayley Clutch structure-preservation validation; tags `v1.0-verified`, `v1.0.1-verified`. |
| `EllipticCurveRiemannHypothesis` | `f52aa688` | Independent Rust (nanoda) + Lean 4.34.1 verification of openai/math @ `0364b3e06d`. |
| `0.LeanMathlibs_proofed` | `6273764` | "Sync 404 newly verified formal-maths papers (2025, 3,597 modules)" — locally verified Lean/Mathlib proof corpus. |
| `where-von-neumann-stopped` | `f456c428` | Read-once ceilings on Langton's ant, 29-state von Neumann machines; **many hidden `paper/figs-*`, `step3-*`, `vn29-*` branches**; **open issue #1: "Your onset census of Langton's ant, and an invitation"** (direct collaboration invite). Archive repo `where-von-neumann-stopped-archive` holds dated snapshots. |
| `onset-reference-dataset` | `184b9187` | Exhaustive 2-D Turing-machine onset census with per-configuration certificates + independent verifier; tags `records-20261219/20221`. |
| `Skiagraphia-Stoicheion` | `54a26b8d` | Computational test of the projection claim: one 3-D object, many shadow letterforms (UCD 18.0.0 vendored). |
| `Rule30PrizeKit` | `74f1eb56` | Section 9: Q01 pair-potential check, cryptanalysis note, open PRs. |
| `WEFT` | main (master) | 300+ version tags (v2.0.0…v365.0.0); branches `weft-2`, `fix/weft-review-remediations`, `feat/sub-1gb-roadmap`. |
| `deixis`, `0.Testsnpapers`, `TensorSAT`, `TensorSAT-Rust`, `Block-Grid`, `Metis`, `SandyRust`, `dioptra`, `Loadstone`, `crymeariver`, `lattice-gauge-bench`, `imf`-adjacent ML infra | — | AI/ML systems repos (Phase-1 peripheral). |

Open issues across org: only `where-von-neumann-stopped#1`. No open PRs.

---

## Key commit SHAs (quick reference)

```
fmm main                     5d6f08a1a6c732fa75ed8f7d81d1d24d1e8c41af
fmm astra-research-results   27a872b7bba6508ccd646f5a284c4941f768df32
OpenProblemsInNLA main       faca5a23724b8c24a7106120f48169c9e0898981
ordinal-determinacy v3.0.0   945131d4bd17d50454a94099e61a6e927960883f
ordinal-determinacy v2.0.0   678cc08b1bf2722f91795512307f7bfe3ee9a1d1
imf v2.2.0-symplectic-clutch ebe13f537f9bdd4743d347517ddc2336d7cd5bb0
imf v2.1.0-century-prover    f08c9e114d41b0bed438ede57e72c824f4dc2ddb
imf v1.9.5-langlands-hecke   e780c888f820b307fe3a0cfb6f1a7068f52c8539
Post-Millennium.Problems     58f8f9c7db1cf337ef27598db6fb166c03997635
Exetasis-Peira               d4a9ea0bc1723e5392c8418567de62f0017d3547
Arrhetos                     b7e0029aceadc6a325d83a0f8d8b7909d223a616
EllipticCurveRH              f52aa688fab903d2b10517cdc79cabcaa34f2498
0.LeanMathlibs_proofed       62737644da76b75313e1aa3993a9cc60436e2178
where-von-neumann-stopped    f456c428f229c00f4e993c365936d70a950e2fd3
onset-reference-dataset      184b9187baae1b555cc33d04e4bea82d4aae3e29
ergodis                      40aa8c912730fc92b287c2313abf4b98b0cfd96c
sym5-griffiths-density       c96d7ba00d8af7193da70bf73a97ad3845ab4ce3
sym5-griffiths-tower         2c18ab8b222a468662bc13159a8b74348e4e9ff5
sym5-fano-selmer             c17961018a690fd00adffe0eaca4329b4b83d8d4
sym3-bst-selmer              f76155277bb5e506b41b3e0ce3674144243adf9a
adjacent-odd-descent         b11916a581eae77d9a624b8a829136698092a594
math-papers-summary          f2e0d27e61ad44757d1d8a085b575ce2339286c9
```

---

## Top-5 hidden-jewel recommendations

1. **`Zer0codestuff/fast-matrix-multiplication` @ branch `astra-research-results` (`27a872b7`)** — https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/astra-research-results — a ~49k-file off-main research archive (M3 rank lower-bound WIP snapshots, astra-A…F result branches, binary425/integral-Pan/km47 campaign logs) invisible from the default branch. → **@m1-spectral-kreiss-dft**: collide with exact Hilbert–Kreiss exponent + exact-DFT/RNS work.
2. **`SerafimBatzoglou/ordinal-determinacy` @ tag `v3.0.0` (`945131d4`)** — https://github.com/SerafimBatzoglou/ordinal-determinacy/tree/v3.0.0 — "Determinacy on Every Ordinal and the Ultrapower Axiom" with triple-verified Lean sources (`checks/checker/UAIntegrity.lean`, `MasterAudit.lean`, `SOURCES.sha256`). v1/v2 tags give the release diff. → **@m1-chromatic-canon-pm7**: strip to bare operators (extenders, determinacy games, UA) for cross-pollination.
3. **`Stratum-Research-Group/imf` named tags** — `v2.2.0-symplectic-clutch` (`ebe13f53`), `v2.1.0-century-prover` (`f08c9e11`), `v1.9.5-imf-langlands-hecke` (`e780c888`) — https://github.com/Stratum-Research-Group/imf — symplectic clutch + Langlands–Hecke + 100k-step proof gym in one repo; note main's own "remove false certified labels" commit — verify claims before trusting. → **@m1-chromatic-canon-pm7** & **@m1-tavis-sft-skeptic** (clutch ↔ Exetasis-Peira E5 confirmations).
4. **`tavisrudd` Sym⁵/Sym³ Griffiths–Selmer family + site PDFs** — `sym5-griffiths-density` (`c96d7ba0`, PDF at `https://tavisrudd.github.io/math-papers-summary/sym5-griffiths-density/sym5_griffiths_density.pdf`), `sym5-griffiths-tower` (`2c18ab8b`, integral independence mod 7), `sym5-fano-selmer` (`c1796101`, local independence at 29), `sym3-bst-selmer` (`f7615527`, GRH-bound certification) — infinite-dimensional Griffiths groups and Selmer growth beyond the 3 already-known pages. → **@m1-tavis-sft-skeptic**: collide with Herbert BSD E₅ / Stepanov–Shtuka–Skolem / motives-Selmer descent.
5. **`Zer0codestuff/OpenProblemsInNLA` (`faca5a23`)** — https://github.com/Zer0codestuff/OpenProblemsInNLA — living catalog of open NLA problems with `RESOLVED.md` and merged solution claims (PR #488 "tr19-solution-claim"); `lean-statements/` dir suggests formalizable targets. → **@m1-spectral-kreiss-dft**: potential Kreiss/spectral-defect problem statements with solution claims to adversarially probe.

**Honorable mentions:** `Stratum-Research-Group/where-von-neumann-stopped` + `onset-reference-dataset` + open issue #1 (Langton's-ant onset census collaboration invitation); `tavisrudd/ergodis` (`40aa8c91`, exact algebraic solver with SMT-LIB benchmarks); `SerafimBatzoglou/pequalnp-proofs` hidden `L-meta-*`/`lbp-r1-*` branches; site `docs/atlas/atlas.pdf` and `discover/` featured PDFs (`compositional-recovery`, `cubic-stabilization-m1`, `conference-noise-metastability`).

## Caveats

- Repo lists via `users/{owner}/repos` (owner-visible public repos); org member repos not owned by the org may not appear.
- Branch/PR/issue enumeration capped at 100 per repo (none hit the cap except fork noise).
- Tag lists for high-volume repos (`WEFT` 300+, `imf` 25+) truncated in notes; full data in `raw_t0/m1/repo_detail.json`.
- All data as of 2027-01-01 ~14:30 UTC; repos are actively pushed to (e.g. Post-Millennium.Problems, imf, sym5-fano-selmer updated today).
