# W18-GAP1 — 4M-Context Uncaptured-Work Sweep and Drop-In Consumer HF Blueprint

**Date:** 2026-12-20 · **Model:** `opencode/subq-savant-1.4-free` · **Mode:** 100% read-only (no GitHub write, no HF write, no PR, no commit, no push).

**Question.** With a 4M-token context, cross-reference the recent `expedition/scratch/` work against the live repositories so that verified work is not left stranded, and turn the verified quantization science into concrete, standard-format consumer releases (LPI-224).

---

## 0. Scope, method and honest limits

**What was read.**

- Live PR metadata and file lists: `Foundation-0/math0` (**100 open, 174 merged**), `Foundation-0/continuum` (**9 open, 67 merged**), and `Moissanite-Labs/{interp,quant,train,kernels,stack,loop,sense,glimmer,gemma,qing}` via `gh`.
- Main-branch trees of `math0`, `continuum`, `interp`, `quant`, `glimmer`, `stack`.
- Local receipts and reports under `scratch/`, in particular the W18 receipts, `portals/*`, `daze_1218_artifact3/`, `daze_hint_peel_astra/`, `lpi186_holospheric_recursion/`, `lpi188_r4/`, `lpi206_ml_campaign/`, `pr_stage_w18c_math0/`, `pr_stage_w18_quant/`, `pr_stage_w18p5_interp_site/` and `portals/ml_wave_dec20/`.
- Exact SHA-256 of every file cited as stranded (Appendix A).

**What was not read.** All 8,058 top-level scratch entries were not opened one by one. No Lean build was replayed. Only the PR diffs needed to decide a classification were inspected. External repositories were read through metadata/snapshots only. A full per-file sweep of every scratch artifact remains future work, and this report does not claim it.

**Classification legend.**

| Class | Meaning |
|---|---|
| `CAPTURED_MAIN` | The verified artifact is merged on `main`; PR, merge commit and path cited. |
| `CAPTURED_OPEN_PR` | The verified artifact lives in an open PR; PR number cited. |
| `STRANDED_NEEDS_PR` | A verified local artifact with no matching main-branch file and no open PR; exact path, SHA-256, summary and target given. |
| `EXTERNAL_AUDIT` | An audit of somebody else's repository/paper. It is not a candidate PR for `math0`/`continuum`/`Moissanite-Labs`; upstream candidates are listed separately. |
| `INCOMPLETE` | A run that did not finish or did not pass parity. It is not a verified artifact and is not counted as stranded. |

---

# Part 1 — Uncaptured math work audit (`Foundation-0/math0`, `Foundation-0/continuum`)

## 1.1 Live repository state

| Repository | Open PRs | Merged PRs | Notes |
|---|---:|---:|---|
| `Foundation-0/math0` | 100 | 174 | PRs #200–#299 are the current open page; #299 is the W18-C2 draft. |
| `Foundation-0/continuum` | 9 | 67 | #90 (DAZE-continuum bridge) and #82 (site move) are among the open nine. |

Main-branch file search (`gh search code`, default branch only) found **no** occurrence of `DazeHintOperators`, `HolosphericWalls`, `holospheric`, `DazePiWall` or `Budnitz` on `math0` main. That is consistent with those artifacts living in open PRs or nowhere.

## 1.2 Named and recent items

| # | Local artifact / evidence | Class | Live destination |
|---:|---|---|---|
| 1 | `scratch/daze_1218_artifact3/` — LPI-195 DAZE artifact 3 exact-Z/Q analysis, 3× R4 PASS | **STRANDED_NEEDS_PR** | `math0` `results/daze-artifact3-correction-inequality/` |
| 2 | `scratch/daze_hint_peel_astra/` — LPI-130 half-log holonomy / signed Pascal, 51 Init-only Lean theorems + 2,217 exact checks | **STRANDED_NEEDS_PR** | `math0` `results/daze-hint-operators/` |
| 3 | `scratch/lpi186_holospheric_recursion/` — 374,799 exact checks; shots V1–V6 on Henriksson, Davenport–Minkowski, Φ₆ braid, Hessenberg, Φ₄/Φ₆, PR-10 defect SOS | **STRANDED_NEEDS_PR** (synthesis only; individual shots are in separate open PRs) | `math0` `studies/holospheric-recursion/README.md` |
| 4 | `daze_1218_artifact3/RECEIPT_MATH0_DAZE_PI_LEAN.md`; local `pr_stage_w18c_math0` | `CAPTURED_OPEN_PR` | `math0#293` (`results/daze-correction-wall-sphere-wallis`) |
| 5 | `lpi163_daze_full_paper/` DAZE conserved current; `DazeContinuumSeam.lean` | `CAPTURED_OPEN_PR` | `math0#197` + `continuum#90` |
| 6 | Prime-mirror Cayley scattering backbone (`daze_math0_pr_receipt.txt`, #180 receipt) | `CAPTURED_MAIN` | `math0#180` merged 2026-12-19, commit `84de75836958a2d58c4a7a2012003faf56cc8aba`, `studies/prime-mirror-cayley-scattering` |
| 7 | Jacob Budnitz reduced-graph inertia boundary | `CAPTURED_OPEN_PR` | `math0#298` and `math0#299` |
| 8 | Collatz cycle-bound rational probe (`collatz_probe.py`, `collatz_result.json`) | `CAPTURED_OPEN_PR` | `math0#299` (`studies/exact-matmul-number-theory-audits`) |
| 9 | K64 perfect one-factorization independent check | `CAPTURED_OPEN_PR` | `math0#299` (`verify_k64.py`) |
| 10 | `matmul-explicit-schemes` sweep (`verify_matmul.py`, `matmul_summary.json`) | `CAPTURED_OPEN_PR` (caveat: sweep not rerun in the PR) | `math0#299` |
| 11 | Belyi–Syzygy towers | `CAPTURED_MAIN` | `math0#240` merged 2026-12-20, commit `dffc8e2f734e315626915d81f823e1decdf53526`, `studies/belyi-syzygy-towers` |
| 12 | Belyi–Syzygy Master Criterion | `CAPTURED_OPEN_PR` | `math0#210` |
| 13 | Belyi–Syzygy fusion / sub-7.375 rational abc | `CAPTURED_OPEN_PR` | `math0#268` |
| 14 | Hasse–Weil functional equation, analytic parity, width-1 modularity, formal-conjectures refutation | `CAPTURED_OPEN_PR` | `math0#294` |
| 15 | Hasse–Weil critical strip, trivial zeros, Schwarz reflection, L′(E,0) sign | `CAPTURED_OPEN_PR` | `math0#295` |
| 16 | Hasse–Weil global parity / rank parity (14 leanchecker theorems) | `CAPTURED_OPEN_PR` | `math0#296` |
| 17 | Hasse–Weil over ℚ from a tenth of weak BSD (`lpi180`/`math0_pr291` portal) | `CAPTURED_OPEN_PR` | `math0#291` |
| 18 | Strong BSD leading coefficient `c_r`, isogeny invariance (`lpi180_fable_bsd_cr`) | `CAPTURED_OPEN_PR` | `math0#284` |
| 19 | BSD p-adic valuation / Weil–étale bridge | `CAPTURED_OPEN_PR` | `math0#286` |
| 20 | LPI-188 holospheric uniqueness vs failure walls | `CAPTURED_OPEN_PR` | `math0#287` (the CRT line `36,1333 / 1,1 / 6,39` appears verbatim in the PR diff) |
| 21 | `scratch/portals/bsd_further_1337/` audit of live `1337isnot1337/bsd-further` `70a78b29` | `EXTERNAL_AUDIT` | Upstream is third-party; our transfer results are captured in #284/#291/#294–#296. |
| 22 | `scratch/lpi206_ml_campaign/w15a_portals/` Goldbach org audit (11 repos, 964 refs, 47 PRs, 26 papers) | `EXTERNAL_AUDIT` | No `math0` artifact owed. The binary-Goldbach "proved" inference is `FALSE_BEDROCK_SUSPECT`; theorem `OPEN_BOUNDARY`. |
| 23 | `scratch/portals/yuj1r0/` murph / claude-conjecture-01 / tractacus5152 audits | `EXTERNAL_AUDIT` (murph witness could be documented) | No upstream PR recommended by the murph receipt; `tractacus5152` is fully proved upstream. |
| 24 | `scratch/portals/autoprize/` scout (7,646 Lean specs, 2,185 open; matmul prize) | `EXTERNAL_AUDIT` | No submission. Matmul and the five frontier Lean problems were `SKIP`; MCP registry `WATCH_ONLY`. |
| 25 | `share/12-18/daze-core-2026-12-19.tar.gz` peer DAZE Lean source | External source | Our analysis of it is item 1. |

## 1.3 Stranded items in detail

### S-M1 · DAZE artifact 3 (LPI-195)

- **Files:** `scratch/daze_1218_artifact3/RECEIPT_DAZE_ARTIFACT3.md` (SHA-256 `ab91dff546f7dd30868c9183bcf612ffa012e95610baf3ad9d13b22e9a08d042`), `scratch/daze_1218_artifact3/verify_daze_artifact3.py` (`4009b8879a754f7b6bde77817a462fc951a65695566b08a84a39fbd3f00da736`).
- **Result summary:** exact ℚ verification, 3× R4 byte-identical, zero floats/bare asserts. The arithmetic divisor is preserved: Pascal shallow diagonal gives Fibonacci; log-atom measure gives b\*(s)=ζ(s)/ζ(s+1) for σ>1; compensation (4.15) preserves strip orders. The physical lift regular through possible zeros is **unproved** (`RootCollisionAssembly.lean:105–127` leaves frame agreement open). Verdict: `EXACT` for the arithmetic marking and kernel sampling, `OBSTRUCTED` for direct closure.
- **Target:** `Foundation-0/math0` `results/daze-artifact3-correction-inequality/` with the verifier, the receipt, and a Lean staging of the quantitative correction inequality (the receipt's own next step). The peer's Lean source is not ours to commit.

### S-M2 · DAZE hint operators (LPI-130)

- **File:** `scratch/daze_hint_peel_astra/DazeHintOperators.lean` (SHA-256 `0ece75caa7b768dc499c150fef956612931c5c05c2fa3da8554b70e761a4238a`).
- **Result summary:** 51 `Init`-only algebraic theorems, zero unfinished proofs, standard axioms only, kernel replay `RC=0`. The companion `verify_daze_hint.py` passed 2,217 exact Python checks in three isolated modes. The analytic half-log law is exact; the identification with DAZE transport remains an obstruction.
- **Target:** `Foundation-0/math0` `results/daze-hint-operators/` (`DazeHintOperators.lean`, verifier, `FINDINGS.md`, `REPORT.md`). No open PR mentions “hint”, and main-branch code search finds the file nowhere.

### S-M3 · Holospheric recursion synthesis (LPI-186)

- **Files:** `scratch/lpi186_holospheric_recursion/verify_holospheric_shots.py` (SHA-256 `e2eecf7589c9114dcd89e682005ec873c032a22aaf8a6614b9b36937931746ae`), `RECEIPT.md` (`7d3302ab39cf0f63f74e7b1f7b8c482e83fe2541e621fe953b0a8addc1a4946e`).
- **Result summary:** 374,799 exact integer/rational checks all pass; 3× R4 byte-identical stdout SHA-256 `eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`; zero floats, zero `math` imports, zero bare asserts. Top shots: Henriksson root locus; Davenport–Minkowski rank-2 table with `μ³ ≤ n²` equality exactly at n=8,27; Φ₆ braid gcd law; Hessenberg spectra; Φ₄/Φ₆ × #274 plateau cliffs.
- **Target:** `Foundation-0/math0` `studies/holospheric-recursion/` (README + verifier + frontier-strike table). The individual mathematical shots overlap open PRs #272, #275, #277, #280 and #282, but the synthesis itself has no PR.

## 1.4 What Part 1 means

- **22 of the 25 audited items** are resolved: 17 captured (`CAPTURED_MAIN` or `CAPTURED_OPEN_PR`) and 5 correctly external audits.
- **3 verified math artifacts are stranded** (S-M1, S-M2, S-M3).
- **No merged-work loss was found** in the audited set: the two `CAPTURED_MAIN` items are on `main` with merge commits cited.
- The biggest single gap is the **DAZE artifact-3 physical lift**: the local analysis is exact and R4-clean, but the missing mathematical step is named in the receipt, so a PR should stage only the verified correction inequality, not claim the lift.

---

# Part 2 — Uncaptured ML / interpretability / optimization work audit (`Moissanite-Labs/*`)

## 2.1 Live repository state (audited set)

Repository names below are the post-W18-R2 names (`transverse-interp → interp`, `siliquant → quant`, etc.).

| Repository | PRs seen | Recent open items that matter here |
|---|---:|---|
| `interp` | 30 | #34 cathedral tomography, #35 mechanistic tomography, #36 SwiGLU Peels 7–9 (W14–W18) |
| `quant` | 100 (page cap) | #205 circuit-aware SwiGLU L27 clipping (W18-A5C) |
| `glimmer` | 1 | #1 4.477 bpw dyadic Schur evaluation path |
| `kernels` | 29 | sm_120 / AVX-512 lines |
| `train` | 3 | exact ES certificates, weight-space surgery |
| `stack` | 8 | cert consolidation; `research/hbri-platos-key` paper |
| `loop` | 1 | exact Riccati ultrametric certificate |
| `sense` | 11 | exact EDP rail certificate |
| `gemma` / `qing` | 5 / 3 | engines, mostly merged |

## 2.2 W18 and Dec-20 wave items

| # | Local artifact | Class | Live destination / evidence |
|---:|---|---|---|
| 1 | W18-A5C `RECEIPT_W18A5C_COMPLETE.md`; L24–27 gate/value isolation, 0.35–1.00 2-bit clip rescue, bit-convexity barrier | `CAPTURED_OPEN_PR` | `quant#205` (files: README, `run.py`, `results_complete.json`, `verify_results.py`) |
| 2 | W18-A E1 braid receipt (`RECEIPT_W18A_SILIQUANT_BRAID.md`) | `CAPTURED_OPEN_PR` | `interp#36` (file `swiglu-circuit-map/RECEIPT_W18A_SILIQUANT_BRAID.md`) |
| 3 | W18-D interp packaging | `CAPTURED_OPEN_PR` | `interp#36`, head commit `d5c95295a8f04c23f48b3f2afd071b38db2b5700` |
| 4 | W18-A2 / A3 / A4 / A5 / A5B | `INCOMPLETE` | No full E2/E3 parity; A4 failed batched/unbatched logit parity at 9.6e-5 > 1e-5. Not stranded. |
| 5 | W18-P3 headline paper “When a Value Brake Fails to Predict Bit Allocation in Qwen2.5” | **STRANDED_NEEDS_PR** | `Moissanite-Labs/interp` `papers/value-brake-bit-allocation/` + `docs/paper/value-brake-bit-allocation/` |
| 6 | `LXE_PORTFOLIO_TRIAGE_W18.md` + LXE author graph | **STRANDED_NEEDS_PR** | `Moissanite-Labs/stack` `research/lxe-portfolio-triage-2026-12/` |
| 7 | W18-LXE2 sibling audit: q4x advanced-index Cholesky retry bug reproduced; qfnx stale-cache risk | External upstream candidate | `lxe/q4x`, `lxe/qfnx` (not a Moissanite repo; `QUEUED_FOR_PI_SIGNOFF`) |
| 8 | COPS Lean-112 declaration coverage (28 + 91 declarations; 41 tests × 3 modes) | External upstream candidate | `cops` PR branch `fix/lean-112-declaration-coverage`; claim issue staged, not opened |
| 9 | ML wave Dec-20 batches A–D (28 portals) | External findings | muat corrections, FERN identities, weird-silicon PTE decode, NoModem, JEPA/PRH, REINFORCE-K. No PR filed. |
| 10 | W18-R3/R3B HF card cleanup | Operational (HF metadata) | `w18r3b_*` logs and `w18r3b_push.log` exist; `RECEIPT_W18R3B_HF_CLEANUP.md` was **never written**; no repo PR. |
| 11 | W18-R1/R2 mass rename | Completed operation | 13 GitHub repos, 67 HF repos; receipt W18-R2. |
| 12 | W18-R4 repo readmes | `CAPTURED_OPEN_PR` | e.g. `Moissanite-Labs/vertical#5`; PRs created per repo. |
| 13 | Glimmer M1 Max runbook + 3080 handoff + prereg | `CAPTURED_MAIN` | `Moissanite-Labs/glimmer` `reference/runbook/muse_glimmer_1_5_m1_max_quantization_guide.md`, `HANDOFF_3080_8GB.md`, `prereg_muse_glimmer_15_m1max.json` |
| 14 | Glimmer 4.477 bpw dyadic Schur evaluation path | `CAPTURED_OPEN_PR` | `glimmer#1` |

## 2.3 Stranded items in detail

### S-L1 · Value-Brake headline paper → `interp`

- **Files:** `scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex` (SHA-256 `cd847fb8dc17a2378f745058bb27f0e64944b9c3e2ce49a3b8c71a55d05e19a9`), `paper.pdf` (`32e0290759097b13ca5b1ce5c7e1c47dd12b2af660dfd4e7e1e015838d953cad`), plus `figures/`, `references.bib`, `CITATION_AUDIT_W18P1.md`.
- **Staged but not pushed:** `scratch/pr_stage_w18p5_interp_site/` has the same `paper.tex` under `papers/value-brake-bit-allocation/` and an uncommitted reorganization of `docs/paper/` (tracked renames of the sleep-consolidation page, new `scripts/build_value_brake_reader.py`, `scripts/value_brake_page_template.html`). `git log` in that worktree still ends at `6460996` (interp#23); nothing was committed.
- **Published elsewhere:** the PDF is on AlphaXiv (`pdfId e16da79e-1d0b-436e-96d6-b36dd268908f`, upload `200`), so the *paper* is public, but the repository and site are not updated.
- **PR scope (one line):** “Add the Value-Brake bit-allocation paper and its reader page to `papers/` and `docs/paper/`.”

### S-L2 · LXE portfolio triage → `stack`

- **File:** `scratch/lpi206_ml_campaign/LXE_PORTFOLIO_TRIAGE_W18.md` (SHA-256 `d72da00da65b566681880978b9269a8c0fb4be99c3fa1f02f2371f7ef5575621`), with `lxe_author_graph.json`, `lxe_author_graph_full.json`, `INTERPOSE_W18_LXE.json`.
- **Content:** 301 public repos triaged (HIGH / REVIEW / OTHER), license column, top siblings `dsx, m5x, q4x, nbx, qfnx, volta, switchyard, pocket-engine`; inbound/outbound ideas are explicitly `QUEUED_FOR_PI_SIGNOFF` and **none submitted**.
- **PR scope:** a research note, not code: “Record the 301-repository LXE triage and the six high-signal inbound/outbound candidates.”
- **Caveat:** the triage is metadata-based routing, not a source audit, and the report says so.

## 2.4 External upstream candidates (not `STRANDED_NEEDS_PR` against Moissanite repos)

These are verified local findings whose correct home is somebody else's repository. They are listed so the work is not lost, but they are not counted as Moissanite stranded PRs.

| Finding | Local evidence | Suggested upstream |
|---|---|---|
| q4x advanced-index Cholesky retry bug reproduced | W18-LXE2 receipt | Issue/PR on `lxe/q4x` |
| qfnx cache stale-input risk (pending end-to-end reproduction) | W18-LXE2 receipt | Issue on `lxe/qfnx` after reproduction |
| COPS Lean-112 declaration coverage: CopsonInequality 18→28, CopSOSConvex 43→91, Python/C17 byte-identical, 41 tests × 3 modes | `portals/ml_wave_dec20/RECEIPT_STAGE_COPS_PR.md`, `PR_BODY_COPS_112.md` | `cops` PR (claim issue first) |
| Murph audit: `LEAN_DEF_GAP` + genuine open conjecture; witnesses `murph_true`, `laws_do_not_decide` compiled | `portals/yuj1r0/RECEIPT_MURPH_CONJECTURE_AUDIT.md` | Optional hygiene note to `yuj1r0/murph-conjecture`; no refutation PR |
| muat T4 correction; FERN descent identities; weird-silicon PTE adapter decode; NoModem PHY observations | `portals/ml_wave_dec20/REPORT_BATCH_*` | Per-project issues, only after independent reproduction |

## 2.5 What Part 2 means

- **The W18 research wave is almost fully captured:** `quant#205` holds the completed A5C suite, and `interp#36` holds W18-A and W18-D. `glimmer` main already holds the M1 Max runbook, the 3080 handoff and the preregistration.
- **2 Moissanite-targeted PR bundles are stranded:** the Value-Brake paper/site (S-L1) and the LXE triage note (S-L2).
- **5 external findings** need upstream issues/PRs, not Moissanite PRs.
- **W18-R3B has no receipt** (the file was never written), so the HF-card cleanup cannot be declared complete from the local record even though logs exist.

---

# Part 3 — Drop-in consumer HF blueprint (LPI-224)

## 3.1 Premise check, and the design rule

Raz's complaint is right in substance. On the Hub today:

| Current release | Bytes | Format | Consumer reality |
|---|---:|---|---|
| `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | 16,754,645,022 B = **15.60 GiB** (38 files) | Custom safetensors + `cathedral.py` / `load_cathedral.py` | Needs a custom loader; does not fit 8 GB; no standard runtime. |
| `ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` | 8,770,087,246 B = **8.17 GiB** (9 files) | Custom `.slqw` pack | Fits 8 GB only with the custom engine. |
| BF16 base (`meta-models/Muse-Glimmer-1.5-30B`) | 55.46 GiB | BF16 | 60 GB class; needs 64 GB. |

The “60 GB” figure is the BF16 checkpoint (55.46 GiB); the dyadic release itself is 15.60 GiB. The custom-loader and non-consumer-card criticisms are exactly correct either way.

**Design rule for every blueprint below.** The scientific technique must be *baked into ordinary tensors* so that stock software loads the file with zero Moissanite code:

1. exact gauge folds (`G1` zero-centered RMSNorm, `G2` global-NoPE `H₈ ⊗ Had.16.3`, `D_v` on gated attention),
2. Hessian/activation importance calibration (PC-WSC with Wilkinson `a=0.01` damping),
3. per-tensor bit allocation by a pure-ℚ Pareto-Lagrangian,
4. extended clipping grid 0.35–1.00 on `W_down`,
5. DRQ integer codes packed into the *standard* block layout,
6. `k_proj`/`v_proj` pinned BF16 (only 338 MiB total).

The runtime only ever sees standard GGUF / compressed-tensors / MLX tensors.

## 3.2 Base model census (exact, from the verified plan)

`29,776,626,688` parameters in 1,436 tensors, BF16 55.46 GiB. Language model `27,854,780,928`; vision tower + adapter `1,921,845,760`. 52 LM layers, `[Local, Local, Local, Global]` repeating, 39 local (window 2048) + 13 global NoPE, 2 KV heads, `head_dim 128`. Every quantized linear dimension is a multiple of 256, so Block-16/32/64/128/256 layouts tile with zero padding.

Reference sizes (`params × bpw / 8`, decimal GB and GiB):

| bpw | Full model GB | GiB | LM-only GiB |
|---:|---:|---:|---:|
| 2.000 | 7.444 | 6.932 | 6.483 |
| 2.125 | 7.909 | 7.366 | 6.891 |
| 3.000 | 11.166 | 10.399 | 9.725 |
| 3.500 | 13.027 | 12.132 | 11.346 |
| 4.000 | 14.888 | 13.865 | 12.967 |
| 4.500 | 16.749 | 15.599 | 14.588 |
| 4.8266 | 17.966 | 16.732 | 15.648 |
| 5.000 | 18.610 | 17.331 | 16.209 |
| 5.500 | 20.471 | 19.065 | 17.830 |
| 6.000 | 22.332 | 20.798 | 19.451 |
| 6.510 | 24.231 | 22.567 | 21.107 |
| 8.5636 | 31.874 | 29.685 | 27.760 |

KV cache (from the verified geometry): 39 local layers are constant 78 MiB BF16; 13 global layers are 13,312 B/token BF16. At 4k/32k/128k: Q8 `0.10 / 0.29 / 0.94 GiB`; Q4 `0.09 / 0.20 / 0.58 GiB`; SiliQuant `3bK/3bV` `0.09 / 0.15 / 0.39 GiB`.

---

## Blueprint 1 (flagship) — GGUF for llama.cpp / Ollama / LM Studio

**1. Target base and exact standard format.** `meta-models/Muse-Glimmer-1.5-30B` → GGUF v3, standard K-quant block types + `IQ` where useful, `general.quantization_version` stock, tensor-type overrides in metadata only. Optional separate `mmproj` for the vision tower. Runtime: stock `llama.cpp` (the pinned revision already builds `src/models/muse-glimmer.cpp` and `dflash.cpp`), Ollama, LM Studio.

**2. Exact download size and peak consumer VRAM** (LM-only unless stated; KV Q8; 0.6 GiB runtime overhead):

| Tier | Mix | Weights | + KV | Peak | Fits |
|---|---|---:|---:|---:|---|
| **A · 24 GB** | 5.5 bpw average, K/V BF16, embed/head 6-bit, MLP 5–6-bit, attn q/gate/o 6-bit | 17.83 GiB (19.15 GB) | 0.29 @32k | **~18.7 GiB** | RTX 3090/4090 24 GB, 32 GB unified. Add vision mmproj 8-bit (+1.79 GiB) and 8k KV → 20.5 GiB; add 1.8 GiB drafter → 22.3 GiB (8k only). |
| **B · 16 GB** | 4.0 bpw average, K/V BF16, vision 4-bit optional | 12.97 GiB (13.93 GB) | 0.12 @8k | **~13.7 GiB** (14.6 with vision) | RTX 4060 Ti/4070 16 GB, 16 GB unified |
| **C · 8 GB** | 2.0 bpw average, K/V BF16, text-only, vision on CPU | 6.48 GiB (6.96 GB) | 0.09 @4k | **~7.0 GiB** | RTX 3070/4060 8 GB (edge; no vision, no drafter) |

**3. What Moissanite science is inside the standard format.** Exact `G1`/`G2`/`D_v` folds; `imatrix` built from PC-WSC Hessian importance instead of raw activation magnitude; Pareto-Lagrangian per-tensor allocation (pure `Fraction`); extended 0.35–1.00 clipping on the last-layer `W_down`; DRQ codes written into ordinary K-quant blocks; K/V BF16. The stock loader sees a normal GGUF.

**4. Falsifiable benchmark comparison** (matched bytes within 0.5%):

- Baseline: stock `llama-quantize` at the same size (`Q5_K_M` for A, `Q4_K_M` for B, `Q2_K` for C), no Moissanite calibration.
- Held out: WikiText-2 32,768 tokens; 8,192 Python tokens; GSM8K 200; MATH-500; HumanEval+ 164; 12 reasoning prompts; 4 vision probes in tier A.
- Metrics: mean KL (nats) vs BF16, PPL, accuracy, decode tok/s (batch 1), prefill tok/s, peak VRAM MiB.
- **Pass gate:** KL ratio `ours/naive ≤ 0.80` with the 95% paired-bootstrap upper bound < 0.90; no more than 1 pp loss on math or code vs naive; tok/s ≥ 0.95× naive. Predicted from W18-A5C at 2 bits: KL 0.6176→0.1269 (4.87×) base, 0.6362→0.1254 (5.07×) instruct. At 4 bits the predicted gain is smaller (≥20%). If the gate fails, publish the negative (SOP-25).

**5. Compute.** Calibration 1M tokens: 1× H200 60–90 min (`$5–8`) or M1 Max 8–14 h (`$0`). Quantization: CPU 30–60 min (`$0`). Eval: H200 2 h (`$10`) or local 3080 overnight per tier. Tier A+B total `≤ $18` HF Jobs; tier C `$0` (local).

---

## Blueprint 2 — vLLM `compressed-tensors` W4A16 (NVIDIA datacenter/consumer 16–24 GB)

**1. Target base and exact standard format.** Same base → `compressed-tensors` packed-quantized W4A16 (GPTQ-style), group 128, symmetric, `desc_act=false` for full vLLM compatibility, per-tensor `config_groups` overrides. Runtime: stock `vLLM` (no plugin). K/V and norms left unquantized.

**2. Exact download size and peak VRAM** (FP8 KV, 0.9 GiB runtime):

| Tier | Mix | Weights | Peak | Fits |
|---|---|---:|---:|---|
| **A · 24 GB** | MLP W4, attn q/gate/o W8, embed/head W8, vision W8, K/V BF16 | 18.66 GiB (~20.0 GB) | **~19.7 GiB** @32k | 24 GB card; 32 GB unified |
| **B · 16 GB** | all LM linear W4, K/V BF16, embed/head W4, vision off | 13.68 GiB (~14.7 GB) | **~14.7 GiB** @8k | 16 GB card |

**3. What Moissanite science is inside.** Hessian-damped PC-WSC + 2-round DRQ baked into GPTQ integer weights; Wilkinson tube guard `a=0.01` on well-conditioned layers and `a_c = max(0, ε_H λ₁ − λ_min)` at Cholesky cliffs; Pareto allocation; exact folds. vLLM reads a normal GPTQ checkpoint.

**4. Falsifiable benchmark comparison.** Baseline: stock uniform GPTQ W4A16 g128 at the same file size. Same held-out sets plus throughput (output tok/s, TTFT, prefill tok/s) on the target GPU. **Pass gate:** KL ratio ≤ 0.80 (upper CI < 0.90), ≤1 pp math/code loss, throughput ≥ 0.98× baseline (the format is identical, so any slowdown is a bug).

**5. Compute.** GPTQ calibration on 1× H200 1–2 h (`$5–10`); vLLM eval 1–2 h (`$5–10`); total `≤ $20`. A 3080 can run calibration with layer streaming in 10–16 h (`$0`).

---

## Blueprint 3 — MLX mixed-bit for Apple Silicon (16–32 GB unified)

**1. Target base and exact standard format.** Same base → MLX safetensors with standard per-path `config["quantization"]` (affine, group size 64), loadable by stock `mlx-vlm`/`mlx-lm`. No custom Metal kernel: Online-FWHT is deliberately **excluded**, because it is the one technique that would require custom kernels. Gauge folding is exact and needs no kernel.

**2. Exact download size and peak memory** (OS reserve 2–3 GiB; KV Q8):

| Tier | Mix | Weights | Peak | Fits |
|---|---|---:|---:|---|
| **A · 32 GB unified** | MLP 4-bit (4.5 bpw eff.), attn q/gate/o 6-bit (6.5), embed/head 8-bit (8.5), vision 8-bit, K/V BF16 | 18.97 GiB (~20.4 GB) | **~24.1 GiB** @32k + drafter | M1/M2/M3 Max 32 GB |
| **B · 16 GB unified** | MLP 3-bit (3.5), attn 4-bit (4.5), embed/head 6-bit (6.5), vision off, K/V BF16 | 13.05 GiB (~14.0 GB) | **~15.2 GiB** @4k | 16 GB unified (M1 Pro/M2 16 GB) |

Note the MLX overhead: at group size 64, BF16 scales+biases add 0.5 bpw, so “4-bit” is 4.5 bpw effective. That is why tier B needs 3-bit MLP on 16 GB.

**3. What Moissanite science is inside.** Exact gauge folds only; Pareto allocation; DRQ codes packed into standard MLX affine `weight/scales/biases`; K/V BF16. No runtime changes.

**4. Falsifiable benchmark comparison.** Baseline: stock `mlx_lm.convert -q --q-bits 4 --q-group-size 64` at matched bytes. Metrics: mean KL, PPL, GSM8K, decode tok/s, prefill tok/s, peak RSS MiB on the same M-series host. **Pass gate:** KL ratio ≤ 0.80 (upper CI < 0.90), ≤1 pp math loss, tok/s ≥ 0.95× baseline.

**5. Compute.** Fully local on the M1 Max 64 GiB: calibration 8–14 h, packing 1 h, eval 4 h → `$0` cloud.

---

## 3.3 Shared protocol, kill gates and dollar table

**Byte matching.** Every comparison file must be within 0.5% of the reference bytes; record exact bytes and SHA-256.

**Zero-custom-loader test.** Each release must run its own model card commands with stock binaries in a clean container:
`llama-cli -m model.gguf -p ...` · `ollama run` · `vllm serve ... --quantization compressed-tensors` · `mlx_lm.generate --model ...`. Any Moissanite import in the instructions fails the release.

**Kill gates.**
1. KL gate fails → do not call it “beats naive”; publish the negative.
2. Math/code drop > 1 pp vs naive → re-run the allocation with a higher arithmetic floor.
3. Any tier that needs a custom loader → reject.
4. Any 8 GB tier that cannot hold weights + KV + runtime → label “text-only, vision offloaded”, never “fits”.
5. Any claim of below-FP32 PPL at positive KL → label it logit-norm/temperature damping, not a free win (the W18-A5C mechanism finding).

**Compute and dollars.**

| Stage | Local 3080 8 GB / M1 Max | Cloud 1× H200 `$5.00/h` |
|---|---|---|
| Shared calibration (1M tokens, once, reused by all three formats) | M1 Max 8–14 h `$0`; 3080 layer-streamed 10–16 h `$0` | 1–1.5 h `$5–8` |
| GGUF build (CPU quantize) | 0.5–1 h `$0` | not needed |
| GGUF eval, 3 tiers | ~24 h per tier on 3080 | 2 h `$10` |
| vLLM GPTQ build + eval | 10–16 h build on 3080 | 3–4 h `$15–20` |
| MLX build + eval | M1 Max 13–19 h `$0` | not needed |
| **Recommended greenlight** | **Calibration + eval on 1× H200** | **$15–28 total**, inside the T5 `$14.50` HF ask if only one tier of each format is evaluated; `$8` if calibration is local |

**Why this beats the current releases.**
- Same or smaller bytes than the 15.60 GiB dyadic release, but stock `llama.cpp`/vLLM/MLX loads it.
- 8 GB tier exists at 7.0 GiB (text-only) without the `.slqw` engine.
- 16 GB tier runs the full LM plus optional 4-bit vision.
- Quality is the falsifiable variable: at matched bytes, the calibrated mix must beat naive by ≥20% KL at 4-bit and ≥50% at 2-bit (measured 4.87×/5.07× at 2-bit on Qwen2.5-1.5B).

---

# Appendix A — SHA-256 of cited local artifacts

| Path | SHA-256 |
|---|---|
| `scratch/daze_1218_artifact3/RECEIPT_DAZE_ARTIFACT3.md` | `ab91dff546f7dd30868c9183bcf612ffa012e95610baf3ad9d13b22e9a08d042` |
| `scratch/daze_1218_artifact3/verify_daze_artifact3.py` | `4009b8879a754f7b6bde77817a462fc951a65695566b08a84a39fbd3f00da736` |
| `scratch/daze_hint_peel_astra/DazeHintOperators.lean` | `0ece75caa7b768dc499c150fef956612931c5c05c2fa3da8554b70e761a4238a` |
| `scratch/lpi186_holospheric_recursion/verify_holospheric_shots.py` | `e2eecf7589c9114dcd89e682005ec873c032a22aaf8a6614b9b36937931746ae` |
| `scratch/lpi186_holospheric_recursion/RECEIPT.md` | `7d3302ab39cf0f63f74e7b1f7b8c482e83fe2541e621fe953b0a8addc1a4946e` |
| `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md` (captured in #287) | `5852ee22bd49ac98b64391a40d87b14d43af542af46893e999fd09849096fd51` |
| `scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex` | `cd847fb8dc17a2378f745058bb27f0e64944b9c3e2ce49a3b8c71a55d05e19a9` |
| `scratch/pr_stage_w18p5_interp_site/papers/value-brake-bit-allocation/paper.tex` | `cd847fb8dc17a2378f745058bb27f0e64944b9c3e2ce49a3b8c71a55d05e19a9` |
| `scratch/lpi206_ml_campaign/interp_headline_paper/paper.pdf` | `32e0290759097b13ca5b1ce5c7e1c47dd12b2af660dfd4e7e1e015838d953cad` |
| `scratch/lpi206_ml_campaign/LXE_PORTFOLIO_TRIAGE_W18.md` | `d72da00da65b566681880978b9269a8c0fb4be99c3fa1f02f2371f7ef5575621` |
| `scratch/lpi206_ml_campaign/RECEIPT_W18_QUANT_PR.md` | `5139ccedaa15e169f90ac1adbf1bf9f1508c0b1c216076d58b67dc1b50575f34` |
| `scratch/pr_stage_w18_quant/.../results_complete.json` | `48ab95c0f1b623add09c3106979125112004e0a56db4560f9ae63a2c9d5f313a` |
| `scratch/lpi206_ml_campaign/RECEIPT_W18_LXE_FERRITE_MGX.md` | `ab59689d7c03f21a4bd81787b5167047b560f8d222d6b2f44ea53f3c434193e4` |
| `share/12-18/daze-core-2026-12-19.tar.gz` | `e2d4de138acc5447b6a61ef664445bc5c733d6bc952fcdf18950def735aa06d8` |

# Appendix B — Reproduction commands used (read-only)

```bash
gh pr list -R Foundation-0/math0 --state all --limit 100
gh api "repos/Foundation-0/math0/pulls?state=open&per_page=100" --paginate
gh pr view 287 -R Foundation-0/math0 --json files
gh search code "DazeHintOperators" --repo Foundation-0/math0
gh pr view 205 -R Moissanite-Labs/quant --json state,files
gh api repos/Moissanite-Labs/glimmer/git/trees/main?recursive=1
sha256sum <cited files>
```

No command in this report wrote to GitHub or the Hugging Face Hub.
