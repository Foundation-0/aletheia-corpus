# Value-Recovery Probe 1 — Exhaustive Audit of All 114 Tracks, All 240 `publish/*` Repos, HF Artifacts & Buried Standalone Code (`SOP-13` / `SOP-14`)

- **Audit Date:** `2026-11-25` | **Auditor:** `@fractals-probe` | **Scope:** 100% ground-truth filesystem inspection + live read-only GitHub (`gh` across all `5` public orgs: `Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`, `Proven-Commons` + `1337isnot1337/verifier#1`, `1,754` org PRs inspected) + live public Hugging Face API (`ahrazzle`).
- **Guardrails Enforced:** CPU-only, `0` GPU touch, `0` GitHub writes/pushes, `0` personal path leaks, `0` CRLF.

---

## Executive Dashboard (100% Ground-Truth Accounting)

### 1. All `114/114` Expedition `track-*` Directories

| Primary Classification | Count | Share | Summary |
|---|---:|---:|---|
| `SHIPPED_MERGED` | **69** | `60.5%` | Merged on `Foundation-0/*`, `Moissanite-Labs/*`, or `aska-physical/*` (`aletheia`, `siliquant`, `math0`, `cave-expedition`, `point-charges`, `optifab`) |
| `SHIPPED_OPEN_PR` | **26** | `22.8%` | Live open PRs awaiting merge (`aletheia`, `math0`, `siliquant`, `point-charges`) |
| `SHIPPED_STANDALONE_OR_HF` | **9** | `7.9%` | Promoted to standalone `Moissanite-Labs/silikernels` (`S49b, S52, S58, S63, S68, S69, S71, S74`) and/or live `huggingface.co/ahrazzle/*` (`S74` 10 models, `S95` 3 models + 1 dataset) |
| `ACTIVE_OR_QUEUED` | **1** | `0.9%` | `Track S106` (Phase 1A live in `aletheia#97`, Phase 2 blind GPU gauntlet actively running on RTX 3080); plus `PREREG-S107..S111` / `EXP-Q07..Q13` in `EXPERIMENTATION_QUEUE.md` |
| **`STRANDED_VERIFIED`** | **8** | `7.0%` | Verified/audited locally & in open bulk archive `aletheia-corpus#1`, **NEVER pushed to any live specialist repo PR or HF** (`S17, S18, S19a, S19b, S20b-gate8-live-eval, S20c, S20e, S21c`) |
| **`STRANDED_PARTIAL_OR_STALLED`** | **1** | `0.9%` | Built locally, stalled before report & audit (`track-s21e-escher-metamorphosis-symmetry-bridge`: 4 files, NO `REPORT.md`, `CS-22` backlog) |
| **TOTAL `track-*` ON DISK** | **114** | **100.0%** | **Zero unaccounted tracks** |
| *Secondary Overlay: `BURIED_STANDALONE_CANDIDATE` (`SOP-14`/`SOP-13`)* | **24** | `21.1%` | High-value reusable CLIs, Rust/C/CUDA engines, publishers, routers, compilers, or v2.1 gates buried inside `evidence/`, `studies/`, or open PRs |

### 2. All `240/240` `publish/*` Git Clones (`30` Flagged: `29` Unpushed Branches + `1` Dirty Tree)

| Bucket | Count | Verdict |
|---|---:|---|
| **Bucket A — GENUINELY STRANDED UNPUSHED / UNCOMMITTED WORK** | **3** | **CRITICAL RECOVERY:** `aletheia-v21-proposals` (`+2,356` L `supervision_airlock.py` + R5 tests + 2 proposals MISSING from `aletheia` `main`, ZERO PR!), `sc-warp-fix-issue16` (DIRTY 11 modified files `+546/-62` + untracked test fixing STILL-OPEN `siliconcordat/warp#16`!), `cave-expedition` (`expedition/wave2-portal-sync` 16 commits diverged from `cave-expedition#1`) |
| Bucket B — Already Pushed (Exact Commit SHA Live on Merged/Open PR) | **9** | No lost code; local clones simply lack `refs/remotes/origin/<branch>` tracking ref |
| Bucket C — Superseded Local Drafts (Newer Commit Already Merged/Open on Remote PR) | **13** | Verified ancestor/superseded by newer remote head; safe to prune after spot-check |
| Bucket D — Collaborator / Foreign PR Checkouts (Read-Only Review Clones) | **5** | Other authors' PRs checked out for review (`orda-aska`, `mcproof`, `warp`, `fibral-rigidity`) |
| Clean Synced Clones (`0` unpushed commits, `0` dirty files) | **210** | Clean |
| **TOTAL `publish/*` DIRS** | **240** | **100.0% accounted for** |

### 3. Local Checkpoints, Models & Datasets (`hf-releases/` + `hf-datasets/` + `track-*`)

- **`hf-releases/` (`11` directories, `18.61 GB`):** **`100.0%` PUBLISHED LIVE ON HUGGING FACE (`ahrazzle`, `14/14` public repos, `private=False`):** `10/10` Siliquant quantized models (`15.61 GB`) + `3/3` Track S95 specialist models (`aletheia-{scribe,weaver,prover}-0.5b`) + `1/1` S95 companion dataset (`aletheia-specialists-s95-datasets`, `3.00 GB`). **Zero un-uploaded trained models or quantized checkpoints remain locally!**
- **`hf-datasets/` (`9` directories, `1.08 GB`):** `4` upstream third-party public corpora mirrors (`flyem-male-cns-v1`, `islamic-scientific-heritage-{text,meta}`, `bayt-al-hikma-ref`) + `5` local web/repo reconnaissance caches (`wave6..9`, `siliquant-live-recon`). **Zero un-uploaded original curated datasets.**
- **Track-local data/media (`2` tracks):** `S30` (`3 × 48 KB` M1 Max JSONL inputs — already merged in `siliquant#63`) and `S53` (`5.76 MB` `0o600` local raw `.wav` microphone capture — intentionally withheld off GitHub for privacy; receipts merged in `aletheia#67`).
- **Top-level sibling repos (`Projects/`):** `silikernels` (`Moissanite-Labs/silikernels`, LIVE PUBLIC, `27` files) and `ml-os` (`Moissanite-Labs/ml-os#7`, MERGED @ `bf24ac10`).

---

## 1. Critical Findings — Stranded Tracks & Buried Standalone Candidates

### 1.1 All `8` `STRANDED_VERIFIED` Tracks (Verified Locally & Bulk-Archived in Open `aletheia-corpus#1`, NEVER Shipped to a Live Specialist Repo PR)

| Track | Files | Size | Audit Status | What Was Built | Why Stranded & Recommended Destination |
|---|---:|---:|---|---|---|
| `track-s17-zone-canon-sylvester-inertia` | `5` | `132.5 KB` | VERIFIED (`AUDIT-114R3`) | [ZONE_SYLVESTER_AUDIT_REPORT.md] # AUDIT-114: Cross-Org Exact-Operator Unification (`zone-canon-v0`, Exact-$\m | Verified R3, never pushed to a specialist repo PR; `zone-canon-v1` descendant shipped later in `S98` (`aletheia#92`). |
| `track-s18-biomimetic-structural-operators` | `5` | `140.9 KB` | VERIFIED (`AUDIT-117`) | [BIOMIMETIC_OPERATORS_REPORT.md] # AUDIT-117: Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Biomimetic Structural Operato | 4 downstream studies shipped (`3` merged + `1` open), but umbrella Track S18 cross-repo certifier itself was never pushed to `math0`/`aletheia`. |
| `track-s19a-torus-activity-tomography` | `5` | `149.8 KB` | VERIFIED (`AUDIT-118A`) | [TORUS_ACTIVITY_REPORT.md] # AUDIT-118A (`track-s19a-torus-activity-tomography`): Meta-Recursive Activity, Pro | Verified meta-recursive process/activity tomography certifier; archived only locally & in open `aletheia-corpus#1`. |
| `track-s19b-torus-content-weaving` | `5` | `164.3 KB` | VERIFIED (`AUDIT-118B`) | [TORUS_CONTENT_REPORT.md] # AUDIT-118B — Meta-Recursive Content Torus-Knot Weaving & Missed-Discovery Mining ( | Verified content torus-knot weaving certifier; archived only locally & in open `aletheia-corpus#1`. |
| `track-s20b-gate8-live-eval` | `5` | `79.9 KB` | VERIFIED (`AUDIT-119B-LIVE-R2`) | [GATE8_LIVE_EVAL_REPORT.md] # Track S20b Post-Freeze Live Gate-8 Evaluation (`AUDIT-119B-LIVE`) / - **Oracle C | Post-freeze live Gate-8 empirical evaluation passed R2 audit (`AUDIT-119B-LIVE-R2`), NEVER pushed to `siliquant`! |
| `track-s20c-physical-telemetry-portal` | `11` | `287.1 KB` | VERIFIED (R2, Atlas §5) | [PHYSICAL_TELEMETRY_REPORT.md] # Track S20c — Real Public Raw Physical Telemetry Portal (MP-04) / - **Track ID | Verified MP-04 real public physical telemetry falsification portal; NEVER pushed to any specialist repo PR. |
| `track-s20e-sokoban-coupled-farkas-obstructions` | `5` | `212.3 KB` | VERIFIED (Atlas §5) | [SOKOBAN_FARKAS_AUDIT_REPORT.md] # Track S20e: Coupled Multi-Entity Farkas Dual Cuts & Deadlock Obstructions o | Executable pure-Q coupled Farkas dual-cut certifier on open Sokoban rooms `III-14/20/21`; NEVER pushed (`math0#9` is prose only!). |
| `track-s21c-aska-physical-zone-b-tomography` | `5` | `88.8 KB` | VERIFIED (`AUDIT-121CR`) | [ASKA_ZONEB_TOMOGRAPHY_REPORT.md] # Track S21c — Cross-Org `aska-physical` Zone-B, `NaN`-Swallowing & `-O` Bar | Atlas §5 marks `Local verified (candidate)`; its downstream fixes merged across `aska-physical`, but the reusable AST scanner itself was never shipped. |

### 1.2 All `1` `STRANDED_PARTIAL_OR_STALLED` Track

| Track | Files | Size | Status | Contents & Gap |
|---|---:|---:|---|---|
| `track-s21e-escher-metamorphosis-symmetry-bridge` | `4` | `98.6 KB` | UNAUDITED / PAUSED (`CS-22` backlog) | `metamorphosis_symmetry_{oracle,audit,certificate.json}`, `test_metamorphosis_symmetry_r5.py` — missing `REPORT.md` & Zone-B audit (`CS-22` backlog). |

### 1.3 All `24` `BURIED_STANDALONE_CANDIDATE` Tracks (`SOP-14` / `SOP-13` Extraction Backlog)

| Track | Current Home | Buried Reusable Asset | Recommended `SOP-14` / `SOP-13` Target |
|---|---|---|---|
| `track-s15c-e8had-simd-ballpack` | `SHIPPED_MERGED` (https://github.com/Moissanite-Labs/siliquant/pull/36) | (`e8had_simd_bench.c` not yet in `silikernels`) | Merged in `siliquant#36` (`studies/audit115r-e8had-simd-ballpack/`); C11 AVX2/FMA kernel bench not yet extracted to `silikernels`. |
| `track-s15d-e8-leaf-stage1-attack` | `SHIPPED_MERGED` (https://github.com/Moissanite-Labs/siliquant/pull/39) | (`e8_stage1_bench.c` not yet in `silikernels`) | Merged in `siliquant#39` (`studies/audit116r-e8-leaf-stage1-attack/`); branchless C11 Stage-1 kernel not yet in `silikernels`. |
| `track-s17-zone-canon-sylvester-inertia` | `STRANDED_VERIFIED` (Local + `Foundation-0/aletheia-corpus#1` (OPEN archive)) | (pure-Q Sylvester inertia + `zone-canon-v0`) | Verified R3, never pushed to a specialist repo PR; `zone-canon-v1` descendant shipped later in `S98` (`aletheia#92`). |
| `track-s19c-zone-b-fuzzer` | `SHIPPED_OPEN_PR` (https://github.com/Foundation-0/aletheia/pull/32) | (`aletheia/zone_b_fuzzer.py` unmerged in open PR #32) | Core 4-surface Zone-B adversarial fuzzer used across 80+ tracks; STILL UNMERGED in open `aletheia#32`. |
| `track-s19d-aletheia-v21-magnetic-field-upgrades` | `SHIPPED_OPEN_PR` (https://github.com/Foundation-0/aletheia/pull/32) | (`magnetic_field_v21.py`, `dual_verifier_router.py`, `strict_cert_io.py`, `pre_push_gate.py` unmerged in PR #32) | Executable v2.1 magnetic-field operational gates STILL UNMERGED in open `aletheia#32`. |
| `track-s20d-claim-to-witness-tomography` | `SHIPPED_OPEN_PR` (https://github.com/Foundation-0/aletheia/pull/32) | (`aletheia/claim_witness.py` unmerged in open PR #32) | Claim-to-witness tomography operator STILL UNMERGED in open `aletheia#32`. |
| `track-s21c-aska-physical-zone-b-tomography` | `STRANDED_VERIFIED` (Local + `Foundation-0/aletheia-corpus#1` (remediations merged: `cfrp-truss#6/#7`, `impedence-analyzers#3/#6`, `funi-frame#4`, etc.)) | (reusable cross-repo AST NaN/-O/Zone-B scanner never pushed) | Atlas §5 marks `Local verified (candidate)`; its downstream fixes merged across `aska-physical`, but the reusable AST scanner itself was never shipped. |
| `track-s49-rtx3080-siliquant-a16-cuda-tomography` | `SHIPPED_MERGED` (https://github.com/Moissanite-Labs/siliquant/pull/81) | (`rtx3080_siliquant_a16_kernels.cu` 91 KB not yet in `silikernels`) | Merged in `siliquant#81`; 91.3 KB `sm_86` CUDA kernel file not yet promoted to `Moissanite-Labs/silikernels`. |
| `track-s52-aletheion-silicon-kernel-foundry` | `SHIPPED_STANDALONE_OR_HF` (https://github.com/Moissanite-Labs/silikernels + MERGED `siliquant#83` + MERGED `aletheia-shell#9` + OPEN `aletheia#58`) | (`aletheion_fast_mutate.py` 4–8x parallel `/dev/shm` mutator still OPEN in `aletheia#58`) | CUDA/AVX-512 kernels live in `silikernels`, thermal/display guard merged in `aletheia-shell#9`, but parallel mutator `aletheia#58` is still OPEN. |
| `track-s53-beyond-language-sensor-tomography` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/67) | (`sensor_tomography_probe.py` buried in `aletheia/evidence/`) | Merged in `aletheia#67`; local `5.76 MB` raw `.wav` capture (`0o600`) intentionally kept local/private. |
| `track-s54-silq-cs21-boundary-compiler` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/56) | (`silq_cs21_compiler_oracle.py` buried in `aletheia/evidence/`) | Merged in `aletheia#56` (`evidence/`); CS-21 boundary compiler lives only inside evidence bundle. |
| `track-s55-modular-cert-compressor-lean4` | `SHIPPED_OPEN_PR` (https://github.com/Foundation-0/aletheia/pull/63) | (923-byte modular certificate compressor + 10 Lean thms in OPEN `aletheia#63`) | Open Ready PR `aletheia#63`; reusable binary certificate compressor not yet merged or packaged. |
| `track-s60-rtx3080-qwen15b-scale-law` | `SHIPPED_MERGED` (https://github.com/Moissanite-Labs/siliquant/pull/84) | (`rtx3080_qwen15b_kernels.cu` 44.7 KB not yet in `silikernels`) | Merged in `siliquant#84`; `rtx3080_qwen15b_kernels.cu` not yet extracted into `silikernels`. |
| `track-s61-rapl-landauer-cmos-tomography` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/66) | (`rapl_landauer_microkernels.c` not yet in `silikernels`) | Merged in `aletheia#66`; C RAPL/Landauer microbenchmark harness buried in `evidence/`. |
| `track-s62-ceer-lean4-silicon-recursion` | `SHIPPED_OPEN_PR` (https://github.com/Foundation-0/aletheia/pull/68) | (`ceer_actuator.c` + 6 Lean files in OPEN `aletheia#68`) | Open Ready PR `aletheia#68` (37 Lean 4.36.0 theorems + C silicon actuator). |
| `track-s62b-aletheia-ceer-engine` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/70) | (`ceer_engine.py` domain-agnostic CEER CLI/engine buried in `aletheia/evidence/`) | Merged in `aletheia#70`; reusable pure-Z/Q CEER ledger + Lean synthesizer sits only in `evidence/`. |
| `track-s64-silicon-to-universal-exact-isomorphisms` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/65) | (`granular_silicon_microprobe.c` not yet in `silikernels`) | Merged in `aletheia#65`; native C silicon microprobe buried in `evidence/`. |
| `track-s65-two-way-barrier-and-jensen-compute-unlock` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/60) | (`two_way_silicon_probe.c` not yet in `silikernels`) | Merged in `aletheia#60`; native C silicon probe buried in `evidence/`. |
| `track-s74-siliquant-hf-publisher` | `SHIPPED_STANDALONE_OR_HF` (10 live HF models (`huggingface.co/ahrazzle/*-Siliquant-*`) + `Moissanite-Labs/silikernels` + OPEN `siliquant#100` (follow-ups `#106/#108` MERGED)) | (`export_siliquant_hf.py` 970 L + drop-in `transformers` loader still OPEN inside `siliquant#100` `studies/`) | Kernels extracted to `silikernels` and 10 models live on HF, but the production Python publisher/loader CLI itself is still trapped in open PR `siliquant#100`! |
| `track-s88-aletheia-mesh-cli` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/87) | (`aletheia_mesh_engine.py` 1,583 L reusable pure-Q mesh CLI buried in `aletheia/evidence/`) | Merged in `aletheia#87` (16 Lean 4.36.0 thms); full Orders 1–4 & T1–T6 CLI engine deserves first-class `aletheia mesh` subcommand or standalone repo! |
| `track-s95-aletheia-specialist-foundry` | `SHIPPED_STANDALONE_OR_HF` (4 live HF repos (`ahrazzle/aletheia-{scribe,weaver,prover}-0.5b` + `aletheia-specialists-s95-datasets`) + OPEN `aletheia#95`) | (`aletheia_specialist_router.py` 584 L + `rtx3080_s95_foundry_train.py` 1,621 L buried in OPEN `aletheia#95` `evidence/`) | All 3 trained specialist models + dataset LIVE PUBLIC on HF; local router + training foundry code deserves standalone repo `Foundation-0/aletheia-specialists`! |
| `track-s98-5org-trust-boundary-unification` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/92) | (`zone_canon_v1_ref.rs` 608 L zero-dep native Rust canonicalizer buried in `aletheia/evidence/`) | Merged in `aletheia#92` (19 Lean 4.36.0 thms); zero-dep Rust `zone-canon-v1` reference crate deserves standalone `Proven-Commons/zone-canon` repo! |
| `track-s99-optifab-5org-convergence` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/82 (+ `aska-physical/optifab#22` OPEN `optifab/q/`)) | (`optifab/q/` pure-Q Farkas/LP/interval library sitting in OPEN `aska-physical/optifab#22`) | Evidence merged in `aletheia#82`; standalone pure-Q solver package lives in open `optifab#22`. |
| `track-s101-bend2-ptx-loom-compiler-tomography` | `SHIPPED_MERGED` (https://github.com/Foundation-0/aletheia/pull/81) | (Bend 2 / PTX loom compiler tomography oracle in `aletheia/evidence/`) | Merged in `aletheia#81` (`evidence/`). |

---

## 2. Complete `114/114` Track-by-Track Ground-Truth Inventory

| # | Track Directory | Files | KB | Primary Class | Audit Status | Live URL / Ref | `SOP-14` Flag |
|---:|---|---:|---:|---|---|---|---|
| 1 | `track-s15c-e8had-simd-ballpack` | 8 | 205.3 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-115R`) | https://github.com/Moissanite-Labs/siliquant/pull/36 | YES |
| 2 | `track-s15d-e8-leaf-stage1-attack` | 8 | 311.4 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-116R`) | https://github.com/Moissanite-Labs/siliquant/pull/39 | YES |
| 3 | `track-s17-zone-canon-sylvester-inertia` | 5 | 132.5 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-114R3`) | Local + `Foundation-0/aletheia-corpus#1` (OPEN archive) | YES |
| 4 | `track-s18-biomimetic-structural-operators` | 5 | 140.9 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-117`) | Local + `Foundation-0/aletheia-corpus#1` (derivatives merged: `cfrp-truss#5`, `fibral-rigidity#7`, `funi-floors#8`, OPEN `incentre-lattices#111`) | — |
| 5 | `track-s19a-torus-activity-tomography` | 5 | 149.8 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-118A`) | Local + `Foundation-0/aletheia-corpus#1` (informs OPEN `aletheia#32`) | — |
| 6 | `track-s19b-torus-content-weaving` | 5 | 164.3 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-118B`) | Local + `Foundation-0/aletheia-corpus#1` (informs OPEN `aletheia#32`) | — |
| 7 | `track-s19c-zone-b-fuzzer` | 4 | 110.1 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-118CR`) | https://github.com/Foundation-0/aletheia/pull/32 | YES |
| 8 | `track-s19d-aletheia-v21-magnetic-field-upgrades` | 5 | 75.2 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-118DR2`) | https://github.com/Foundation-0/aletheia/pull/32 | YES |
| 9 | `track-s20a-point-charges-n2-equilibria` | 5 | 114.8 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-120AR`) | https://github.com/Foundation-0/point-charges/pull/23 | — |
| 10 | `track-s20b-e8had-anisotropy-gate8` | 5 | 110.5 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-119BR`) | https://github.com/Moissanite-Labs/siliquant/pull/42 | — |
| 11 | `track-s20b-gate8-live-eval` | 5 | 79.9 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-119B-LIVE-R2`) | Local + `Foundation-0/aletheia-corpus#1` (NOT in `siliquant#42`) | — |
| 12 | `track-s20c-physical-telemetry-portal` | 11 | 287.1 | `STRANDED_VERIFIED` | VERIFIED (R2, Atlas §5) | Local + `Foundation-0/aletheia-corpus#1` (11 files incl. `PREREG_S20C.json` & `raw_telemetry/`) | — |
| 13 | `track-s20d-claim-to-witness-tomography` | 5 | 123.6 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-120D`) | https://github.com/Foundation-0/aletheia/pull/32 | YES |
| 14 | `track-s20e-sokoban-coupled-farkas-obstructions` | 5 | 212.3 | `STRANDED_VERIFIED` | VERIFIED (Atlas §5) | Local + `Foundation-0/aletheia-corpus#1` (`math0#9` only added `AREAS.md`) | — |
| 15 | `track-s21a-conformal-coxeter-shells` | 5 | 84.6 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-121AR`) | https://github.com/Moissanite-Labs/siliquant/pull/44 | — |
| 16 | `track-s21b-escher-self-application-dual-miner` | 5 | 274.0 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-121BR6`) | https://github.com/Foundation-0/math0/pull/37 | — |
| 17 | `track-s21c-aska-physical-zone-b-tomography` | 5 | 88.8 | `STRANDED_VERIFIED` | VERIFIED (`AUDIT-121CR`) | Local + `Foundation-0/aletheia-corpus#1` (remediations merged: `cfrp-truss#6/#7`, `impedence-analyzers#3/#6`, `funi-frame#4`, etc.) | YES |
| 18 | `track-s21d-point-charges-n7-n8-frontier` | 5 | 235.5 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-121DR2`) | https://github.com/Foundation-0/point-charges/pull/25 | — |
| 19 | `track-s21e-escher-metamorphosis-symmetry-bridge` | 4 | 98.6 | `STRANDED_PARTIAL_OR_STALLED` | UNAUDITED / PAUSED (`CS-22` backlog) | Local + `Foundation-0/aletheia-corpus#1` (4 files, NO `REPORT.md`, NO audit) | — |
| 20 | `track-s21f-zero-unpack-wht8-frobenius-bridge` | 5 | 169.2 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-121FR3`) | https://github.com/Moissanite-Labs/siliquant/pull/74 | — |
| 21 | `track-s22a-perfect-quasi-modular-e2-e4-bridge` | 5 | 137.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/26 | — |
| 22 | `track-s22b-odd-perfect-cyclotomic-spoofs` | 5 | 114.2 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-122BR2`) | https://github.com/Foundation-0/math0/pull/26 | — |
| 23 | `track-s22c-f2x-perfect-polynomials-frontier` | 5 | 151.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/26 | — |
| 24 | `track-s23a-ck-helicity-knotted-flux-fft` | 5 | 150.6 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-123A`) | https://github.com/Foundation-0/math0/pull/28 | — |
| 25 | `track-s23b-jones-cs-poincare-ntt-sigma` | 5 | 145.7 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-123BR3`) | https://github.com/Foundation-0/math0/pull/33 | — |
| 26 | `track-s24-chandrasekhar-exact-operator-quintet` | 5 | 136.5 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-124R2`) | https://github.com/Foundation-0/math0/pull/28 | — |
| 27 | `track-s25-catalan-dickson-aliquot-transfer` | 5 | 148.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/27 | — |
| 28 | `track-s26-counterfactual-world-models-holonomy` | 5 | 139.5 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-126R2`) | https://github.com/Foundation-0/cave-expedition/pull/21 | — |
| 29 | `track-s27-borel-ecalle-resurgence-quantum-modularity` | 5 | 129.8 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/math0/pull/31 | — |
| 30 | `track-s28-alcubierre-adm-slemma-tomography` | 5 | 179.6 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-128R2`) | https://github.com/Foundation-0/math0/pull/27 | — |
| 31 | `track-s29-tao-entropy-mangoldt-syracuse-barrier` | 5 | 245.2 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-129R4`) | https://github.com/Foundation-0/math0/pull/30 | — |
| 32 | `track-s30-siliquant-gemma-m1-tomography` | 9 | 402.0 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-130R2`) | https://github.com/Moissanite-Labs/siliquant/pull/63 | — |
| 33 | `track-s31-aletheia-v22-society-misfolding-tomography` | 5 | 168.3 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-131R2`) | https://github.com/Foundation-0/aletheia/pull/28 | — |
| 34 | `track-s32-siliquant-tpu-bounds-residual-lut` | 5 | 176.0 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-132R2`) | https://github.com/Moissanite-Labs/siliquant/pull/65 | — |
| 35 | `track-s33-leonardo-codices-exact-operators` | 5 | 190.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/27 | — |
| 36 | `track-s34-mdl-rosen-similarity-obstruction` | 5 | 181.0 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-134R2`) | https://github.com/Foundation-0/aletheia/pull/30 | — |
| 37 | `track-s35-geometric-algorithmic-lineage` | 5 | 180.2 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/math0/pull/35 | — |
| 38 | `track-s36-girih-kells-vasarely-operators` | 5 | 122.5 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-136R2-GLM53`) | https://github.com/Foundation-0/math0/pull/32 | — |
| 39 | `track-s37-entropy-smoothing-bulk-projection` | 5 | 202.6 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-137R3`) | https://github.com/Foundation-0/cave-expedition/pull/20 (+ OPEN `Foundation-0/math0#34`) | — |
| 40 | `track-s38-silq-nested-boundary-calculus` | 5 | 202.4 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-138R3`) | https://github.com/Foundation-0/aletheia/pull/37 (+ `#54`) | — |
| 41 | `track-s39-mozart-nth-order-differences` | 5 | 178.4 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-139R3-DS`) | https://github.com/Foundation-0/math0/pull/27 | — |
| 42 | `track-s40-mozart-perfect-numbers-bridge` | 5 | 169.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/25 | — |
| 43 | `track-s41-praxis-witness-encryption-tomography` | 5 | 198.0 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/25 | — |
| 44 | `track-s42-fisher-waterfilling-kintsugi-margins` | 5 | 182.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/79 | — |
| 45 | `track-s43-viscoplastic-tectonics-relu-regions` | 5 | 181.0 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/cave-expedition/pull/20 (+ OPEN `Foundation-0/math0#36`) | — |
| 46 | `track-s44-formal-agent-quantum-hodge-tomography` | 5 | 169.1 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/36 | — |
| 47 | `track-s45-atomic-engine-mova-uno-roofline` | 5 | 138.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/78 | — |
| 48 | `track-s46-von-neumann-closure-energy-obstructions` | 5 | 116.3 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-146`) | https://github.com/Foundation-0/cave-expedition/pull/20 | — |
| 49 | `track-s47-hamming-construction-a-lattices` | 5 | 151.5 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-147R2`) | https://github.com/Moissanite-Labs/siliquant/pull/80 | — |
| 50 | `track-s48-lean4-kernel-certified-bridge` | 11 | 219.3 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/64 | — |
| 51 | `track-s49-rtx3080-siliquant-a16-cuda-tomography` | 9 | 270.4 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/81 | YES |
| 52 | `track-s49b-rtx3080-live-llm-a16-eval` | 9 | 218.8 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED (`AUDIT-149B`) | https://github.com/Moissanite-Labs/silikernels + MERGED https://github.com/Moissanite-Labs/siliquant/pull/82 | — |
| 53 | `track-s50-zero-dw-state-transport-tomography` | 5 | 165.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/55 | — |
| 54 | `track-s51-optifab-schur-metrology-closure` | 5 | 169.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/aska-physical/optifab/pull/18 (+ OPEN `optifab#22`) | — |
| 55 | `track-s52-aletheion-silicon-kernel-foundry` | 18 | 328.9 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED (`AUDIT-AL-FASTMUTATE-AND-152R2`) | https://github.com/Moissanite-Labs/silikernels + MERGED `siliquant#83` + MERGED `aletheia-shell#9` + OPEN `aletheia#58` | YES |
| 56 | `track-s53-beyond-language-sensor-tomography` | 12 | 6127.3 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-153R3`) | https://github.com/Foundation-0/aletheia/pull/67 | YES |
| 57 | `track-s54-silq-cs21-boundary-compiler` | 6 | 170.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/56 | YES |
| 58 | `track-s55-modular-cert-compressor-lean4` | 6 | 176.8 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/63 | YES |
| 59 | `track-s56-cs24-mock-anchor-silicon-gate` | 5 | 126.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/59 (+ `Moissanite-Labs/ml-os#7`) | — |
| 60 | `track-s57-lean4-wave2-kernel-certs` | 9 | 212.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/61 | — |
| 61 | `track-s58-aletheion-live-llm-engine` | 12 | 299.2 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED | https://github.com/Moissanite-Labs/silikernels + MERGED https://github.com/Moissanite-Labs/siliquant/pull/88 | — |
| 62 | `track-s59-exact-e8-vs-a16-hadamard-law` | 6 | 180.3 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/87 | — |
| 63 | `track-s60-rtx3080-qwen15b-scale-law` | 9 | 219.1 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/84 | YES |
| 64 | `track-s61-rapl-landauer-cmos-tomography` | 9 | 345.1 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/66 | YES |
| 65 | `track-s62-ceer-lean4-silicon-recursion` | 24 | 836.3 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/68 | YES |
| 66 | `track-s62b-aletheia-ceer-engine` | 9 | 179.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/70 | YES |
| 67 | `track-s62c-lean4-dissipative-epistemic-foundations` | 9 | 205.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/62 | — |
| 68 | `track-s63-rtx3080-qwen3b-ceer-scale` | 10 | 229.9 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED (`AUDIT-163`) | https://github.com/Moissanite-Labs/silikernels + MERGED https://github.com/Moissanite-Labs/siliquant/pull/86 | — |
| 69 | `track-s64-silicon-to-universal-exact-isomorphisms` | 8 | 307.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/65 | YES |
| 70 | `track-s65-two-way-barrier-and-jensen-compute-unlock` | 11 | 229.4 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/60 | YES |
| 71 | `track-s66-siliquant85-cross-scale-pattern-atlas` | 5 | 132.3 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/89 | — |
| 72 | `track-s67-blockh4-and-reentrant-flip-ceer` | 9 | 213.6 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/90 | — |
| 73 | `track-s68-zero-cal-adaptive-blockh4-router-and-ptx` | 10 | 277.9 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED | https://github.com/Moissanite-Labs/silikernels + MERGED https://github.com/Moissanite-Labs/siliquant/pull/91 | — |
| 74 | `track-s69-sorted-blockh4-and-coupled-routing` | 10 | 353.2 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED | https://github.com/Moissanite-Labs/silikernels + MERGED https://github.com/Moissanite-Labs/siliquant/pull/93 | — |
| 75 | `track-s70-cross-layer-and-sorted-blockh4-lean4` | 10 | 211.6 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/92 | — |
| 76 | `track-s71-proximity-barrier-silicon-unlock` | 13 | 211.3 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED | https://github.com/Moissanite-Labs/silikernels + OPEN https://github.com/Foundation-0/aletheia/pull/71 | — |
| 77 | `track-s72-stratified-quad-interleaved-blockh4` | 9 | 260.6 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/95 | — |
| 78 | `track-s72b-two-level-saddle-point-lean4` | 10 | 214.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/94 | — |
| 79 | `track-s73-lowbit-and-sharednorm-quad-snake` | 9 | 283.8 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/103 (+ live HF `ahrazzle/*-QuadSnake-3.0bpw`) | — |
| 80 | `track-s73b-heavy-tail-lpt-starvation-lean4` | 10 | 225.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/99 | — |
| 81 | `track-s74-siliquant-hf-publisher` | 8 | 180.7 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED | 10 live HF models (`huggingface.co/ahrazzle/*-Siliquant-*`) + `Moissanite-Labs/silikernels` + OPEN `siliquant#100` (follow-ups `#106/#108` MERGED) | YES |
| 82 | `track-s75-vp-vnp-formal-audit` | 6 | 222.0 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/38 | — |
| 83 | `track-s76-circular-pc-loop-schur-holonomy` | 10 | 259.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/39 | — |
| 84 | `track-s77-mellin-glu-wsp-quantization-tomography` | 8 | 168.6 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/73 | — |
| 85 | `track-s78-engram-lora-capacity-siliquant-mdl` | 6 | 206.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/105 | — |
| 86 | `track-s79-2dsd-multipole-dense-sparse-laws` | 8 | 201.4 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Moissanite-Labs/siliquant/pull/101 | — |
| 87 | `track-s80-rocket-songe-unsloth-optimizations` | 8 | 209.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/72 | — |
| 88 | `track-s81-motifbench-esmfold-grafting-duality` | 6 | 135.0 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/40 | — |
| 89 | `track-s82-vpvnp-cross-field-propagation` | 6 | 148.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/math0/pull/41 | — |
| 90 | `track-s83-all-to-all-epistemic-mesh` | 8 | 197.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/74 | — |
| 91 | `track-s84-higher-order-k16-mesh` | 8 | 238.6 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/75 | — |
| 92 | `track-s85-mesh-transformations-unlock` | 8 | 253.7 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-185R4-GLMFLASH`) | https://github.com/Foundation-0/aletheia/pull/93 | — |
| 93 | `track-s86-sovereign-8gb-fourth-order-stack` | 11 | 308.8 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/88 | — |
| 94 | `track-s87-universal-higher-order-atlas` | 8 | 235.7 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/math0/pull/43 | — |
| 95 | `track-s88-aletheia-mesh-cli` | 8 | 298.0 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-188R2-DSV4PRO`) | https://github.com/Foundation-0/aletheia/pull/87 | YES |
| 96 | `track-s89-islamic-heritage-corpus-atlas` | 8 | 254.2 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/math0/pull/42 | — |
| 97 | `track-s90-heritage-exact-operators-lean4` | 8 | 270.2 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-190R3`) | https://github.com/Foundation-0/aletheia/pull/91 | — |
| 98 | `track-s91-transhistorical-k26-convergence` | 10 | 291.4 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/89 | — |
| 99 | `track-s92-raw-arabic-scientific-mesh` | 10 | 350.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/86 | — |
| 100 | `track-s93-openai-omega94-vs-vpvnp-forensics` | 8 | 247.0 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/85 | — |
| 101 | `track-s94-neuron-basis-bonsai-sleep-convergence` | 8 | 216.8 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/math0/pull/48 | — |
| 102 | `track-s95-aletheia-specialist-foundry` | 12 | 321.0 | `SHIPPED_STANDALONE_OR_HF` | VERIFIED (`AUDIT-195-GLM53` + `AUDIT-195R2-GROK47`) | 4 live HF repos (`ahrazzle/aletheia-{scribe,weaver,prover}-0.5b` + `aletheia-specialists-s95-datasets`) + OPEN `aletheia#95` | YES |
| 103 | `track-s96-beyond-lora-and-inkling2-loop` | 8 | 283.4 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-196R3-GROK47`) | https://github.com/Foundation-0/aletheia/pull/94 | — |
| 104 | `track-s97-recursive-weight-space-hill-climb` | 11 | 215.2 | `SHIPPED_OPEN_PR` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/90 | — |
| 105 | `track-s98-5org-trust-boundary-unification` | 9 | 254.8 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/92 | YES |
| 106 | `track-s99-optifab-5org-convergence` | 8 | 207.9 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/82 (+ `aska-physical/optifab#22` OPEN `optifab/q/`) | YES |
| 107 | `track-s100-tokenpage-abios-scry-and-m1max-handoff` | 10 | 304.7 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/83 (+ OPEN `Moissanite-Labs/abios#53`) | — |
| 108 | `track-s101-bend2-ptx-loom-compiler-tomography` | 8 | 235.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/81 | YES |
| 109 | `track-s102-drosophila-malecns-connectome` | 10 | 223.4 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/84 | — |
| 110 | `track-s103-exoplanets-frontier-audit` | 8 | 198.3 | `SHIPPED_MERGED` | VERIFIED (`AUDIT-203-KIMI`) | https://github.com/Foundation-0/aletheia/pull/80 (+ OPEN `exoplanets-frontier#14`) | — |
| 111 | `track-s104-kronecker-factored-embeddings-and-triple-gate` | 9 | 189.2 | `SHIPPED_MERGED` | VERIFIED | https://github.com/Foundation-0/aletheia/pull/79 | — |
| 112 | `track-s105-dual-chow-matroid-tomography` | 8 | 179.5 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-205-GROK47` + `AUDIT-205-CLAUDE`) | https://github.com/Foundation-0/aletheia/pull/96 | — |
| 113 | `track-s106-sphere-denom-pi-forces` | 15 | 342.9 | `ACTIVE_OR_QUEUED` | Phase 1A VERIFIED (`AUDIT-206A-GROK47`); Phase 2 LIVE ON RTX 3080 | https://github.com/Foundation-0/aletheia/pull/97 (Phase 1A OPEN, 34 thms) + active `gpu_eval/s106_phase2_blind_gauntlet.py` | — |
| 114 | `track-s110-geosphere-weft-conservation` | 8 | 203.0 | `SHIPPED_OPEN_PR` | VERIFIED (`AUDIT-210-GROK47` + `AUDIT-210-CLAUDE`) | https://github.com/Foundation-0/aletheia/pull/98 | — |

---

## 3. Forensic Audit of All `30` Flagged (`29` Unpushed + `1` Dirty) `publish/*` Repositories (Out of `240` Total)

### 3.1 Bucket A — GENUINELY STRANDED Local Work (`3` Repos — Immediate Recovery!)

| `publish/*` Dir | Target Repo | Local Branch & Commit / State | Lost Value & Exact Diff | Recovery Action |
|---|---|---|---|---|
| **`publish/aletheia-v21-proposals/`** | `Foundation-0/aletheia` | `feat/aletheia-v21-law1b-airlock-otp` @ `f83730344f` (`0` dirty, **NEVER pushed, ZERO PR!**) | **`+2,356` lines across 4 files MISSING from `aletheia` `main`:** `aletheia/supervision_airlock.py` (`1,333` L), `tests/test_supervision_airlock_r5.py` (`878` L), `spec/proposals/TWO_ZONE_AIRLOCK_AND_OTP_SUPERVISION.md` (`81` L), `spec/proposals/SERENDIPITY_AND_UNMERGED_PR_MINING.md` (`64` L). (`aletheia#32` only ships `zone_b_fuzzer`, `claim_witness`, `magnetic_field_v21` — NOT `supervision_airlock`!) | Rebase `f83730344f` onto fresh `Foundation-0/aletheia` `origin/main`, run `×3 -I` + `tests/run_all.py` + `aletheia audit-check`, open Ready PR! |
| **`publish/sc-warp-fix-issue16/`** | `siliconcordat/warp` | `fix/issue16-stage3-canary-provenance-receipt` (**DIRTY: 11 modified files `+546/-62` + 1 untracked test `tests/test_issue16_canary_provenance.py`, NEVER committed, NEVER pushed!**) | Full implementation for **STILL-OPEN** issue `https://github.com/siliconcordat/warp/issues/16` (*Stage 3 canaries are a fixed, readable list of nine prompts, and the mount receipt does not say what a pass shows*): `+525` lines in `src/warp_modeld/canary.py`, `cli.py`, `verifier.py`, `schemas/verifier-canaries.json`, `blueprints/mkosi/*`, `landlock-policy.json`, `warp-sandbox-exec.sh`, `tests/test_blueprints.py`, and untracked `tests/test_issue16_canary_provenance.py`. | Rebase work onto fresh `siliconcordat/warp` `origin/main` (post-`#17..#21`), run full test suite `×3 -I`, DCO-commit, open Ready PR `Closes #16`! |
| **`publish/cave-expedition/`** | `Foundation-0/cave-expedition` | `expedition/wave2-portal-sync` @ `4680309578` (`16` commits ahead, `28` behind `origin/main`) + `main` @ `377392b8f8` (`1` ahead) | Wave-2 ledger/portal/CPG sync (`AUDIT_LOG` 200 rows, `CHECKS_INDEX` `check_103`, `TEAM_COLLABORATION_HUB`, 85-node CPG, `S2/S3/S5`), diverged from open `cave-expedition#1 @ d435976c`. | Explicitly decide whether `cave-expedition#1` + `aletheia-corpus#1` supersede `expedition/wave2-portal-sync`; harvest any non-archived `check_*` scripts if unique, then retire stale clone. |

### 3.2 Bucket B — Already Pushed (Exact Commit SHA Live on Merged/Open PR, `9` Repos)

| `publish/*` Dir | Target Repo | Local Branch & Exact SHA | Verified Live PR State |
|---|---|---|---|
| `publish/aletheia-s80-rocket-songe-unsloth/` | `Foundation-0/aletheia` | `evidence/s80-rocket-songe-unsloth-optimizations @ 8b3bfdaebb` | MERGED `Foundation-0/aletheia#72` |
| `publish/aletheia-s83-epistemic-mesh/` | `Foundation-0/aletheia` | `evidence/s83-all-to-all-epistemic-mesh @ c02a42ed23` | MERGED `Foundation-0/aletheia#74` |
| `publish/aletheia-s88-mesh-cli/` | `Foundation-0/aletheia` | `feat/evidence-track-s88-aletheia-mesh-cli @ a7a8e26cc3` | MERGED `Foundation-0/aletheia#87` |
| `publish/aletheia-s93-omega94-vpvnp/` | `Foundation-0/aletheia` | `feat/evidence-track-s93-omega94-vpvnp @ a18673d8fb` | MERGED `Foundation-0/aletheia#85` |
| `publish/cinna-verifier-hardening/` | `1337isnot1337/verifier` | `fix/lean-build-isolation-axiom-audit-and-parser-hardening @ eca4dd02ec` | OPEN `1337isnot1337/verifier#1` (exact head) |
| `publish/incentre-lattices-maraldi-study/` | `Foundation-0/incentre-lattices` | `studies/maraldi-rhombic-dodecahedron-exact @ 22e7ce9bd6` | OPEN `Foundation-0/incentre-lattices#111` (exact head) |
| `publish/math0-s75-vp-vnp-tomography/` | `Foundation-0/math0` | `studies/s75-vp-vnp-mechanism-tomography @ a893cf43e6` | MERGED `Foundation-0/math0#38` |
| `publish/siliquant-s79-2dsd-multipole/` | `Moissanite-Labs/siliquant` | `studies/s79-2dsd-multipole-dense-sparse-laws @ 3e06f18c08` | OPEN `Moissanite-Labs/siliquant#101` (exact head) |
| `publish/warp-drive-issue29/` | `Moissanite-Labs/warp-drive` | `fix/issue29-bounded-controller-hardening @ ba18c2bc42` | MERGED `Moissanite-Labs/warp-drive#30` |

### 3.3 Bucket C — Superseded Local Drafts Already Merged or Advanced on Remote PR (`13` Repos)

| `publish/*` Dir | Target Repo | Local SHA | Superseded By (Verified Live Remote PR) |
|---|---|---|---|
| `publish/aletheia-s62b-ceer-engine/` | `Foundation-0/aletheia` | `22ee2b2023` | MERGED `aletheia#70` @ newer `56c147b411` |
| `publish/aletheia-s86-sovereign-stack/` | `Foundation-0/aletheia` | `280fc3ddd9` | Superseded by R3 & OPEN `aletheia#88` @ `e433b1ce3d` |
| `publish/aletheia-s86-sovereign-stack-r3/` | `Foundation-0/aletheia` | `dde9dfc62c` | Ancestor commit of OPEN `aletheia#88` @ `e433b1ce3d` |
| `publish/aletheia-s97-wse-hc/` | `Foundation-0/aletheia` | `232e8f0335` | Ancestor commit of OPEN `aletheia#90` @ `b76ca0dd85` |
| `publish/aska-cfrp-truss-pr6-r2/` | `aska-physical/cfrp-truss` | `b75be511db` | Re-branched & MERGED as `cfrp-truss#7` (`fix/nan-inf-and-zoneb-cert-hardening` @ `9e3555cb`) |
| `publish/aska-impedence-pr3-r2/` | `aska-physical/impedence-analyzers` | `c4deed64cd` | Re-branched & MERGED as `impedence-analyzers#6` (`fix/verify-nan-zoneb-hardening` @ `96b34f0b`) |
| `publish/cfrp-truss-volkersen-study/` | `aska-physical/cfrp-truss` | `689351feea` | MERGED `cfrp-truss#5` @ `0b0a603a3c` |
| `publish/fibral-rigidity-prestress-bracing-study/` | `aska-physical/fibral-rigidity` | `287a97d058` | MERGED `fibral-rigidity#7` @ `40caa33e93` |
| `publish/funi-floors-bio-bracing-interlock-study/` | `aska-physical/funi-floors` | `121139dcc8` | MERGED `funi-floors#8` @ `57fdeec1fd` |
| `publish/math0-r8/` | `Foundation-0/math0` | `14f5a28274` | Ancestor commit of OPEN `math0#20` @ `7320c200ed` |
| `publish/siliquant-audit112r/` | `Moissanite-Labs/siliquant` | `419477abbd` | MERGED `siliquant#35` @ `05769f3751` |
| `publish/siliquant-s74-hf-publisher/` | `Moissanite-Labs/siliquant` | `e14a2c7587` | Ancestor commit of OPEN `siliquant#100` @ `27cc8aa346` |
| `publish/warp-drive-prb/` | `Moissanite-Labs/warp-drive` | `1ffda956d7` | MERGED `warp-drive#13` @ `9baa4191b9` |

### 3.4 Bucket D — Foreign / Collaborator Review Checkouts (`5` Repos — Not Our Unpushed Work)

| `publish/*` Dir | Repo | Extra Review Branch(es) | Upstream Status |
|---|---|---|---|
| `publish/aska-fibral-rigidity-physical-fix/` | `aska-physical/fibral-rigidity` | `pr-5` (`078e9c9a88`) | Foreign OPEN PR `fibral-rigidity#5` |
| `publish/cave-pr8/` | `Foundation-0/cave-expedition` | `pr-6`, `pr-8` | `orda-aska` MERGED PRs `cave-expedition#6`, `#8` |
| `publish/mcproof-hardening/` | `Proven-Commons/mcproof` | `pr6`, `pr7`, `pr15` | Upstream MERGED PRs `mcproof#6`, `#7`, `#15` |
| `publish/siliconcordat-warp-rpc-hardening/` | `siliconcordat/warp` | `pr-9`, `pr-14` | Upstream OPEN PRs `warp#9`, `#14` |
| `publish/weft-loom-pr46/` | `Moissanite-Labs/weft-loom` | `pr-46` (`3b05df9458`) | `orda-aska` OPEN PR `weft-loom#46` |

---

## 4. Local Checkpoints, Models & Datasets Reconciliation (`SOP-13`)

### 4.1 `hf-releases/` (`11` Dirs, `18.61 GB`) vs. Live `huggingface.co/ahrazzle` (`14/14` Public Repos)

| Local Release Dir | Files | Size (MB) | Live Public HF Repo (`private=False`) | Status |
|---|---:|---:|---|---|
| `Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw` | 15 | 519.20 | https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw` | 14 | 1331.48 | https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw` | 14 | 1328.91 | https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw` | 14 | 2451.32 | https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw` | 14 | 2451.73 | https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw` | 14 | 1991.44 | https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw | **LIVE PUBLIC** |
| `Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw` | 14 | 2451.80 | https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw | **LIVE PUBLIC** |
| `Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw` | 14 | 2429.32 | https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw | **LIVE PUBLIC** |
| `SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw` | 15 | 310.76 | https://huggingface.co/ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw | **LIVE PUBLIC** |
| `SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw` | 15 | 312.40 | https://huggingface.co/ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw | **LIVE PUBLIC** |
| `aletheia-specialists` | 32 | 2999.14 | `ahrazzle/aletheia-{scribe,weaver,prover}-0.5b` + `datasets/ahrazzle/aletheia-specialists-s95-datasets` (4 live repos) | **LIVE PUBLIC** |

### 4.2 `hf-datasets/` (`9` Dirs, `1.08 GB`) & Track-Local Data Check

| Local Dir | Files | Size (MB) | Classification | Disposition |
|---|---:|---:|---|---|
| `hf-datasets/bayt-al-hikma-ref` | 112 | 1.36 | Upstream public repo mirror (`Foundation-0/bayt-al-hikma`) | Do not re-upload; cited by SHA-256 |
| `hf-datasets/flyem-male-cns-v1` | 4 | 559.94 | Upstream public FlyEM MaleCNS v1.0 dataset | Do not re-upload; cited by SHA-256 in `Track S102` (`aletheia#84`) |
| `hf-datasets/islamic-scientific-heritage-meta` | 2 | 0.83 | Upstream HF corpus metadata | Do not re-upload; cited in `S89`/`S90`/`S91` |
| `hf-datasets/islamic-scientific-heritage-text` | 4383 | 120.38 | Upstream HF Arabic scientific heritage corpus | Do not re-upload; cited in `S92` (`aletheia#86`) |
| `hf-datasets/siliquant-live-recon-20261125` | 8 | 0.18 | Local GitHub/experiment recon cache | Scratch recon only |
| `hf-datasets/wave6-portals-20261124` | 70 | 4.79 | Local paper/HTML recon cache | Scratch recon only |
| `hf-datasets/wave7-micro-models-20261124` | 29 | 4.23 | Local paper/HTML recon cache | Scratch recon only |
| `hf-datasets/wave8-language-stack-portals-20261124` | 13333 | 370.50 | Local repo tree/README recon cache (Bend2/HVM4/Kind) | Scratch recon only |
| `hf-datasets/wave9-fly-connectome-exoplanets-20261125` | 175 | 13.68 | Local repo/API recon cache | Scratch recon only |
| `track-s30-.../pinned_inputs/` | 3 | 0.14 | Gemma M1 Max telemetry JSONLs | **MERGED** in `Moissanite-Labs/siliquant#63` |
| `track-s53-.../local_raw_av/` | 1 | 5.76 | Local raw 60s 48kHz `.wav` mic capture (`0o600`) | **Intentionally private/local**; verified summary receipts merged in `aletheia#67` |

---

## 5. Top-Priority Ranked Recovery Action Table (Sorted Highest Lost Value First)

| Rank | Exact Track / Branch | What It Is | Why It Is High Value | Exact Target Repo / HF Destination | Minimal Steps to Ship Cleanly |
|---:|---|---|---|---|---|
| **1** | `publish/aletheia-v21-proposals/` (`feat/aletheia-v21-law1b-airlock-otp` @ `f8373034`) | Law 1b, Two-Zone Airlock, ClaimLedger & OTP Supervision (`+2,356` L across `aletheia/supervision_airlock.py` `1,333` L, `tests/test_supervision_airlock_r5.py` `878` L, 2 specs) | Complete R2-hardened framework module **completely missing from `Foundation-0/aletheia` `main` with ZERO open PR** | `Foundation-0/aletheia` (new Ready PR) | Rebase `f8373034` onto fresh `aletheia` `origin/main`, run `tests/test_supervision_airlock_r5.py` & `tests/run_all.py` ×3 `-I`, `twin-check`, `audit-check`, push & open Ready PR. |
| **2** | `publish/sc-warp-fix-issue16/` (`fix/issue16-stage3-canary-provenance-receipt`, DIRTY `11` mod + `1` untracked) | Stage 3 canary provenance receipt & sandbox hardening (`+546/-62`, incl. `+525` L in `src/warp_modeld/canary.py` + `tests/test_issue16_canary_provenance.py`) | Directly fixes **STILL-OPEN** security issue `siliconcordat/warp#16`; uncommitted on disk right now! | `siliconcordat/warp` (new Ready PR `Closes #16`) | Stash/port patch onto fresh `siliconcordat/warp` `origin/main` (post-`#17..#21`), run full pytest/unittest suite ×3 `-I`, DCO-commit, push & open Ready PR. |
| **3** | `track-s74-siliquant-hf-publisher/` (`Moissanite-Labs/siliquant#100` OPEN) | `siliquant-hf-v1` bit-packed HF exporter (`export_siliquant_hf.py` `970` L) + drop-in `transformers` loader powering 10 live HF models | Production inference/publishing toolchain currently trapped in an open `studies/` PR (`#100`); `SOP-14` top standalone candidate | Merge `Moissanite-Labs/siliquant#100` OR promote package to standalone `Moissanite-Labs/siliquant-hf` (kernels already live in `silikernels`) | Resolve any remaining review checks on `siliquant#100` (follow-ups `#106/#108` already merged) and package as installable `pyproject.toml` CLI. |
| **4** | `track-s52-aletheion-silicon-kernel-foundry/` (`Foundation-0/aletheia#58` OPEN) | Parallel `/dev/shm` AST mutation engine (`aletheion_fast_mutate.py`, `--workers N`, 4–8× speedup) | Directly accelerates every Aletheia R5 audit across the entire ecosystem; still unmerged in open PR `#58` | `Foundation-0/aletheia` (merge `#58`) | Rebase/confirm green CI on `aletheia#58` and prioritize merge. |
| **5** | `track-s19c` + `track-s19d` + `track-s20d` (`Foundation-0/aletheia#32` OPEN) | Core Aletheia v2.1 operational gates (`zone_b_fuzzer.py`, `claim_witness.py`, `magnetic_field_v21.py`, `dual_verifier_router.py`) | Already relied upon as the standard 82/82 fuzzer across 80+ tracks, yet still unmerged in `aletheia#32`! | `Foundation-0/aletheia` (merge `#32`) | Verify CI/review parity on `aletheia#32` and prioritize merge onto `main`. |
| **6** | `track-s88-aletheia-mesh-cli/` (`aletheia#87` MERGED in `evidence/`) | `aletheia_mesh_engine.py` (`1,583` L pure-Z/Q Orders 1–4 & $T_1..T_6$ epistemic mesh CLI + 16 Lean thms) | Reusable cross-track convergence CLI currently buried inside `evidence/` (`SOP-14`) | Promote to first-class `aletheia mesh` subcommand in `Foundation-0/aletheia` or standalone `Foundation-0/aletheia-mesh` | Wire `aletheia_mesh_engine.py` as package module + CLI subcommand with zero-dep `pyproject.toml` entrypoint. |
| **7** | `track-s98-5org-trust-boundary-unification/` (`aletheia#92` MERGED in `evidence/`) | `zone_canon_v1_ref.rs` (`608` L zero-dep native Rust canonical JSON reference crate + 19 Lean thms) | Cross-org Rust trust-boundary canonicalizer buried inside `aletheia/evidence/` (`SOP-14`) | Standalone crate `Proven-Commons/zone-canon` (or `Foundation-0/zone-canon`) | Wrap `zone_canon_v1_ref.rs` with `Cargo.toml`, `cargo test` conformance vectors, and `TrustBoundaryUnification.lean`. |
| **8** | `track-s95-aletheia-specialist-foundry/` (`aletheia#95` OPEN + 4 live HF repos) | `aletheia_specialist_router.py` (`584` L) + `rtx3080_s95_foundry_train.py` (`1,621` L) + 3 live `0.5B` specialist models on HF | Models & datasets are already live on HF, but the router & foundry CLI are buried in `evidence/` of open `aletheia#95` (`SOP-14`) | Standalone `Foundation-0/aletheia-specialists` repo linking all 4 live HF repos | Extract router + trainer + `pyproject.toml` + HF download/verify commands referencing live `ahrazzle/aletheia-*-0.5b`. |
| **9** | `track-s49`, `track-s60`, `track-s15c`, `track-s15d`, `track-s61`, `track-s64`, `track-s65` | 7 native `.cu`/`.c` kernel & microprobe files (`rtx3080_siliquant_a16_kernels.cu` `91` KB, `rtx3080_qwen15b_kernels.cu` `45` KB, `e8had_simd_bench.c`, `e8_stage1_bench.c`, `rapl_landauer_microkernels.c`, `granular_silicon_microprobe.c`, `two_way_silicon_probe.c`) | Verified bare-metal CUDA/AVX/RAPL kernels merged only inside `studies/` or `evidence/` — missing from `Moissanite-Labs/silikernels` (`SOP-14`) | `Moissanite-Labs/silikernels` (additive PR `feat/remaining-cuda-avx-rapl-kernels`) | Add under `cuda/sm86/`, `cpu/avx2/`, and `cpu/rapl/` with `Makefile` compile targets & `0 B` spill checks. |
| **10** | `track-s20e-sokoban-coupled-farkas-obstructions/` (**`STRANDED_VERIFIED`**) | Pure-Q coupled multi-entity Farkas dual-cut & deadlock certifier on open Sokoban rooms `III-14/20/21` (`5` files, `212.3` KB) | Verified executable math suite never shipped (`math0#9` only added `AREAS.md` prose!) | `Foundation-0/math0` (additive study PR `studies/track-s20e-sokoban-farkas/`) | Stage 5 frozen files + `README.md` atop `math0` `origin/main`, verify ×3 `-I` & `audit-check`, open Ready PR. |
| **11** | `track-s20b-gate8-live-eval/` (**`STRANDED_VERIFIED`**, `AUDIT-119B-LIVE-R2`) | Post-freeze live Gate-8 empirical corpus evaluation (`5` files, `92` KB) | Passed R2 verification (`AUDIT-119B-LIVE-R2`), missed when `siliquant#42` only shipped `track-s20b-e8had-anisotropy-gate8` | `Moissanite-Labs/siliquant` (additive study PR) | Stage 5 frozen files + `README.md` atop `siliquant` `origin/main`, verify ×3 `-I` & `audit-check`, open Ready PR. |
| **12** | `track-s20c-physical-telemetry-portal/` (**`STRANDED_VERIFIED`**, R2) | Real public raw physical telemetry falsification portal `MP-04` (`11` files, `287.1` KB incl. `PREREG_S20C.json`) | Verified empirical falsification benchmark never pushed to any public repo | `Foundation-0/aletheia` (`evidence/`) or `Foundation-0/cave-expedition` (`symbiosis/`) | Stage frozen files + `README.md` (zero off-PR `AUDIT-*` tags if targeting `aletheia`), run ×3 `-I` & `audit-check`. |
| **13** | `track-s21c-aska-physical-zone-b-tomography/` (**`STRANDED_VERIFIED`**, `AUDIT-121CR`) | Cross-repo AST `NaN`-swallowing / `-O` bare-assert / Zone-B tomography scanner (`5` files, `100` KB) | Reusable AST scanner that uncovered all `aska-physical` Zone-B bugs; Atlas §5 explicitly marks `Local verified (candidate)` | `Foundation-0/aletheia` (merge scanner checks into `aletheia/safety.py` or `evidence/`) | Extract AST `NaN`-swallowing `max`/`min` detector into `aletheia audit-check --safety-scan` or stage as evidence bundle. |
| **14** | `track-s19a`, `track-s19b`, `track-s17`, `track-s18` (**`STRANDED_VERIFIED`**) + `track-s62b`/`s55`/`s54`/`s101`/`s99` (`optifab#22`) | 4 remaining verified archived baselines (`S17, S18, S19a, S19b`) + reusable tools (`ceer_engine.py`, 923B cert compressor `aletheia#63`, `optifab/q/` `optifab#22`) | Closes 100% of remaining `STRANDED_VERIFIED` gaps and merges standalone `optifab/q/` pure-Q library (`optifab#22`) | `Foundation-0/cave-expedition` (`symbiosis/` batch PR for `S17/S18/S19a/S19b`) + merge `optifab#22` & `aletheia#63` | Batch-stage `S17/S18/S19a/S19b` (or verify `aletheia-corpus#1` merge) and land open `optifab#22`, `aletheia#63`, `aletheia#68`. |
| **15** | `track-s21e-escher-metamorphosis-symmetry-bridge/` (**`STRANDED_PARTIAL_OR_STALLED`**) + `publish/cave-expedition/` + 27 obsolete `publish/*` clones | Unfinished 4-file `S21e` track (no `REPORT.md`, no audit) + diverged `cave-expedition` wave2 branch + 27 already-shipped/superseded/review clones | Eliminates the ONLY stalled track (`CS-22`) and clears `CS-25` noise in `aletheia_value_capture_audit.py` | `Foundation-0/math0` (after finishing `S21e` report + Zone-B audit) + clean ledger disposition for `publish/*` | Run `test_metamorphosis_symmetry_r5.py` ×3 `-I`, write `REPORT.md`, run cross-family audit or explicitly mark `SUPERSEDED_OR_CLEANUP` in `VALUE_CAPTURE_LEDGER.json`. |

---

## 6. Verification & Hygiene Receipts

- **Programmatic Completeness Lock:** `114/114` `track-*` directories on disk = `114/114` classified (`0` missing, `0` duplicates); `240/240` `publish/*` repos scanned (`3` stranded + `9` exact-SHA pushed + `13` superseded + `5` foreign review + `210` clean); `11/11` `hf-releases/` reconciled against `14/14` live public `huggingface.co/ahrazzle` repos (`0` un-uploaded checkpoints).
- **Hygiene:** Verified via dual `aletheia audit-check` (`aletheia-fix-lean-gates-v2` & `aletheia-fast-mutate`) — `0` personal path leaks, `0` CRLF, `0` safety findings.
