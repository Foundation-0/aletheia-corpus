# REPORT W4-D — `1337isnot1337/cops` Status + Portal Exact-Operator Convergences

*Synthesis of the collected excavation log `w4d_cops_portal_savant.log` (708 KB, subq-savant scout trace) plus two quick live local checks. Read-only; no PRs pushed or created.*

## 1. `1337isnot1337/cops` — Exact Status

### 1.1 What the repo is (live GitHub state, verified via `gh`)
- **Description:** "Compact OPerationS: one-token shell commands for coding agents. Git, GitHub, SSH, files, JSON, and Linux operations." Public, default branch `main`, actively developed (pushed 2026-12-20T14:31:39Z).
- **Scale:** 137 one-token shell commands for reading code, checking Git, running tests; README reports 75.7% median token savings in paired Codex patch trials.
- **Open PRs (live):** only **#264** (`WadeDavis:perf/portable-read-startup`) and **#263** (`WadeDavis:fix/macos-self-test-262`) — both by another contributor, not ours.
- **Recent merged PRs:** #251–#261 (native Markdown/Git reads, short-flag lookup, v0.16.13 release, perf work) plus our **#212** (below).

### 1.2 Our prior cops work — POSTED and MERGED (no unposted draft remains)
- **PR #212** "Fix 112 Lean 4 declaration coverage and block-comment handling (Python + C17 parity)" by **ahrazzle** — **MERGED 2026-12-20T11:25:53Z**. Closes issue **#211 (CLOSED)**.
- The PR fixed command `112` in both `src/cops_local_reads.py` and `native/text.inc` with a lexical-state-aware Lean 4 declaration scanner (nested `/- -/` comments, `--` line comments, string literals, `@[...]` attributes, modifiers, all 11 declaration keywords) plus Python-vs-C17 parity tests. Staged receipt: CopsonInequality 18→28, CopSOSConvex 43→91 declarations, byte-identical Python/C17 output, 41 tests passed under all three R4 modes.
- **Local clone:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ml_wave_dec20/cops_repo` — clean (`main...origin/main` @ `34836e7`), no diff, no stash, no untracked files. Nothing drafted locally.
- **Local artifacts of the (now merged) PR #212 work**, all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ml_wave_dec20/`:
  - `PR_BODY_COPS_112.md`, `CLAIM_ISSUE_COPS_112.md`
  - `RECEIPT_STAGE_COPS_PR.md`, `RECEIPT_AUDIT_COPS_PR_BLINDED.md` (verdict PASS), `RECEIPT_COPS_RECOVERY.md`, `REPORT_COPS_RECOVERY.md`, `SOP19_COPS_INTERPOSE.json`
  - Logs: `subq_cops_recovery.log`, `terra_stage_cops_pr.log`, `mistral5_impl_cops_pr.log`, `terra_fast_cops_pr.log`, `audit_cops_pr_blinded.log`
- Note: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_repo` is a **different, unrelated repo** (mettavector pytest diagnostics, PR #14) — do not confuse it with 1337isnot1337/cops.
- **Conclusion:** no drafted/unposted local PR, patch, or report for cops exists. The one prior contribution (#212) is merged. A fresh contribution would be net-new.

### 1.3 Highest-value concrete PR we could contribute from our math/interpretability breakthroughs
cops' catalog is Git/GitHub/file/JSON/Linux one-token reads; our W2B/W3A/W3B results are tensor-spectral. The best-fit, highest-value net-new PR:

**Add a one-token `cops` command that computes exact spectral tomography of model weight tensors from safetensors** — effective rank / participation ratio, symmetric-vs-skew (Cartan) energy split of `W_O W_V` products, and bow-tie causal rank — with R4-parity (`-I -B` / `-I -O -B` / `-W error`) and Python-vs-native output parity, matching cops' existing contribution pattern (#212). This packages our verified instruments (r_eff ≈ 1300 expert diffusion vs ≈ 60 loop-core steering; 58% symmetric OV; rank=1 mid-stack bow-tie) into the agent toolkit 1337 is building. Caveat: fit to cops' mission is partial — if the maintainer prefers infra-only commands, the fallback is a docs/benchmark PR porting our R4-parity + blinded-audit methodology (RECEIPT_AUDIT_COPS_PR_BLINDED.md pattern) into cops' own test harness.

## 2. PI-Supplied ML Portal Inventory (from the log)

| Portal | State in log | Local artifacts |
| :--- | :--- | :--- |
| `deepfates/inky` | README fetched only (base-model writing app for Inkling-2-Mini-Base, 3× looped middle layers) — **unmined** | none local |
| `Sudhendra/pretrain-index` | Cloned + README inspected (331 technique specs, 1,347 typed lite-graph edges) — **shallow** | `scratch/portals/ml_wave_dec20/pretrain_index_repo/`, `github_metadata/Sudhendra_*` |
| `riverai-org/godel` | README fetched only (proof-carrying GPU language, Suite500, PTX codegen) — **unmined** | none local |
| `lxe/inference-optimization` | Cloned + GitHub metadata + interposition JSON — **shallow** | `scratch/portals/ml_wave_dec20/inference_optimization_repo/`, `github_metadata/lxe_*` |
| `anthropics/rattle` | **Fully mined previously** — own `FINDINGS.md`, `REPORT.md`, `link_dag.json` | `scratch/portal_rattle/repo/rattle/` |
| `Cranot/roam-code` | README fetched only; tracked in `frontier_portals.md` + PI_INBOX LPI-146 — **shallow** | none local |
| `jonathanmuller/NoModem` | Cloned only, never inspected — **unmined** | `scratch/portals/ml_wave_dec20/nomodem_repo/` |
| arXiv `2612.27713` (REINFORCE-K) | Text extracted + grepped — **shallow** | `scratch/portals/ml_wave_dec20/p4.txt`, `p4_ax.txt` |
| arXiv `2612.21906` (DuckDB local vector indexes) | Text extracted + grepped — **shallow** | `scratch/portals/ml_wave_dec20/p1.txt` |
| arXiv `2612.15100` (Constant-Time Dynamic Dictionaries Need Randomness) | **Fully mined** — frontier_portals.md Portal 689 / LPI-99, full text + 16-file Lean audit | `txt_2612.15100.txt`, `html_2612.15100.html` |
| (batch extras) `2610.39302`, `2405.07987` (Platonic Representation Hypothesis), `2510.02670` (Topological Invariance and Breakdown in Learning), CS 221M interp notes | Fetched, not analyzed | `p2.txt`, `p3.txt`, `p5.txt`, `txt_2610.39302.txt` |

**Unmined/high-value:** `deepfates/inky`, `riverai-org/godel`, `jonathanmuller/NoModem` (cloned, untouched); shallow: `2612.21906`, `2612.27713`, `pretrain-index`, `lxe/inference-optimization`, `roam-code`.

## 3. Top 3 Stage A → Stage B Exact-Operator Convergences

### 3.1 `deepfates/inky` ↔ Three-Regime Post-Training (W2B: expert ΔW full-rank orthogonal diffusion r_eff ≈ 1268–1385 vs loop-core controllers r_eff ≈ 60)
- **Stage A operator (inky):** test-time branching over a base model whose middle layers run in a 3× loop — Inkling-2-Mini-Base, the exact model of our W2B/W2C campaigns.
- **Stage B operator (ours):** two distinct update anatomies — high-dimensional pairwise-orthogonal expert sphere diffusion vs low-rank loop-core steering.
- **Convergence:** inky's multi-continuation branching interface is a direct readout instrument for the three-regime law.
- **Falsifiable Stage-1 test:** sample K ≥ 8 continuations per prefix with inky on Inkling-2-Mini-Base; measure per-layer branch divergence. Prediction: divergence concentrates in loop-core controller layers (low-rank steering, r_eff ≈ 60) while within-branch token variance tracks expert diffusion (r_eff ≈ 1300). **Falsifier:** divergence uniform across layers or uncorrelated with controller rank.

### 3.2 arXiv:2612.21906 (DuckDB per-row-group local IVF indexes + predicate pushdown) ↔ Bow-Tie Causal Rank collapse (W3-B: rank = 1 mid-stack vs > 64 at exit)
- **Stage A operator:** partition-and-prune — each row group carries its own IVF index; threads skip whole partitions when predicates fail (skip-execution of irrelevant computation).
- **Stage B operator:** causal surgery — mid-stack computation collapses to a rank-1 causal bow-tie; exit rank > 64.
- **Convergence:** both are the same exact operator — *identify the low-rank causal core and prune everything else without changing output*.
- **Falsifiable Stage-1 test:** using the measured mid-stack bow-tie rank-1 structure on Inkling-2-Mini-Base, prune ≥ 90% of mid-stack attention computation (zero out heads outside the causal core). Prediction: logit drift < 0.01 nats while exit rank stays > 64. **Falsifier:** pruning causes > 0.01-nat logit drift — mid-stack rank-1 is not causally sufficient.

### 3.3 arXiv:2612.27713 (REINFORCE-K: KL-regularized exact importance sampling) ↔ Entry Norm Ignition / optimizer geometry (T2/W3-B: AdamW sphere-lock 0.89–1.27 nats vs Hone-Muon-600Cell 0.0055 nats; exit tangent inversion 5–7.5×)
- **Stage A operator:** unclipped importance sampling kept exact by a KL-regularized trust region instead of clipping/masks.
- **Stage B operator:** optimizer-dependent weight-space geometry — AdamW updates lock onto the sphere boundary (0.89–1.27 nats displacement) while Muon-600Cell updates stay near-zero (0.0055 nats).
- **Convergence:** both quantify and control the per-step KL/displacement of an update; REINFORCE-K's exact-IS correction term is proportional to precisely the KL our Entry-Norm-Ignition measurement isolates.
- **Falsifiable Stage-1 test:** measure per-step KL/weight-space displacement during post-training in each regime. Prediction: AdamW sits at the 0.89–1.27-nat sphere-lock band, Muon-600Cell at ≈ 0.0055 nats, and the off-policy bias corrected by REINFORCE-K scales with that KL. **Falsifier:** per-step KL does not separate the two optimizers as predicted.

*Honorable mention:* `riverai-org/godel` (proof-carrying PTX/GPU codegen beating Clang -O3) converges with our R4-parity/exact-operator verification culture — a natural Stage-B target if a verified-compilation track is opened.
