# Execution Plan: CPU-Resident INT8 Micro-Model Verification Fleet & Literature Curation Provenance

> **Status:** All six CPU-resident INT8 micro-models trained, sealed, parity-verified, and tested under three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`). Ready for OS/harness integration, C11 AVX2 kernel lift, public Hugging Face release (`ahrazzle/`), and distributed multi-org benchmark expansion.  
> **Related Tracker:** Cross-linked with `Foundation-0/aletheia#110` (Breakthrough Tracker). Deployment targets include `Foundation-0/aletheion`, `Moissanite-Labs/ml-os`, and `siliconcordat/exo`.

---

## 1. Objective & Architectural Principle

Modern agentic research and verification pipelines waste substantial frontier-LLM latency and tokens on routine triage: spotting stalled trajectories, flagging vacuous or obfuscated test suites, matching structural operators across domains, separating substantiated claims from lexical smuggling, routing Lean 4 proof attempts, and selecting appropriate compute budgets.

This program establishes a **six-model, CPU-resident INT8 advisory fleet** (`2.47 MiB` total quantized weights across all six promoted checkpoints; `0.017–3.06 ms` p50 CPU latency; **zero GPU requirement**), paired with clean-room literature-curation and citation-provenance primitives inspired by Apache-2.0 scientific skill libraries.

**Core Safety Invariant (Advisory-Only Boundary):** Every micro-model in this fleet is strictly **advisory**. Deterministic Tier-0 authorities — the live Lean 4 kernel (`#print axioms`), exact integer/rational (`int` / `fractions.Fraction`) oracles, isolated test runners, static security/hygiene scanners, and hard turn/timeout guards — remain the **sole accept/reject authority** (`0` Tier-0 bypasses permitted).

---

## 2. Verified Baseline Metrics (Held-Out, Zero-GPU CPU)

All six promoted checkpoints were selected strictly on validation splits (never tuned on held-out test splits), verified for FP32↔INT8 numerical parity, checked against label-shuffled or corrupted negative controls, and verified for bit-exact metric reproduction from SHA-256-sealed aligned test predictions.

| # | Model Role | Promoted Architecture (Val-Selected) | Params | INT8 Size | CPU Latency (p50 / p99) | Key Held-Out Test Metrics | FP32↔INT8 Parity | Honest Scope & Known Limits |
|---|---|---|---:|---:|---:|---|---|---|
| **1** | **Trajectory Stall Detector** (`homing-cx`) | 20K-param GRU (`seed=2026`, chronological split: `5,448 / 1,257 / 1,677` runs) | `20,481` | `0.0845 MiB` (`88,651 B`) | `0.0174 / 0.0193 ms` (1-step); `0.202 / 0.210 ms` (20-step, C ctypes) | AUROC `0.6751` (t=4), `0.7288` (t=8, `+0.100` over per-feature null `0.6288`), `0.7545` (t=12), `0.7918` (t=20); label-shuffle null collapses to `0.4655` | max abs err `0.00439` (`2.22e-16` C vs Python) | Strong overall early-risk ranking, but rare `STALL_TIMEOUT` slice (`n=20`) recall is `0.10` at t=8 / `0.00` at t=20 vs rule heuristic `0.85` at t=20 — must run **behind** deterministic timeout rules, never replacing them. |
| **2** | **Vacuity & Obfuscation Radar** (`vacuity-radar`) | Neural code/claim classifier (`seed=42`) | `667,215` | `0.6592 MiB` (`691,245 B`) | `3.06 / 7.23 ms` | Macro-F1 `0.9109` / AUROC `0.9928` vs keyword baseline `0.4610` / TF-IDF `0.5130` / small baseline `0.4096`; obfuscated F1 `0.8709` (P `0.8075`, R `0.9451`, `+0.8297` lift over keyword `0.1154`); real audit catch slice (`n=64`) F1 `0.7425` (R `0.9688`); line Top-3 `0.9907`; null `0.0418` | Agreement `1.000`, max abs err `0.00619` | Stretch precision gate (`>= 0.85` on obfuscated slice) not met (`0.8075`); clean FPR `0.1943`. Tightening val threshold (`0.55–0.95`) drops val macro-F1 (`0.9282 → 0.9008`), so no free precision gain — stays partial/advisory. |
| **3** | **Domain-Invariant Operator Fingerprint** (`operator-fingerprint`) | Domain-adversarial MLP (`seed=42`, `464` test pairs; hard slice `209 pos / 170 neg`) | `502,764` | `0.6366 MiB` (`667,513 B`) | `0.617 / 1.539 ms` | Overall AUROC `0.9229`, hard-slice AUROC `0.9693` vs BM25/TF-IDF `0.4546 / 0.3148`; hard F1 `0.9200` at val threshold `0.7217` | max abs err `0.000861` | Simpler linear Siamese baseline gets higher overall AUROC (`0.9562` vs `0.9229`), gallery retrieval is weak (`Recall@1 = 0.0364`, `Recall@5 = 0.1455`, `MRR = 0.1155`), and the larger custom architecture (`1.07M` params) lost to both baselines (`0.7518` AUROC). Useful as pairwise re-ranker, not standalone dense retriever. |
| **4** | **Steelman Claim–Evidence Lens** (`steelman-lens`) | Multi-head claim classifier (`seed=2026`, `n_real=551 / n_all=589`) | `599,560` | `0.6277 MiB` (`658,237 B`) | `0.230 / 0.315 ms` | Real-slice macro-F1: Steelman head `0.7658` vs rules `0.3010` / linear `0.7504` / MLP `0.7570`; Anti-smuggling head `0.8243` (overall `0.8355`); shuffled null collapses to `0.3138 / 0.3448` | Agreement `1.000`, max abs err `0.00832` | Real-only smuggling class support is very sparse (`n=1` real, `n=20` augmented/overall); abstention coverage is `1.000` at `tau=0.5` (no calibrated abstention yet); overall smuggling target (`0.8726`) not yet met. |
| **5** | **Lean 4 Proof Triager** (`lean-triage`) | Dense MLP (`seed=137`, file-disjoint split: `10,524 / 2,882 / 3,106` across `1,261` files) | `239,242` | `0.3477 MiB` (`364,642 B`) | `0.394 / 0.826 ms` (pure-stdlib: `2.17 ms` p50) | Proof-tier macro-F1 `0.5023` (AUROC `0.7062`, `+0.1242` vs length heuristic `0.3781`); tactic-family macro-F1 `0.3274` (`+0.1251` vs `0.2022`); log-lines MAE `0.6926` vs `0.8531`; shuffled null `0.2879 / 0.1465` | Agreement `0.9990`, max abs err `0.00632` (tier) / `0.00722` (family) | Independent proof-search evaluation showed taxonomy anti-calibration on `intro_grind`-only pure-Init goals; requires online adaptive re-weighting (e.g., resistance/Physarum conductance feedback) when deployed live. |
| **6** | **Harness Routing Oracle** (`harness-oracle`) | Dense MLP (`seed=42`, `906` samples across `471` disjoint groups: `589 / 136 / 181`) | `87,081` | `0.1142 MiB` (`119,709 B`) | `0.426 / 1.337 ms` (pure-stdlib, `0` deps) | Policy-guard head F1 `0.8975` (AUROC `0.9682`, disguised slice `n=26`: `1.0000` vs regex `0.0000`); budget head F1 `0.7792` (AUROC `0.8540` vs `0.5680`); routing lane F1 `0.6484` (AUROC `0.9386`, `+0.0063` over regex `0.6421`); shuffled null composite `0.4365` vs `0.7751` | Joint 3-head agreement `1.000`, max abs err `0.01455` | Lane-routing lift over regex (`+0.0063`) is below the `+0.05` target; intended as hybrid advisory alongside deterministic Tier-0 routing rules, where its main proven win is disguised-policy detection (`1.000` vs `0.000`) and budget sizing (`+0.211`). |

**Combined Fleet Footprint:** `2.470 MiB` (`2,589,997 B`) across all 6 promoted INT8 checkpoints; total inference time across the full advisory pipeline is `< 5 ms` on a single CPU core.

---

## 3. Clean-Room Literature Curation & Citation Provenance Folds

Public scientific-agent toolkits (e.g., Google DeepMind's Apache-2.0 `science-skills` and accompanying 2026 technical whitepapers on dataset curation and citation verification, plus `doug/polite-http`) highlight concrete structural failure modes in LLM-based literature extraction and verification: quote fabrication, misattribution of background context, non-deterministic LLM-as-judge evaluation, and uncoordinated rate-limit bursts across parallel worker processes.

We adopt the following **clean-room, zero-proprietary-dependency folds** (preserving our structural edge: deterministic Lean 4 / exact-arithmetic / isolated-test / blinded multi-architecture verification rather than single-vendor NL self-evaluation):

1. **Integer Coordinate Provenance (`[section, paragraph, sentence]`):** Replace free-text quoted excerpts in claim-evidence witnesses and the `steelman-lens` pipeline with deterministic integer `(section_idx, paragraph_idx, sentence_idx)` resolvers backed by exact SHA-256 document digests — structurally preventing quote fabrication or silent ellipsis alteration.
2. **Three-Way Claim Attribution & Abstention Taxonomy:** Extend the `steelman-lens` and `vacuity-radar` schemas with explicit `unambiguously_attributed`, `general_context` (non-evidentiary background), and calibrated `abstain / insufficient_evidence` classes, scored strictly by deterministic programmatic field-level F1 rather than LLM autoraters.
3. **Tabular Normalization & Anti-Leak Guards:** Add deterministic parent-row forward-fill detection and generic-label bans to structural matching (`operator-fingerprint`) and tabular extraction pipelines.
4. **Cross-Process Polite HTTP & Zero-Leak Credential Hygiene:** Integrate cross-process file-lock rate limiting (`fcntl`/`msvcrt`, inspired by Apache-2.0 `polite-http`) with HTTP `429` body inspection, mandatory `--limit` bounds on API queries, primary-source landing-page `(title + author)` confirmation, and zero-echo credential checks (`grep -sq`).

---

## 4. Execution Plan: Local Pilot vs. Distributed Team Handoff

### Track A — Locally Piloted (Core Maintainers)

1. **A1. Live OS & Harness Daemon Wiring (`Foundation-0/aletheion` / `Moissanite-Labs/ml-os` / `siliconcordat/exo`):**
   - Wire all 6 frozen INT8 micro-models behind a single read-only advisory IPC socket (`0` GPU allocation, fail-open to deterministic Tier-0 rules if unavailable or SHA-256 check fails).
   - Enforce strict SHA-256 verification of `config.json` and INT8 weight files against `SHA256SUMS` prior to parsing (already proven on `lean-triage`; standardize across all 6 loaders).
2. **A2. C11 AVX2 Kernel Lift (Bridging to Silicon Impedance Plan):**
   - Port the pure-Python/PyTorch INT8 matvec loops in `vacuity-radar`, `operator-fingerprint`, `steelman-lens`, `lean-triage`, and `harness-oracle` onto the verified C11 AVX2 INT8 kernel (`diff == 0` bit-exact parity vs scalar reference, targeting `< 0.15 ms` p99 per model across the entire fleet).
3. **A3. Apache-2.0 Hugging Face Release (`ahrazzle/`):**
   - Publish all 6 INT8 checkpoints, FP32 references, `SHA256SUMS`, aligned held-out predictions, model cards (with full honest caveats and negative-control tables from Section 2), and pure-stdlib inference scripts under `ahrazzle/` on Hugging Face Hub.
4. **A4. Reference `[section, paragraph, sentence]` Coordinate Resolver:**
   - Implement and unit-test the deterministic coordinate resolver (`3x` isolated Python `-I` parity, zero bare `assert`s, adversarial Unicode/RTL/newline controls) and integrate it with `steelman-lens`.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

External and distributed team members need **no access to our local workstation** and **no GPU** to claim and execute the following work packages:

1. **B1. Multi-Org Corpus & Rare-Slice Telemetry Expansion (CPU-Only):**
   - **Target:** Close the verified sample-size bottlenecks surfaced in Section 2:
     - Expand `STALL_TIMEOUT` real trajectories beyond `n=20` test cases across diverse open-source agent harnesses (with strict chronological / run-ID disjoint splits).
     - Expand real-world claim-smuggling examples beyond `n=1` real test positive by curating verified false-transfer and overclaim examples from public retractions, peer-review rebuttals, and benchmark errata.
     - Collect `>= 500` real obfuscated/vacuous test-suite patches from public open-source CI histories to close the `0.8075 → >= 0.85` precision gap on `vacuity-radar` without hurting macro-F1.
   - **Deliverable:** PR adding deterministic corpus builders, provenance manifests (`SHA256SUMS`), and strict split-disjointness unit tests.
2. **B2. Calibrated Abstention & Retrieval Architecture Redesign (CPU-Only):**
   - **Target:** (a) Replace `tau=0.5` full-coverage prediction on `steelman-lens` with temperature-scaled / conformal abstention calibrated strictly on validation splits; (b) investigate why the linear Siamese baseline beat the larger custom architecture on `operator-fingerprint` overall AUROC (`0.9562` vs `0.7518`) and lift gallery `Recall@5` from `0.1455` to `>= 0.50` using hard-negative mining over public math/systems repositories.
3. **B3. CI / GitHub Action Advisory Plugin (`vacuity-radar` + `steelman-lens`):**
   - **Target:** Package the pure-stdlib INT8 inference scripts + SHA-verified weights into a lightweight, zero-GPU GitHub Action that annotates PR diffs with Top-3 suspect vacuity lines and `[sec,para,sent]` citation-coordinate checks (strictly advisory comments; never overriding deterministic CI pass/fail).
4. **B4. Multilingual & Cross-Domain Scientific Curation Benchmark:**
   - **Target:** Build an open, programmatic-F1 evaluation suite (zero LLM-as-judge) testing `[sec,para,sent]` coordinate provenance, `unambiguously_attributed` vs `general_context` classification, and cross-process polite HTTP rate-limiting across biomedical, physics, mathematics, and systems papers (Open Access `CC-BY` sources only).

---

## 5. Acceptance Criteria & Reproducibility Contract

Any PR or model update under this plan MUST satisfy all five gates before merge:

1. **Zero Data Leakage & Val-Only Selection:** Strict group/file/chronological split disjointness enforced by automated unit tests; architecture, seed, and decision thresholds chosen strictly on validation splits.
2. **Matched Negative Controls:** Every model update must include a live label-shuffled or feature-corrupted null control proving non-trivial collapse, plus domain-specific adversarial controls (e.g., suffix-mutation invariance for prefix detectors, obfuscated vacuity probes).
3. **FP32↔INT8 Bit-Audited Parity:** Label agreement `>= 0.99`, probability max-abs-error `<= 0.02`, and SHA-256 verification of `config.json` + weight blobs before deserialization.
4. **Isolated Multi-Mode Verification:** `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all pass `100%` with zero bare `assert` statements and zero committed model weights inside code repositories (weights staged/hosted on Hugging Face with pinned SHA-256 manifests).
5. **Honest Scope Accounting:** Every model card and PR summary must explicitly report failure slices, weaker baselines/architectures that beat complex variants, and confirm `0` Tier-0 authority bypasses.

---

## 6. Prior Art & Attribution

- Lightweight quantized CPU inference & calibration: Jacob et al. (2018), *Quantization and Training of Neural Networks for Efficient Integer-Arithmetic-Only Inference*; Guo et al. (2017), *On Calibration of Modern Neural Networks*.
- Scientific skill packaging, coordinate citation grounding, and cross-process polite HTTP fetching: Google DeepMind `science-skills` (`Apache-2.0`) and 2026 technical whitepapers on scientific dataset curation and citation verification; `doug/polite-http` (`Apache-2.0`).
- **Novelty Scope:** Engineering synthesis and rigorous empirical benchmarking of CPU-resident INT8 advisory verification micro-models; no unproven theoretical novelty claims.
