# Deep Excavation & Interposition Report: `arXiv:2611.16433v1` (*daVinci-Prover*, `P498`) & `google-deepmind/formal-papers` (`P499`)

> **Scope & Provenance:** `$0.00` API/cloud spend, `0` external GitHub pushes/PRs/issues, `UPSTREAM_PR_QUEUE.md` untouched, `0` CAPTCHA/anti-bot bypasses, strictly read-only network queries + local CPU verification in Lean `4.36.0` and Python `3 -I -B`. Every figure, path, symbol, exit code, and digest below was directly observed from retrieved sources and local execution.
> **Companion Upstream Leads:** `$HOME/Projects/expedition/scratch/GDM_FORMAL_PAPERS_UPSTREAM_LEADS.md`
> **Ledger Targets:** `P498` & `P499` in `cartography/frontier_portals.md`, `EXP-PORTAL-GDM-DAVINCI-EXCAVATION-BATCH` in `cartography/EXPERIMENTATION_QUEUE.md`, and `AUDIT-GDM-FORMAL-PAPERS-01` in `verification/AUDIT_LOG.md`.

---

## 1. Executive Synthesis

| Portal | Primary Artifacts | Toolchain & Deps | Measured Scale | Core Strength | Key Verified Weaknesses / `SOP-23` Catches | Primary Internal Intersection |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`P498`** | `arXiv:2611.16433v1` (2026-11-12) + `GAIR-NLP/daVinci-prover` (`MIT`) + HF `davinci-prover/*` (`4` datasets, `3` checkpoints) | Paper: Lean `v4.26` (`Mathlib 2df2f015...`); OSS v2: Lean `4.35.0` (`Mathlib 56a00585...`) | `33.70B` mid-train tok (`9.585M` samples); `35,861` SFT (`35,291` HF); `4,030` RL tasks / `4,115` trajs; `23,040` H200 GPU-h teacher gen | End-to-end **agent-native mid-training** + Landlock/seccomp Lean/Python sandboxing, fixed-env syntax-only `CommandParserWorker.lean`, and compiler-text evidence firewalls (`verifier_evidence.py`) | `"enable_nanoda": False` default (`comparator.py:241`); OSS compaction disabled (`docs/usage.md:191`) vs `+25.7 pp` FATE-H paper win; `61.71%` `decompose` & `68.02%` `revision` unverified rows in HF mid-train split; `0` dataset SPDX license tags | Meta Wave-2 Phase-2 trace-harvesting (`619` Lean proofs / `2,251` thms -> Revision SFT/DPO), syntax-only `normalizedSignature` AST scanner, & rule-based multi-turn compaction |
| **`P499`** | `google-deepmind/formal-papers` (`Apache-2.0`, `main @ 642cfe616f`, tag `v4.36.0 @ 73c76b4ba5`) + `42` `formal-papers-<period>` shards | `leanprover/lean4:v4.36.0` + `mathlib4 v4.36.0` + `TauCeti v4.36.0` + `cslib v4.36.0` + `cslib-frontier release-v4.36.0` | Hub: `168,081` files, **`84,018` `.lean`** (`79,883,453` lines, `4.23 GiB`), `84,003` `.jsonl`, `602` `megatheorem`s, `5,136` `@[megatheorem_corollary]`, `30` domains; Shards: **`26,478` exact works** (`2004–2026`), `0` PRs/non-`main` branches | Standardized `formalization.yaml` / `PaperLib` / `megatheorem` taxonomy, `.olean` IR override checks (`KernelCheck.lean`), single-constructor eliminator pruning (`UnusedPropHyp.lean`), Unicode-safe lexical scanner (`lean_source.py`), and standalone `v4.36.0` submission pipeline | **7 locally-verified catches:** (1) `#sr_verify_against` parameterized `Nat -> Prop` bypass (`rc=0`); (2) `#sr_check_nonvacuous` `1=2` & `MyEq` `whnf`-skip (`rc=0`); (3) `check_source_options.py` multi-attr/`attribute [...]` regex misses (`{}`); (4) `0` `leanchecker --fresh` in CI & `0` `.github/workflows` on period shards; (5) `30` case-insensitive path collisions (`formal-papers#1`); (6) `BoundedExpansion.lean` missing `.jsonl` + broken docs `2407.14091` (404) & `toc-v021a009` | Direct `v4.36.0` parity benchmark for `Aletheia` (`769/769 []` `aletheia-frontier-specs`, `353/353 []` `hbri-platos-key`, `200/200 []` `soko`), `UnusedPropHyp` / `eqModProofs` meta-gate ideas, and future post-pub paper archiving (`NO_FORCED_BRIDGE` to Mathlib) |

---

## 2. Deep Dissection of `arXiv:2611.16433v1` & `GAIR-NLP/daVinci-prover` (`P498`)

### 2.1 Paper Bibliographic & Retrieval Completeness Note
- **Title & Authors:** *daVinci-Prover: Agent-Native Mid-Training for Formal Theorem Proving* (`arXiv:2611.16433v1`, submitted `Thu, 12 Nov 2026 07:44:09 UTC`, `cs.CL`, `CC BY 4.0`). Authors: Wenhong Zhu, Xuefeng Li, Jiashuo Zhang, Yu Chen, Tiantian Mi, Qipeng Guo, Pengfei Liu (GAIR / Shanghai Innovation Institute / SJTU / Fudan).
- **HTML vs. PDF Cross-Check:** Both `arxiv.org/html/2611.16433v1` and `arxiv.org/pdf/2611.16433v1` were parsed in full because LaTeXML truncated Tables 9–10 and omitted Appendix H Table 11 in HTML rendering.

### 2.2 Mid-Training, SFT, and RL Data Composition
**Mid-training corpus (Table 1, Qwen3.5 tokenizer, `33.70B` tokens / `9.585M` samples total):**

| Bucket / Component | Samples (M) | Tokens (B) | Token Share (%) | Role in Pipeline |
| :--- | :---: | :---: | :---: | :--- |
| Self-verification | `0.083M` | `5.70B` | `16.9%` | Internalizing verification & proof checking habits |
| Theorem Decomposition | `4.662M` | `8.43B` | `25.0%` | Breaking hard goals into verifiable intermediate lemmas |
| Proof Revision | `1.027M` | `3.84B` | `11.4%` | Compiler-error repair from tactic/elaboration diagnostics |
| Proof Search | `1.962M` | `3.45B` | `10.2%` | Subgoal & lemma exploration patterns |
| Environment-Aware Agent Trajectories | `0.397M` | `7.17B` | `21.3%` | Multi-turn interactive Lean harness & tool trajectories |
| **Pre-Replay Subtotal** | **`8.131M`** | **`28.60B`** *(Table 1: `28.6B`)* | **`84.8%`** | Domain-specialized formal proving corpus |
| **Replay Data** | **`1.454M`** | **`5.11B`** | **`15.2%`** | General capability & stability retention |
| **Total Mid-Train** | **`9.585M`** | **`33.70B`** | **`100.0%`** | End-to-end mid-training mix |

**SFT, Compute, and RL Assets (Tables 9–10, App. F, and live HF inspection of `davinci-prover/*`):**
- **Paper SFT (Table 10 / App. F):** `35,861` trajectories (`147,456` max tokens, `36,445` mean, `84,446` P95), trained `5` epochs on `32 x H200`. Teacher trajectory synthesis used `DeepSeek-V4-Flash-0731` (`284B-A13B`) for `48 H200 x 20 days = 23,040 GPU-h` (`~$122,000–$146,000` RunPod reference estimate) + `8 x 20 CPU x 20 days = 76,800 core-h`.
- **Published HF Artifacts (`davinci-prover/*`):**
  - Checkpoints: `davinci-prover-8B-midtrain`, `davinci-prover-9B-midtrain`, `davinci-prover-9B-midtrain-SFT`.
  - `davinci-prover/agentic-prover-SFT`: `35,291` rows.
  - `davinci-prover/agentic-prover-RL` + `agentic-prover-RL-env`: `4,030` tasks / `4,115` trajectories (`2,266` derived from `nvidia/Nemotron-Math-Proofs-v3-RL` + `1,764` from `oProof`/`Goedel`).
  - `davinci-prover/agentic-prover-midtrain` (`Lean 4.35` pass audit):
    - `decompose-4.35-verified`: **`1,785,138 / 4,662,378` (`38.29%` verified pass rate -> `61.71%` unverified/failed)**.
    - `revision-4.35-verified`: **`328,534 / 1,027,263` (`31.98%` verified pass rate -> `68.02%` unverified/failed)**.
  - **License metadata gap:** All `4` HF datasets omit both HF Hub tag and dataset-card SPDX license fields (`tags_lic=[]`, `card_lic=None`).

### 2.3 Benchmarks, Ablations, Compaction, and Decontamination
- **Table 2 (`pass@8`, `30` turns, `200K` context, `temp=1.0`, Lean `v4.26`, Mathlib `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`):**

| Model / Stage | MathOlympiad | MiniF2F | ProofNet | ProverBench | Putnam |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `DeepSeek-V4-Flash-0731` (`284B-A13B` teacher) | `52.2` | `95.9` | `56.5` | `68.9` | `39.7` |
| `Qwen3.5-9B` Base+SFT -> **Midtrain+SFT** | `32.3 -> 35.3` | `92.6 -> 93.9` | `51.1 -> 52.7` | `66.2 -> 66.5` | `22.3 -> 24.9` |
| `Qwen3.5-35B-A3B` Base+SFT -> **Midtrain+SFT** | `35.8 -> 36.1` | `93.0 -> 94.3` | `52.7 -> 53.8` | `66.5 -> 67.1` | `24.3 -> 26.5` |

- **Table 3 (`lean_retrieve` tool impact, `pass@1` avg over `3` runs, w/o -> w/ `lean_retrieve`):**
  - `Qwen3.6-35B-A3B`: MiniF2F `68.0 -> 73.0`, FATE-M `48.7 -> 57.3`, FATE-H `4.0 -> 5.0`, Putnam `3.0 -> 3.4`.
  - `DeepSeek-V4-Flash`: MiniF2F `90.2 -> 91.3`, FATE-M `94.7 -> 99.3`, FATE-H `19.0 -> 29.0`, Putnam `18.9 -> 22.8`.
- **Table 4 (`Qwen3.5-9B` skill vs. agent ablation, MiniF2F / FATE-M / ProofNet):** Base `87.4 / 88.4 / 42.9` -> `+ D_skill (25.3B)` `87.8 / 89.8 / 43.6` -> `+ D_agent (8.4B)` `88.8 / 92.2 / 43.5` -> **Both (`33.7B`)** `90.1 / 93.3 / 44.5`. Notice `D_agent` alone beats `D_skill` (`+1.0` MiniF2F, `+2.4` FATE-M) with `3x` fewer tokens (`8.4B` vs `25.3B`).
- **Table 5 (`Qwen3-8B` YaRN `32K -> 256K`):** Base+SFT `73.4 / 68.0 / 28.4`, `Oprover-8B-Base (65B)+SFT` `80.3 / 73.1 / 30.3`, **Ours (`33B`)+SFT** `85.3 / 85.3 / 40.4` (`+13.7` avg points over Base+SFT).
- **Tables 6 & 11 (Rule-Based Memory Compaction @ `200K` threshold, `<= 8` compactions, zero LLM calls):**
  - `Qwen3.5-9B`: MiniF2F `90.1 -> 97.1`, FATE-M `93.3 -> 96.7`, FATE-H `16.7 -> 28.0`.
  - `Qwen3.5-35B`: MiniF2F `90.1 -> 97.1`, FATE-M `93.7 -> 97.3`, **FATE-H `16.3 -> 42.0` (`+25.7 pp`)**.
  - Operational telemetry (Table 11): `502` compactions across `26,708` turns (`2,201.47M` input tokens, `93.81M` output tokens); median Lean verify latency `0.734 s` (`91.4% <= 10 s`).
- **Table 7 (Decontamination):** `29 / 2,137` problems flagged (`1.36%`: MiniF2F `16/244`, MathOlympiad `9/360`, ProofNet `2/186`, ProverBench `1/325`, Putnam `1/672`, FATE `0/350`), representing `<= 11.55M` tokens (`0.03427%` of corpus).
- **OSS `GAIR-NLP/daVinci-prover` v2 (`MIT`, `pushedAt: 2026-11-13T05:33:38Z`, Lean `4.35.0`):** README reports `DeepSeek-V4.1-flash-1012` at `200` turns `pass@1`: **FATE-H `93.0`, FATE-X `47.0`, Putnam-200 `87.5`**.

### 2.4 Agent/Loop Architecture & Verifier/Anti-Cheating Engineering (`src/dvp/`)
Examining `GAIR-NLP/daVinci-prover` directly reveals sophisticated agentic verification engineering alongside specific divergences from the paper:

1. **8-Tool Surface (`src/dvp/toolkits/schemas.py`, `files.py`, `registry.py`):**
   - `file_read`, `file_write`, `file_edit`, `file_search`, `content_search`, `lean_retrieve`, stationary `lean_verify`, and `python_execute` (`NumPy`, `SymPy`, `mpmath`, read/write confined to `Submission/experiments/`, `65,536` UTF-8 byte input limit, `30s` / `1024 MiB` / `12,000 B` default caps, no network/subprocesses/threads per `docs/python-experiments.md`).
   - **Deferred Auto-Check Batching (`registry.py:49-71`, `files.py:36-76`):** Consecutive `file_edit`/`file_write` calls inside a turn defer verification via `begin_automatic_check_batch` and verify the saved set together in `finish_automatic_check_batch`. Crucially, `_batch_verification_result` refuses to mix one helper module's holes/hashes with the `Submission.lean` entrypoint's strict verdict, pinning `proof_code` and `source_bundle_sha256` to a single coherent primary target (`files.py:66-76`).
   - **Stationary `lean_verify` (`schemas.py:331-365`):** Profile selection (`draft_allow_sorry` vs. `strict`) is inferred automatically from source placeholder presence (`sorry`/`admit`), never exposed as a policy-controlled tool argument.
2. **Out-of-Budget Final Grading (`src/dvp/agent/episode.py:251-350`):**
   - Generation handles truncation (`finish_reason == "length"`), textual tool-call leakage (`looks_like_tool_call_text`), and empty responses separately before stopping.
   - `Episode.finalize()` grades saved sources **once** outside the turn/token budget via `completion.finalize_saved_submission(self)` (`episode.py:321-350`).
3. **Syntax-Only Fixed-Env Lean Parser (`src/dvp/verification/command_parser.py` & `CommandParserWorker.lean`):**
   - A persistent Lean JSONL worker loads a fixed Mathlib parser environment and **never elaborates candidate code, imports candidate modules, or registers dynamic syntax** (`command_parser.py:1-8`).
   - `CommandParserWorker.lean:17-96` strips doc comments, canonicalizes `lemma` -> `theorem` (`canonicalCommand`), and computes `signature_ast` (`normalizedSignature`) by replacing **only the outer declaration's value** (`declValSimple` / `declValEqns` / `whereStructInst`) with a placeholder while preserving any inner declarations inside the signature! Unknown syntax fails closed (`LeanCommandParseError`), blocking parser-level statement tampering and macro smuggling before Comparator runs.
4. **Landlock + Seccomp Process & Filesystem Isolation (`lean_isolation.py`, `native_comparator_sandbox.py`):**
   - `lean_isolation.py` (`POLICY_VERSION = "landlock-seccomp-lean-v1"`): discovers exact runtime ELF/shared-library paths from administrator-owned `toolchain/bin` via `ldd` (`trusted_read_paths`), rejects `_BROAD_ROOTS` (`/`, `/tmp`, `/var/tmp`, `/home`, `/root`, `/inspire`, `/opt`, `/usr`, `/lib`, `/lib64`, `/proc`, `/run`, `/dev`), closes all inherited FDs `>= 3` (`os.closerange`), sets `no_new_privs` (`prctl(38, 1, ...)`), enforces Landlock FS allowlists, and installs a seccomp-BPF filter blocking networking (`socket*`, `connect`, `bind`), ptrace/VM inspection, `io_uring_*`, namespace/mount syscalls, `openat2`/`clone3`, and Landlock-ABI-2 `O_RDONLY|O_TRUNC` truncation (`lean_isolation.py:204-280`).
   - `native_comparator_sandbox.py:15-58` validates every `--ro-bind`/`--bind`/`--setenv` passed by Lake Comparator, banning `/` read/write grants and restricting env vars to an explicit 9-key allowlist.
5. **Anti-Reward-Hacking Evidence Firewall (`src/dvp/agent/verifier_evidence.py`):**
   - `_trusted_verifier_infrastructure` (`verifier_evidence.py:92-116`) **ignores Lean compiler diagnostic strings** so policy-controlled Lean output (`#eval`/error text) can never spoof an infrastructure outage to trigger RL trajectory loss masking.
   - `source_bundle_evidence` (`verifier_evidence.py:55-71`) returns invalidated null fields if outer wrapper and inner `verification` objects disagree on `source_bundle_sha256` or `source_bundle_manifest`.
6. **Gaps & Failure Modes Found:**
   - **Second kernel off by default (`comparator.py:241`):** `"enable_nanoda": False` disables nanoda Rust kernel replay by default (an error under `aletheia audit-check --comparator-config` unless `--allow-no-nanoda`).
   - **Compaction parity drift (`docs/usage.md:191`):** OSS v2 disables the paper's deterministic compaction engine that delivered `+25.7 pp` FATE-H (`42.0` vs `16.3`).
   - **Validation provenance caveat (`docs/release-validation.md:50`):** Recorded 2026-11-04 release acceptance runs executed in unsandboxed mode before the Landlock/seccomp read-isolation policy landed.
   - **Mid-train HF attrition & licensing:** `61.71%` unverified in `decompose-4.35-verified` and `68.02%` unverified in `revision-4.35-verified`; `0/4` HF datasets carry SPDX tags.

---

## 3. Full Excavation of `google-deepmind/formal-papers` (`P499`)

### 3.1 Ecosystem Topology & Shard Inventory (`43` Public Repos)
- **Hub (`google-deepmind/formal-papers`):** `Apache-2.0`, `main @ 642cfe616f`, tag `v4.36.0 @ 73c76b4ba5`, `leanprover/lean4:v4.36.0`, `121` stars. **`0` non-`main` branches, `0` open PRs, `0` closed PRs**, `1` open issue (`formal-papers#1`: macOS APFS case-sensitivity checkout failure).
- **Dependencies (`lake-manifest.json`):** `TauCeti` (`v4.36.0` @ `d91980bd`), `cslib-frontier` (`release-v4.36.0` @ `3edaa3eb`), `cslib` (`v4.36.0` @ `22b39634`), `mathlib4` (`v4.36.0` @ `fc4f59e5`) + inherited `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `quote4`, `batteries`, `Cli`.
- **Hub `PaperLib` Corpus Totals (`main @ 642cfe616f`):**
  - `168,081` tracked git files; **`84,018` `.lean` files** (`84,004` non-Meta + `13` `PaperLib/Meta/*` + `1` `PaperLib/Meta.lean`); **`84,003` `.jsonl` annotations**; **`79,883,453` Lean lines** (`4,543,136,632` bytes = **`4.23 GiB`**); **`602` `megatheorem`** declarations; **`5,136` `@[megatheorem_corollary]`** tags across **`30` domain directories**:

| Domain | `.lean` Files | Domain | `.lean` Files | Domain | `.lean` Files |
| :--- | :---: | :--- | :---: | :--- | :---: |
| `Analysis` | `18,940` | `LinearAlgebra` | `1,902` | `Computability` | `1,519` |
| `Combinatorics` | `8,534` | `InformationTheory` | `1,787` | `AlgebraicTopology` | `1,242` |
| `Probability` | `7,806` | `RepresentationTheory` | `1,571` | `Statistics` | `1,227` |
| `NumberTheory` | `6,520` | `Dynamics` | `2,772` | `CategoryTheory` | `1,218` |
| `Geometry` | `5,075` | `AlgebraicGeometry` | `3,149` | `MeasureTheory` | `1,173` |
| `Optimization` | `3,446` | `RingTheory` | `2,262` | `Order` | `858` |
| `Algebra` | `3,339` | `NumericalAnalysis` | `2,218` | `ModelTheory` | `670` |
| `GroupTheory` | `2,278` | `Topology` | `2,042` | `Logic` | `630` |
| `SetTheory` | `591` | `FieldTheory` | `421` | `KnotTheory` | `406` |
| `Data` | `201` | `LowDimTopology` | `162` | `Condensed` | `45` |

- **Exact Non-Recursive Period-Repo Audit (`42` `formal-papers-<period>` shards):** Standard GitHub recursive tree queries truncate on `2024`, `2025`, and `2026` (`23,768` reported). Exact non-recursive subtree enumeration yields **`26,478` total formalized works** (`26,335` `arxiv` + `20` `journals` + `123` `other`/LIPIcs), `0` non-`main` branches, `0` open PRs, and `0` closed PRs across checked repos:
  - Empty (`0` works, `19` repos): `pre1500`, `1500s`–`1990s`, `2000`–`2003`.
  - Populated (`23` repos, `2004–2026`): `2004`: `2`, `2005`: `2`, `2006`: `2` (`1`+`1j`), `2007`: `3`, `2008`: `46`, `2009`: `62` (`60`+`2j`), `2010`: `77` (`75`+`2j`), `2011`: `64` (`63`+`1j`), `2012`: `106`, `2013`: `109` (`107`+`2j`), `2014`: `127` (`126`+`1j`), `2015`: `152` (`146`+`2j`+`4o`), `2016`: `132` (`131`+`1j`), `2017`: `156` (`152`+`1j`+`3o`), `2018`: `230` (`227`+`1j`+`2o`), `2019`: `334` (`314`+`20o`), `2020`: `733` (`721`+`1j`+`11o`), `2021`: `2,756` (`2,748`+`8o`), `2022`: `3,167` (`3,141`+`2j`+`24o`), `2023`: `3,652` (`3,639`+`13o`, `17★`), `2024`: `4,246` (`4,238`+`8o`, `1★`), `2025`: `4,837` (`4,824`+`2j`+`11o`, `1★`), **`2026`: `5,483`** (`5,463`+`1j`+`19o`, `3★`).
  - Note: Repository GraphQL metadata shows `lic=None` across period shards (while `CONTRIBUTING.md` specifies permissive source-paper licensing rules such as `CC-BY-4.0`/`Apache-2.0`/`arXiv-1.0`).

### 3.2 Governance, Tooling & Verification Architecture
- **Workflow & Tooling (`CONTRIBUTING.md`, `AGENTS.md`, `formalize/SKILL.md`, `scripts/*`):**
  - Contributors scaffold work packages via `scripts/doctor.py` (`PaperRoute` targeting `Papers.<mod_id>` inside `formal-papers-<year>`), pin `formalization.yaml` metadata (validated by `scripts/formalization_yaml.py`), extract reusable concepts into `PaperLib` (`megatheorem`, `@[megatheorem_corollary]`, `@[constructive_zf]`), and freeze target statements via `#sr_verify_against` and `#sr_check_nonvacuous`.
  - Pre-commit & CI (`scripts/pre_commit.py`, `lean_action_ci.yml`, `reverse_cone_ci.py`, `check_source_options.py`, `Axioms.lean`, `KernelCheck.lean`, `ModuleSystem.lean`, `runLinter.lean`):
    - **Built-in test verification:** `scripts/formalization_yaml.py validate` exited `0`, and `python3 -I -B -m unittest discover -s scripts -t scripts -p "test_*.py"` ran **`90` tests in `7.679s` (`OK`)**.
    - **Notable engineering strengths:**
      1. `PaperLib/Meta/Linter/UnusedPropHyp.lean` (`pruneDeadLetsAndElims`) prunes dead `let` bindings and single-constructor eliminators before checking unused explicit `Prop` assumptions.
      2. `scripts/KernelCheck.lean` audits `.olean` IR against source-compiled definitions (`eqModProofs`), catching compiled `@[implemented_by]`/`@[extern]`/`opaque` escapes downstream.
      3. `scripts/lean_source.py` (`_literal_can_start_after`, `_QUAL_NAME`) explicitly guards Unicode mathematical symbols (`0x2100..0x214F`, `0x1D49C..0x1D59F`, `0x2090..0x209C`, `0x1D62..0x1D6A`, `0x2C7C`) and `\u0080-\uffff` identifiers — contrasting Meta Wave-2 R7's pre-R8 ASCII `.isalpha()` infinite loop on Unicode `α`!

---

## 4. Direct Comparison vs. `Aletheia` + Pure-`Init` Lean `4.36.0` Stack & 7 Verified `SOP-23` Catches

### 4.1 Stack Comparison Matrix

| Verification Axis | `google-deepmind/formal-papers` | `GAIR-NLP/daVinci-prover` (OSS v2) | `Aletheia` + Meta Wave-2 + `aletheia-frontier-specs` / `hbri-platos-key` / `soko` |
| :--- | :--- | :--- | :--- |
| **Lean Version & Base** | `leanprover/lean4:v4.36.0` + `mathlib4` + `TauCeti` + `cslib` + `cslib-frontier` (`4.23 GiB`) | `Lean 4.35.0` + `mathlib4` (`56a00585...`) | **`leanprover/lean4:v4.36.0` Pure-`Init` (`"packages": []`, `0` Mathlib)** in specs (`769/769 []`, `353/353 []`, `200/200 []`) + standalone Lean `4.36.0` in Meta Wave-2 (`619` files, `2,251` thms) |
| **Independent Second Kernel** | **None in CI (`lean_action_ci.yml`) or `pre_commit.py`**; `Axioms.lean` uses `importModules ... (trustLevel := 1024)` | Lake Comparator present, but **`"enable_nanoda": False` by default (`comparator.py:241`)** | **Mandatory `leanchecker --fresh RC=0`** across every module + `aletheia audit-check --comparator-config` (`require_nanoda=True`) |
| **Axiom & Non-Vacuity Enforcement** | Allows `[propext, Classical.choice, Quot.sound]` except `@[constructive_zf]`; `#sr_verify_against` & `#sr_check_nonvacuous` have **syntactic/parameterized bypasses** | `verify_axioms` + draft/strict profile separation (`sorry`/`admit` placeholder tracking) | **Literal `[]` axioms** (`769/769 []` in `aletheia-frontier-specs`, `353/353 []` in `hbri-platos-key`, `200/200 []` in `soko`, `756 []` in Meta Wave-2), fail-closed `verify_lean_axioms_strict.py` / `check_axioms_strict.py` (`4/4` negative controls `RC=1`), `whnf`-grounded non-vacuity |
| **Statement Tamper Protection** | `#sr_verify_against` frozen symbol check (bypassed on `Nat -> Prop` predicates) | **`CommandParserWorker.lean`** fixed-env syntax AST hashing (`normalizedSignature`) | Strict AST + prompt/spec binding + `alpha_skeleton_sha256` + R5 mutation (`verify_specs_exact_q.py` / `audit-check`) |
| **Sandboxing & Evidence Isolation** | Standard GitHub Actions / local pre-commit | **Best-in-class Landlock + seccomp** (`lean_isolation.py`, `native_comparator_sandbox.py`) + compiler-text RL firewall (`verifier_evidence.py`) | Strict `-I -B` / `-I -O -B` / `-I -B -W error` 3-mode parity, `--strict-ancestors`, strict JSON duplicate/NaN rejection |
| **Repo Cross-Platform Hygiene** | `30` case collisions in `PaperLib/`, missing `.jsonl`, 404 quickstart docs | `MIT` repo hygiene clean, but `0/4` HF dataset SPDX tags | `audit-check` zero-CRLF/zero-`__pycache__`/zero-host-path-leak gating on all repos & reports |

### 4.2 Seven Locally-Verified `SOP-23` Findings on `google-deepmind/formal-papers`

1. **`#sr_verify_against` Parameterized-`Prop` Predicate Bypass (`PaperLib/Meta/Audit.lean`):**
   - *Live Lean `4.36.0` Negative Control (`NegControl2.lean`, `rc=1`):* `def spec_prop : Prop := 1 = 2` vs. `def proof_prop : Prop := True` fails closed with `[PaperLib Gate] Type mismatch between proof_prop (Prop) and frozen statement spec_prop (1 = 2).`
   - *Live Lean `4.36.0` Bypass Reproduction (`Repro.lean`, **`rc=0`**, empty stdout/stderr):* `def spec_param (n : Nat) : Prop := n = n + 1` vs. `def proof_param (_n : Nat) : Prop := True` **passes `#sr_verify_against proof_param spec_param` cleanly**, because `rawSpecType.consumeMData.isProp` is `false` for `Nat -> Prop`, checking only function type equivalence and never unfolding bodies.
2. **`#sr_check_nonvacuous` & `StyleAudit` Syntactic-Only Blindspots (`PaperLib/Meta/{VacuityAudit,StyleAudit,Linter/UnusedPropHyp}.lean`):**
   - *Live Lean `4.36.0` Negative Control (`NegControl.lean`, `rc=1`):* `theorem vac_false (_h : False) : 3 = 4 := False.elim _h` is rejected with `[PaperLib Non-Vacuity Gate] vac_false assumes False directly.`
   - *Live Lean `4.36.0` Bypass Reproductions (`Repro.lean`, **`rc=0`**, empty stdout/stderr):*
     - `theorem vac_arith (_h : 1 = 2) : 3 = 4 := by contradiction` **passes `#sr_check_nonvacuous`** cleanly (contradiction hypothesis is `1 = 2`, not literal `False`).
     - `def MyEq (x : Nat) : Prop := x = x` + `theorem my_eq_thm (n : Nat) : MyEq n := rfl` **passes `#sr_check_nonvacuous`** cleanly (`whnfD` is not run before `isSyntacticEqSelf` / `isSyntacticExcludedMiddle`). Additionally, `UnusedPropHyp.lean` skips implicit/typeclass `Prop` binders.
3. **`check_source_options.py` `_SOUNDNESS_BYPASS_RE` Regex Misses:**
   - *Live Python `3 -B` Reproduction:* Passing `module`-headed snippets to `check_source_options.forbidden_tokens(..., check_headers=True, in_papers=False)` returned `{}` (clean pass) for `@[inline, implemented_by foo] def bar : Nat := 0`, `attribute [implemented_by foo] bar`, and `@[inline, extern "c_foo"] def bar : Nat := 0`, whereas `set_option debug.skipKernelTC true ...` triggered `{2: {'set_option', 'skipKernelTC'}}`. (`KernelCheck.lean` catches `.olean` overrides downstream, but source pre-filtering is bypassed.)
   - *Full-Corpus Scan (`rg` prefilter -> `check_source_options.forbidden_tokens` + `lean_source.strip_comments_and_strings`):* Pre-filtering all `84,004` non-Meta `.lean` files (`4.23 GiB`) for `\b(sorry|admit|implemented_by|extern|skipKernelTC|ofReduceBool|trustCompiler|native_decide|set_option)\b` matched `1,819` candidate files; running `cso.forbidden_tokens(..., check_headers=False, in_papers=False)` and comment-stripped regex checks across all `1,819` candidates yielded `5` total hits—every one inside `PaperLib/Meta/` (`Audit.lean`, `Compat.lean`, `ForbidAxioms.lean`, `SetOption.lean`, `SorryStatement.lean`)—and **`0` non-Meta hits** (`cso=0`, `sorry/admit=0`, `bypass=0`). (`check_source_options` itself only misses multi-attribute and `attribute [...]` forms as demonstrated above.)
4. **Absence of Independent `leanchecker --fresh` in Hub CI & Zero CI on Period Shards:**
   - Neither `.github/workflows/lean_action_ci.yml` nor `scripts/pre_commit.py` invokes `leanchecker --fresh` (or `nanoda`), `Axioms.lean` loads with `trustLevel := 1024`, and `.github/workflows` returns HTTP 404 across checked `formal-papers-{2024,2025,2026}` shards.
5. **30 Case-Insensitive Path Collisions (`formal-papers#1`):**
   - `main @ 642cfe616f` has `30` case-colliding paths (`15` `.lean` + `15` `.jsonl` pairs, e.g., `NAry`/`Nary`, `FTRL`/`Ftrl`, `BorellTIS`/`BorellTis`), breaking case-insensitive macOS APFS checkouts.
6. **Missing `.jsonl` Annotation & Umbrella Drift (`PaperLib/Combinatorics/BoundedExpansion.lean` & `toc-v021a009`):**
   - `84,004` non-Meta `.lean` files vs. `84,003` `.jsonl` files: `PaperLib/Combinatorics/BoundedExpansion.lean` (an umbrella re-export module) lacks a companion `.jsonl`; separately, `formal-papers-2025/journals/toc-v021a009/README.md` documents a `Papers/toc-v021a009.lean` umbrella absent from `Papers/`.
7. **Broken Quickstart Example Target (`README.md`, `CONTRIBUTING.md`, `doctor.py`):**
   - Hub onboarding docs and `scripts/doctor.py` reference `formal-papers-2024/arxiv/2407.14091`, which returns HTTP 404 and is absent from the `4,238` arXiv directories in `formal-papers-2024`.

---

## 5. `SOP-19` & `SOP-16` Turn-0 Interposition Matrix (`NO_FORCED_BRIDGE`)

Turn-0 `portal_ingest_interpose.py` results (domain-stripped structural primitive matching + `epistemic_rag.sqlite`):
- **`P498` (`interpose_davinci.json`, `sha256:a38b90c81e4f7507452d02a4564a0117d6912afa1bea93ae384f4005cde207a0`):** **`5/7` pillars hit** (`verification_swarm=10`, `optimization_quantization=6`, `pure_math_formal=5`, `architecture_silicon=2`, `physical_engineering=1`, `bio_connectome=0`, `historical_heritage=0`) + `12/12` `EXACT_OPERATOR_VERIFIED` RAG hits (incl. `Foundation-0/aletheia`, `track-s62-ceer-lean4-silicon-recursion`, `track-s168-aletheia-velocity-engine`, `track-s213-rlvr-info-bounds`, `track-s158-sop-gap-curator`).
- **`P499` (`interpose_gdm.json`, `sha256:d8e7be03c6055fc72f859b718adc9165be3637504f4292ff0e92c928ababbabf`):** **`4/7` pillars hit** (`pure_math_formal=12`, `optimization_quantization=4`, `verification_swarm=3`, `architecture_silicon=2`, `bio_connectome=0`, `historical_heritage=0`, `physical_engineering=0`) + `12/12` `EXACT_OPERATOR_VERIFIED` RAG hits (incl. `track-s44-formal-agent-quantum-hodge-tomography`, `track-s168-aletheia-velocity-engine`, `track-s110-geosphere-weft-conservation`, `lean:track-s90/HeritageExactOperators.lean`).

### Exact-Operator Transfer Plan & Strict `NO_FORCED_BRIDGE` Boundaries

| Target Internal Stack | Actionable Exact-Operator Transfer | Explicit `NO_FORCED_BRIDGE` Boundary (`Law 5` / `SOP-16`) |
| :--- | :--- | :--- |
| **Meta Wave-2 Phase-2 & `Aletheia` Lean Verifier (`~$62.85` HTTP budget left + `$0` Lean `4.36.0` `619` files / `2,251` thms)** | **(1) Zero-HTTP Failure Trace Harvest:** Convert the `388` already-paid Track B Lean candidates in `staged/` that passed/failed compiler checks against our `619` `leanchecker --fresh RC=0` winners into compiler-diagnostic -> repaired-proof **Proof Revision SFT/DPO pairs** (`P498` Table 1 `3.84B` Proof Revision insight) without spending Meta chat quota on unverified generations (`38.29%` HF pass warning).<br>**(2) Syntax-Only Signature Lock (`P498`):** Port `CommandParserWorker.lean`'s outer-body stripping (`normalizedSignature`) into `Aletheia` / `run_meta_wave2.py` to complement our R8 Unicode scanner fix (`_is_lean_ident_start_char`).<br>**(3) Deterministic Rule-Based Compaction + Batched File Checks (`P498`):** Retain statement + current proof + last diagnostics during multi-turn repair, deferring checks across consecutive edits (`registry.py:49`).<br>**(4) Dead-Eliminator Pruning + `whnf` Guard (`P499`):** Combine `UnusedPropHyp.lean` (`pruneDeadLetsAndElims`) and `KernelCheck.lean` (`eqModProofs`) with `Aletheia` `whnf`-first nonvacuity & `leanchecker --fresh` (never GDM's `trustLevel := 1024` shortcut or `whnf`-skip). | **DO NOT** replicate `23,040 H200 GPU-h` Mathlib mid-training on the `$62.85` Meta Wave-2 budget; **DO NOT** ingest HF `davinci-prover/*` into public `verified-reasoning-lean4-v1` until SPDX license gaps and `>61%` unverified splits are isolated and resolved. |
| **`hbri-platos-key` (`353/353 []`), `aletheia-frontier-specs` (`769/769 []`), `soko` (`200/200 []`)** | **(1) Keep Pure-`Init` Lean `4.36.0` (`"packages": []`)!** Maintain strict `[]` axiom checks (`verify_lean_axioms_strict.py`, `check_axioms_strict.py`, `leanchecker --fresh RC=0`).<br>**(2) Post-Publication Archival Path:** After public paper/arXiv release under `Apache-2.0`/`CC-BY-4.0`/`arXiv-1.0`, `formal-papers-2026` accepts standalone Lean `v4.36.0` modules (`Papers.<mod_id>`) pinned to exact matching toolchain `v4.36.0` (`@[constructive_zf]` aligns with minimal-axiom bridges). | **DO NOT** add `mathlib4`, `TauCeti`, `cslib`, or `PaperLib` as dependencies of `hbri-platos-key`, `aletheia-frontier-specs`, or `soko` Pure-`Init` packages (`4.23 GiB` coupling would destroy `0`-dependency standalone kernel proofs). |
| **`Foundation-0/bayt-al-hikma` (`SOP-16`)** | Only consider optional post-publication cross-indexing into `PaperLib`'s `Algebra/ContinuedFractions/` or `Order/Lattice/` after `OWN_TERMS_FIRST` monograph publication under `CC-BY-4.0`. | **Strict `NO_FORCED_BRIDGE`:** Do not retroactively cast classical treatises (`HeritageExactOperators.lean`) into `PaperLib` `megatheorem` or RL theorem-proving harnesses. |

---

## 6. Preregistered Follow-Up Queue (`EXP-PORTAL-GDM-DAVINCI-EXCAVATION-BATCH`)

Appended to `cartography/EXPERIMENTATION_QUEUE.md` (`$0.00` CPU-only):
1. **`EXP-GDM-499-META-HARDENING-REPRO` (`aletheia` `--lean-audit` + Meta Gate):** Mechanically verify all 4 local `Aletheia` patches closing GDM's `#sr_verify_against` parameterized-`Prop` bypass, `#sr_check_nonvacuous` `1=2`/`MyEq` `whnf`-skip, `check_source_options` multi-attr/`attribute [...]` regex misses, and `daVinci` `"enable_nanoda": False` default (`--comparator-config`) across `3x -I -B` + `4` negative controls.
2. **`EXP-DVP-498-METAW2-TRACE-REVISION-HARVEST` (`$0` CPU on saved `Meta Wave-2` shards):** Extract paired `(compiler_error, repaired_lean4_proof)` triples from existing `2,412` saved Track B records using `leanchecker --fresh RC=0` as the sole labeler, measuring clean `[]`-axiom recovery yield vs. unverified filtering baseline.
3. **`EXP-DVP-498-RULE-COMPACT-SIGNATURE-PORT` (`Aletheia` + Multi-Turn Lean Loop):** Prototype syntax-only outer-body stripping (`normalizedSignature`) + deterministic rule-based compaction on long-horizon Lean `4.36.0` repair traces (`<= 8` compactions), verifying `0` statement-mutation escapes (`R5`).
