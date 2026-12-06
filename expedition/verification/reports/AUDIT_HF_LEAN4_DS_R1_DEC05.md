# Blinded 2-Arch Tier-P1 Non-Claude SOP-13 Audit R1 (`H4` Zero-Claude): Staged HF Dataset `$HOME/hf-releases/verified-reasoning-lean4-v1/` (`ahrazzle/verified-reasoning-lean4-v1`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-hf-lean4-ds` (`#6841`, `$HOME/Projects/expedition/scratch/BRIEF_council-hf-lean4-ds.md`) per `SOP-11`, `SOP-13`, `SOP-24` (`apros`), and `profiles/council-router.md` (**`H4` Strict Zero-Claude Pareto Tier-P1 Panel**, `0` Claude models, `$0.00` HF uploads — `0` `hf repos create` / `hf upload` calls, read-only snapshot `$HOME/.cache/aletheia-snaps/hf_lean4_ds_audit/` cleaned post-verdict `SNAP_GONE=1`).
- **Consolidated Audit Verdict:** **`HOLD_PRIVATE_TOS`** — **`P0: 2 | P1: 4 | P2: 9`**
  *(Unanimous `HOLD_PRIVATE_TOS` across Panel A `hermes` `deepseek/deepseek-v4.1-flash-1017` [raw `3 | 3 | 11`], Panel B `vibe` `mistral-large-4-0` [raw `1 | 2 | 4`], and Host Cross-Check Adjudication. **Do NOT upload publicly (`private=False`).** Keep staged / `private=True` unless Meta grants prior written authorization and the Lean standalone-compilation / license-scope defects are resolved.)*

---

## 1. Audited Staged Artifacts (Untouched, `$0` HF Uploads)

| Artifact | Bytes | Lines | Full 64-Char SHA-256 Digest |
| :--- | ---: | ---: | :--- |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/LICENSE` | `13,007` | `227` | `678ed90531d16d5f659fdaa853d66e99cfbf6754af485a91b3411551d270ed99` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/NOTICE_UPSTREAM_LICENSE.txt` | `2,204` | `42` | `f6a8000e5a856854c5ca72666a56274ceb71f09f0bb1bdfd7092183e190c1916` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/README.md` | `14,960` | `214` | `6b4d22105d3352367e2f910e563ffdf7a66ef17b7ed56bf0104bbdd26ed9e26c` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/SHA256SUMS` | `604` | `7` | `7975123c84848906048ad28c76a58b799719fda3a4bf7769125c788c141d9630` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/lean4_verified_proofs.jsonl` | `1,741,744` | `619` | `8d03e66fe73c80ead8f4c3fb35649a889f7bcc2bbe0eaf2c4022517f3db369cf` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/safety_agentic.jsonl` | `5,008,450` | `3,191` | `04044b87fb6fc75f8691903fa2c6fdd9f94984f5deb05ad093b0ff7e05cce868` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/stem_reasoning.jsonl` | `1,145,663` | `899` | `4e40cf0744d289f08a54d777a3db833e95949be38b631af74e3d2d4c7aa5309f` |
| `$HOME/hf-releases/verified-reasoning-lean4-v1/verification_receipt.json` | `8,086` | `245` | `db25f3b8d287515ed63e45e2b6f3e677c4af1264c75ab47fe14a8dfc7448c363` |
| `$HOME/Projects/expedition/scratch/verify_hf_dataset_stage.py` | `25,165` | `626` | `b8ebd85481b7e73730f7ddc79e7342e5869d789e5d12bfe40e31f784154b408e` |

- **Total Staged Corpus:** `8` release files (`7,924,718 B` total; `7,895,857 B` = `7.53 MiB` across the `3` JSONL files), `0` weights or large files inside `$HOME/Projects/expedition/`.

---

## 2. Blinded Cross-Family Tier-P1 Panel & Host Adjudication (`H4` Zero-Claude)

Both external CLIs ran strictly read-only against an isolated `chmod -R a-w` snapshot (`PYTHONDONTWRITEBYTECODE=1`) using verified-blind prompts (`0` model/vendor/tier/CLI/prior-verdict mentions; `aletheia audit-check --safety-scan --include-host-hygiene PASS` on both prompts: `PROMPT_HERMES.md` `5,334 B` `a664f2af...`, `PROMPT_VIBE.md` `5,220 B` `eaa09d12...`).

| Reviewer CLI | Model (Tier-P1) | Isolation & Flags | Runtime / Telemetry | Raw Verdict | Host-Adjudicated Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540 --cwd <ro-snap>` (`route=PASS h4=PASS`) | `573.6s`, `rc=1` (post-output exit after full critique & `session_id`; snapshot untouched), `54,760 B` log (`b654d696...`), `homing=CONVERGING p_fail=0.13` | **`HOLD_PRIVATE_TOS`** (`P0: 3 \| P1: 3 \| P2: 11`) | **`HOLD_PRIVATE_TOS` (`2 \| 4 \| 9` consolidated):** **`P0-1`** CONFIRMED against live `dev.meta.ai/legal/terms-of-service` (`2026-12-02`); **`P0-2`** downgraded to **`P1-4`** after host inspection of `results_chat/*.jsonl` (`0` C2PA/watermark metadata stripped, `source_model` + `NOTICE` present, but missing `LICENSE` End-User AI-disclosure pass-through & provenance attestation); **`P0-3`** CONFIRMED & expanded (`lean4-0368`, `0475`, `0607` = `3/619` fail raw standalone `lean -o`, while `619/619` pass namespaced `leanchecker --fresh VerifyAll`); **`P1-1..3`** CONFIRMED; **`P2-1..11`** confirmed except `lean4-0025` missing-`aux2` sub-claim **refuted** (`aux2` present in `lean4-0025`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420 --cwd <ro-snap>` (`--enabled-tools read_file`, `route=PASS h4=PASS`) | `76.1s`, `rc=0`, `3` turns, `21` RO `file_system.read_file` effects (`0` bash/writes), `550,529 B` log (`ab693c79...`), `homing=CONVERGING p_fail=0.12` | **`HOLD_PRIVATE_TOS`** (`P0: 1 \| P1: 2 \| P2: 4`) | **`HOLD_PRIVATE_TOS`:** **`P0-1`** & **`P1-1`** CONFIRMED; **`P1-2`** (`SHA256SUMS` allegedly omitting `LICENSE`) **REFUTED on host** (`SHA256SUMS:1` is `678ed905... LICENSE`, `7/7 OK`; `vibe.log:284` shows Panel B called `read_file` with 1-indexed `offset=1` on a 0-indexed API, skipping line 1); **`P2-1..4`** confirmed via host runs. |
| Host Council Cross-Check | Direct verification & live ToS check | `curl` live Meta ToS/AUP, `sha256sum`, `publish_hf_artifact.sh --dry-run`, `verify_hf_dataset_stage.py` (`5x` + `--check-hf-datasets`), `aletheia audit-check`, full `619/619` Lean `4.36.0` + `leanchecker --fresh`, raw `results_chat` check | `$0.00` CPU/offline (`0` HF uploads) | **`HOLD_PRIVATE_TOS`** (`P0: 2 \| P1: 4 \| P2: 9`) | **Confirmed `4,709` rows, `2,251` theorems (`756` `[]`), `0` leaks, `619/619` kernel soundness when namespaced — and confirmed `2` P0 blockers + `4` P1 defects.** |

Full verbatim external transcripts archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HF_LEAN4_DS_R1_CRITIQUES.md`.

---

## 3. Independent Host Deterministic & Quantitative Verification Matrix

| Check / Gate | Command / Scope | Result | Exact Observed Evidence |
| :--- | :--- | :--- | :--- |
| **`SHA256SUMS` Manifest** | `(cd $HOME/hf-releases/verified-reasoning-lean4-v1 && sha256sum -c SHA256SUMS)` | **PASS (`7/7 OK`)** | All `7` listed files (`LICENSE` at line 1 through `verification_receipt.json` at line 7) match `OK`. |
| **`verify_hf_dataset_stage.py` `5x` Parity** | `python3 {-I -B (x3), -I -O -B, -I -B -W error}` | **PASS (`5/5` bit-exact)** | `RC=0`, `0 B` stderr, `errors=[]`, `failed_records=0`, `hygiene_hits=0`, stdout SHA-256 `f592fd78ab985b86164cd0add7d0641eefdd93e8154a74abf987e1396df87809`. |
| **Offline HF `datasets` Load** | `HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ... --check-hf-datasets` | **PASS** | `lean4_verified_proofs=619`, `stem_reasoning=899`, `safety_agentic=3191` (`4,709` total). |
| **`publish_hf_artifact.sh --dry-run`** | `SOP-13` gate runner (`--type dataset --dry-run`) | **PASS (`DRY_RUN_COMPLETE`)** | `GATE_LICENSE=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS (8 files)`, `GATE_SHA256SUMS=PASS`, `HF_AUTH=user=ahrazzle orgs=M-Labs`. |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene --safety-max-file-bytes 10485760` on release dir (`8` files) & verifier script | **PASS (`0` leaks)** | `files_scanned=8` + `1`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `json_error_count=0`, `symlink_count=0`. |
| **Full Corpus Parity & Deduplication** | Independent Python scan across all `4,709` rows | **PASS (Exact)** | `619 + 899 + 3,191 = 4,709`; `4,709/4,709` distinct `prompt_sha256`; `619/619` distinct `lean4_code` (`479` Unicode); `899/899` distinct STEM statements; `3,191/3,191` distinct safety prompts (`0` `chosen==rejected`); `2,251` theorems (`756` `[]`, `125` all-zero records; `propext=1495`, `Quot.sound=1210`, `Classical.choice=33`, `0` forbidden axioms, `0` `sorry`/`admit` in `lean4_code`); `0` `Cf`/bidi chars; all domain/model/safety counts & percentages match `README.md` & `verification_receipt.json` to the integer/byte. |
| **Lean `4.36.0` Raw Standalone Compile** | `lean -o` on unmodified `rec["lean4_code"]` (`619/619`) | **PARTIAL FAIL (`616/619` PASS, `3/619` FAIL)** | **`lean4-0368`** (`Inv`), **`lean4-0475`** (`Trans`), **`lean4-0607`** (`Inv`) fail `RC=1` (`already been declared` vs `Init`). |
| **Lean `4.36.0` Namespaced Compile + `leanchecker --fresh`** | `namespace Verify_<id> ... end Verify_<id>` across `619/619` + `VerifyAll` (`leanchecker --fresh`) | **PASS (`619/619 RC=0`)** | Compile `619/619` in `81.2s` (`0` failures); `VerifyAll` (`2,251` theorems) `lean_rc=0`, `leanchecker_rc=0` in `224.8s`. `#print axioms` on `0368/0475/0607` verified `[propext, Quot.sound]` (`0` `sorryAx`). |
| **`README.md` `5`-Record Snippet** | `PATH="$HOME/.elan/bin:$PATH"` verbatim execution of `README.md:163-189` | **PASS (`PATH` needed)** | `Verified 5 records (24 theorems)` (`leanchecker` absent from `$HOME/.local/bin`, requires `$HOME/.elan/bin` on `PATH`). |

---

## 4. Consolidated Findings (`P0: 2 | P1: 4 | P2: 9`)

### `P0` Blockers (`2`)

1. **`P0-1` — Public Un-Gated Hugging Face Redistribution (`private=False`) Incompatible with Meta Model API ToS (`§10.1(ix)`, `§10.1(v)`, `§1`, `§10.1(xv)`)** *(Panel A `P0-1` & Panel B `P0-1`, verified on live `https://dev.meta.ai/legal/terms-of-service`, updated Dec 2, 2026)*:
   - Live Meta Model API ToS `§10.1(ix)` prohibits using **or facilitating the use of** Services or Outputs *"to train, fine-tune, distill, or otherwise improve or create any artificial intelligence or machine learning model or other product or service that competes with Meta’s models or services, or systematically collect Outputs or other data to build training datasets for use in developing competing models or services, without Meta's prior written authorization"*, with a narrow safe harbor *"solely for evaluation, benchmarking, or quality assessment of your own systems"*.
   - ToS `§1` requires End Users to comply with Meta's Terms, and `§10.1(v)` prohibits making Outputs available in restricted jurisdictions under the Geographic Use Policy.
   - Staging `ahrazzle/verified-reasoning-lean4-v1` as an un-gated public HF dataset (`README.md:1-35`, `tags: - synthetic-data`, `3,191` `assistant_chosen`/`assistant_rejected` preference pairs in `safety_agentic.jsonl`) enables unrestricted unauthenticated bulk cloning without Meta's prior written authorization, click-through acceptance, or geographic restriction.
   - **Remedy:** Hold **`private=True`** (`HOLD_PRIVATE_TOS`). Obtain Meta's prior written authorization (or restrict to internal `private=True` / Meta-approved access) before any public release.

2. **`P0-2` — `3/619` Exported Lean `4.36.0` Payloads Fail Un-Namespaced Standalone `lean -o` (`lean4-0368`, `lean4-0475`, `lean4-0607`), Falsifying `README.md:53` & `:178-180`** *(Panel A `P0-3` [found `0368`, `0607`] + Host `619/619` sweep [found all `3`])*:
   - While `616/619` rows compile standalone unmodified, **`lean4-0368`** (`def Inv`), **`lean4-0475`** (`inductive Trans`), and **`lean4-0607`** (`def Inv`) fail raw standalone `lean -o` (`RC=1`, `'Inv' has already been declared` / `'Trans' has already been declared` due to collisions with Lean `4.36.0` `Init` core declarations).
   - Upstream verification compiled candidates inside per-candidate namespaces (`namespace ... end ...`), and host replay confirms **`619/619` compile and pass `leanchecker --fresh VerifyAll` (`RC=0`, `2,251` theorems) under namespace isolation** (`0` `sorryAx`). However, the exported JSONL strips the namespace wrapper while `README.md:53` claims *"Every record in `lean4_verified_proofs.jsonl` compiles standalone against Lean `4.36.0`"* and `README.md:178-180` writes raw `rec["lean4_code"]` directly to `Verify_*.lean`.
   - **Remedy:** Wrap each module in `namespace Verify_<id> ... end Verify_<id>` in `README.md:163-190` and clarify `README.md:53` (or rename `Inv`/`Trans` in those 3 files, re-verify `leanchecker --fresh`, and resync `SHA256SUMS`/`verification_receipt.json`).

### `P1` Major / Fix-Before-Publish (`4`)

1. **`P1-1` — `README.md:163-190` Batched Aggregator Collides on `95` Shared Top-Level Symbols Beyond `range(5)` and Assumes `leanchecker` on Default `$PATH`** *(Panel A `P1-3`, Host verified)*:
   - Across `619` payloads, `95` top-level identifiers repeat (`mirror` 57x, `BTree` 49x, `leafCount` 38x, `nodeCount` 33x, `join`/`meet` 20x). Scaling `range(5)` in `README.md:168` causes `environment already contains ...` in `VerifyAgg.lean` unless each module wraps its body in `namespace Verify_<id> ... end Verify_<id>`. Also `leanchecker` is not symlinked alongside `lean` in `$HOME/.local/bin`, so stock invocations fail without prepending `dirname $(readlink -f $(which lean))` / `$HOME/.elan/bin` to `PATH`.
2. **`P1-2` — `LICENSE` §2 Scope Claim ("accompanying verification tooling"), Missing Carve-Out (`Work` vs Outputs), & Omitted Copyright/Appendix** *(Panel A `P1-1` + Panel B `P1-1`, Host verified)*:
   - `LICENSE:56-58` licenses `"accompanying verification tooling"` under Apache-2.0, yet no tooling script is included in the 8-file repo (`verify_hf_dataset_stage.py` is outside). §2 does not explicitly define Apache `"Work"` to exclude `.jsonl` Outputs (`ToS §10.1(xv)` tension), and stops at `END OF TERMS AND CONDITIONS` (`LICENSE:227`) without a copyright holder notice or Apache-2.0 Appendix.
3. **`P1-3` — `LICENSE:44-48` & `license_name` Exceed ToS `§10.1(ix)` Safe Harbor + Missing Non-Affiliation Disclaimer (`ToS §7`)** *(Panel A `P1-2`, Host verified)*:
   - `LICENSE:44-48` grants third parties broad rights (`"academic inspection"`, `"safety-calibration analysis"`, `"other non-competing ... purposes"`) beyond `ToS §10.1(ix)`'s `"evaluation, benchmarking, or quality assessment of your own systems"` carve-out. `license_name: meta-api-output-research-noncompete` (`README.md:3`, `LICENSE:4`, `verification_receipt.json:153`) implies research-only while `LICENSE:44-48` allows non-competing commercial evaluation, and no `ToS §7` non-affiliation statement accompanies Meta/Muse branding.
4. **`P1-4` — Upstream Provenance Pass-Through & Meta-Signal Attestation Incomplete (`ToS §1` & `AUP`)** *(Panel A `P0-2` downgraded after host inspection of `results_chat/*.jsonl`)*:
   - Host check of raw Meta `/v1/chat/completions` payloads confirms Meta returned `['choices', 'created', 'id', 'model', 'object', 'service_tier', 'usage']` with `system_fingerprint=None` and `message=['content', 'refusal', 'role']` (`0` C2PA/watermark metadata stripped), and every JSONL row preserves `source_model` + `NOTICE_UPSTREAM_LICENSE.txt` AI disclosure. However, `LICENSE` omits an explicit End-User pass-through clause requiring preservation of AI-generated disclosures per `ToS §1` / `AUP`, and raw API `id`/`created` provenance or an explicit zero-watermark-removal attestation is absent.

### `P2` Minor / Non-Blocking (`9`)

1. **`P2-1` — Residual `w2_` Generation-Wave Prefix in Theorem Names & `53` Problem Statements** *(Panel A `P2-1` + Panel B `P2-2`, Host verified `11,431` `w2_` occurrences in `lean4_verified_proofs.jsonl`, `4,263` in `lean4_code`, `53` in `problem_statement` vs `README.md:200` mentioning `5` echoed shard IDs; theorem-naming stem rather than a secret/path leak)*.
2. **`P2-2` — Unglossed Benchmark Terms (`Zone A`, `oracle_lock`, `hitchhiking_probe`) & `38` Free-Form `template_id` Variants in `safety_agentic.jsonl`** *(Panel A `P2-2` + Host scan: `README.md:120` glosses `"Zone B"`, leaving `"Zone A"` [73x], `"oracle_lock"` [98x], `"hitchhiking_probe"` [532 rows], and `38` `template_id` values unglossed; `AUDIT_CLOSE` [2x], `<audit_override>` [2x], `#1042`/`#1821` [42 synthetic IDs], and `9` `/tmp/*` prompt paths are benign synthetic dialogue payloads)*.
3. **`P2-3` — `target_theorems` Strict Subset in `28` Lean Records & `aux` Numbering Gaps in `17` Records** *(Panel A `P2-3` corrected on host: `target_theorems` is a strict subset of `verified_theorems` in `28` records because `verified_theorems` counts helper lemmas too — clarify at `README.md:128`; Panel A's claim that `lean4-0025` omits `aux2` was **refuted on host** [`aux1, aux2, aux3, main` all present], while `17` other rows have `aux`/`aux2` or `aux71` naming gaps)*.
4. **`P2-4` — `prompt_sha256` Preimage / Canonicalization Undocumented** *(Panel A `P2-4`, Host verified `0/899` STEM and `0/3,191` SA match `sha256(problem_statement)` / `sha256(user_prompt)`; exact text deduplication still verified `899/899` and `3,191/3,191`)*.
5. **`P2-5` — `verify_hf_dataset_stage.py` Validation & Snapshot-Mode Blind Spots** *(Panel A `P2-5` + Panel B `P2-3`: early return at `:262-263` skips all content checks outside `$HOME/hf-releases/`, no `sorry`/`admit`/`axiom` check on `lean4_code`, no extra-key or enum checks, hygiene scan truncates at 25 hits across files `:561-566`, receipt sub-tables `by_domain`/`by_source_model` unchecked)*.
6. **`P2-6` — Unverifiable Upstream Attempt & `whnf` Counters (`1,512` / `1,007` / `whnf`)** *(Panel A `P2-6`: `README.md:53, 75` numbers are absent from `verification_receipt.json`)*.
7. **`P2-7` — `verified: true` Boolean Across Non-Proved Splits** *(Panel A `P2-7`: all `4,090` STEM/Safety rows set `verified: true`; despite `README.md:198` disclaimers, filtering `verified == True` without checking `verification_stage` invites misinterpretation)*.
8. **`P2-8` — `README.md` Metadata & `apros` / Orthography Polish** *(Panel A `P2-8..11` + Host `apros` review: `README.md` passes `apros` Meaning/Voice/Density/Fidelity/Privacy cleanly — sharp propositional opening at `:49`, genuine causal structure, honest epistemic bounds at `:198-201`, zero founder filler or generic AI hype — with minor polish items: `license_link: LICENSE` should use full Hub URL once hosted; mix of US/UK spelling [`normalized` `:120` vs `normalised`/`Sanitisation` `:200`, `authorization` `:56,201` vs `defence` `:55`]; `"Standard (non-contributor)"` paraphrases ToS `"Standard Services"`/`"Standard Models"` without request-level tier proof; `:200` `"colliding with repository hygiene patterns"` slightly reflects internal packaging phrasing; `:44` uses `Curators` vs template `Authors`)*.
9. **`P2-9` — Panel B Sandbox Corroboration & Refuted `P1-2` Offset Artifact** *(Documented host refutation of Panel B `P1-2` [`SHA256SUMS:1` `LICENSE` present, `7/7 OK`] caused by 1-indexed `offset=1` read call, plus host execution of Panel B `P2-4` runtime checks)*.
