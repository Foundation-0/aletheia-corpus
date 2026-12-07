# HALO Competition Phase 2 Execution Receipt — Candidate B `private=True` Pin, Companion Datasets & Private `ahrazzle/halo-private` Staging

- **Worker:** `halo-candb-executor` (`#7175` -> `[GO-MODAL]` `#7190`)
- **Date (UTC):** `2026-12-06T17:45Z`
- **Status:** **`[done]`** (Private staging complete; **public `ahrazzle/halo` push & `private=False` HF flips HELD** strictly pending PI confirmation of Terms §5.1(f) `wc-opti`/`wc-spec` collaborator hygiene & `halo-competition` GitHub App installation!)
- **Modal Slot & Profile Hygiene:**
  - Executed strictly on **`--profile ahraz-arifuddin`** ONLY (`mlabs` `$0.00` untouched, `wc-showcase#1` untouched).
  - Post-run live verification: **`ACTIVE_APPS=0`**, **`ACTIVE_CONTAINERS=0`** (`modal --profile ahraz-arifuddin app list` all `stopped`/`tasks=0`; `container list == []`) — Modal slot returned **FREE**.
  - Host & artifact hygiene: `PYCACHE=0`, `WEIGHTS=0`, `WT_GONE=1`, `TMP_DS_CLEAN=1`, `aletheia audit-check` **`PASS`** (`files_scanned=16`, `0` leaks, `0` CRLF, `0` safety/path findings).

---

## 1. Exact Settled Modal Spend (`--profile ahraz-arifuddin` ONLY)

| App ID | Action | Wall Time | Exact Settled Cost (USD) | Final State / Tasks |
| :--- | :--- | :---: | ---: | :---: |
| `ap-3EIJ910RhuWs7J3LheynDC` | CPU Modal->HF `private=True` pin: Candidate B `checkpoint-256` -> `ahrazzle/gemma-4-31b-it-orthtriad-lora` | `21s` | `$0.01607358` | `stopped` / `0` |
| `ap-ZYTnX9K9Et96pHzauCb4EU` | CPU Modal->HF `ft-gemma` dataset pre-check (fail-closed `ERR_INTERNAL_ID_LEAK` caught `96` Lean comment IDs; `0` bytes leaked to HF!) | `22s` | `$0.00030004` | `stopped` / `0` |
| `ap-DNuraP74pak7hsb5R48hr7` | CPU Modal->HF `private=True` pin: `ft-meta` `665`-row dataset -> `ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset` | `27s` | `$0.00052151` | `stopped` / `0` |
| *(Local stdlib + `HfApi`)* | Deterministic Lean-comment scrub (`96` internal IDs -> neutral `Module-S*`/`Study-Q*`/`Archive-*`/`Control-*`/`Reference-*`/`Batch-*`, `eval.jsonl` `0` hits bit-identical) + `stage_dataset_bundle` (`0` leaks, `zero_leakage_verified=True`) -> `ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset` (`private=True`) | `~5s` | `$0.00000000` | N/A |
| **Total Session Modal Spend** | **3 CPU Apps (`0` GPU)** | — | **`$0.01689513`** | **`0` active / `0` containers** |

- **Remaining Modal Balance (`ahraz-arifuddin`):** **`~$204.16`** actual (`~$202.56` conservative).

---

## 2. Live `HfApi` Verification Across All 5 HALO Repositories (`5/5 private=True`, `0` Forbidden Files)

| Type | Repository | Live `private` | Pinned Commit SHA (40-hex) | Key Verified Artifact SHA-256 |
| :---: | :--- | :---: | :--- | :--- |
| `model` | `ahrazzle/gemma-4-31b-it-orthtriad-lora` | **`True`** | **`b03d90552f234f86accce6312cbe6e9c9664ac09`** | `adapter_model.safetensors`: `204b29fe53db95c80777eaa1386f96a993b31acc279afd8aa679b6f6745ffbe1` (`SHA256SUMS`: `0dd8dc2c`, `dir_step=256`, `heldout_eval_attached=True`, `0` training-state files) |
| `model` | `ahrazzle/muse-glimmer-30b-orthtriad-lora` | **`True`** | **`9947666c678610e434f4b4c3a2dba14f1723969a`** | `adapter_model.safetensors`: `72c2029916a4d8740226628f0a94826e6580121881bfaee5dce0d7d420028333` (`0` training-state files) |
| `model` | `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2` | **`True`** | **`6a3f60923c1cad19e23d27ce65b805829c059288`** | Staging `checkpoint-384` kept permanently `private=True` (excluded from submission) |
| `dataset` | `ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset` | **`True`** | **`2c8e8130ea5ea0c508cde8be83b949e5bfce39d7`** | `offline_grpo_train.jsonl` (`355` scrubbed rows): `5270765fba41a114851f618ac878e6fc342f61cececbb43c42dd80b82bfe5e6b`; `offline_grpo_eval.jsonl` (`29` untouched rows): `140a4ce11f8f8dc7a9dbbb1b1618ba16c1c2f984d1007e06d35313b3f9bb1016` (`zero_leakage_verified=True`, `0` leaks) |
| `dataset` | `ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset` | **`True`** | **`f4468b9b2e8454188f6118ad0ccfeb430f773ca4`** | `offline_grpo_train.jsonl` (`665` rows): `a8122cbf65b6f734519dea8e7b5f39ecb5eef98d3ea3dc13355573576808d0c8`; `offline_grpo_eval.jsonl` (`113` rows): `2e99cc6a147d444cf58ce42245f755cb64768156d4c8f8919890e95760b1b21b` (`zero_leakage_verified=True`, `0` leaks) |

---

## 3. Private `ahrazzle/halo-private` Branches Pushed (Public `ahrazzle/halo` UNTOUCHED)

Both branches were built in isolated worktrees directly off `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`), verified for ancestry (`git merge-base --is-ancestor`), `schema: 1` YAML (`0` errors), `0` `pyproject.toml`/`uv.lock` edits, `0` leaks, `0` `pip install`, `4/4` isolated unit tests PASS (`0.001s`), and CLI `--dry-run` PASS, pushed strictly to **`origin` (`ahrazzle/halo-private`)**, and worktrees removed (`WT_GONE=1`):

| Branch (`ahrazzle/halo-private`) | Commit SHA (40-hex) | Files Added/Updated (`0` dep edits) | Verification |
| :--- | :--- | :--- | :--- |
| **`ft-gemma`** | **`244d57c50db8c6af1a61c5ef3e6c4f83b8813c03`** | `7` files (`59,557 B`): `competition/{SUBMISSION.md,submission.yaml}`, `configs/orthtriad_ft_gemma.yaml`, `scripts/data/build_orthtriad_dataset.py`, `scripts/eval/{orthtriad_eval_core.py,run_orthtriad_eval.py}`, `tests/test_orthtriad_eval.py` | `4/4` UTs PASS, `--dry-run` PASS, `0` schema errs, `0` leaks |
| **`ft-meta`** | **`b0dbf9a830a639ec2d747ddf0fe31b2a5bcea820`** | `7` files (`57,971 B`): `competition/{SUBMISSION.md,submission.yaml}`, `configs/orthtriad_ft_meta.yaml`, `scripts/data/export_ft_meta.py`, `scripts/eval/{orthtriad_eval_core.py,run_orthtriad_eval.py}`, `tests/test_orthtriad_eval.py` | `4/4` UTs PASS (incl. `SYM-2P` & multimodal fail-closed), `--dry-run` PASS, `0` schema errs, `0` leaks |

- **Public `ahrazzle/halo` Confirmed Untouched (`gh api repos/ahrazzle/halo/branches`):** ONLY `competition @ 2e91de0e` and `main @ 1b236cec`.

---

## 4. Updated Staged File SHA-256 Digests (`$HOME/Projects/expedition/scratch/halo_submission_stage/`)

- `ft-gemma/SUBMISSION.md`: `6027f0d07baf0fb6e7ec1739c3a8443b800cfe3af918117f22676b490e06cd0d`
- `ft-gemma/submission.yaml`: `7c8aa9e0fd80147f8dba76512622679c2590dbbe2bdfddee02a6a54e0a7606e1`
- `ft-meta/SUBMISSION.md`: `75cf35c0b2c8f764a66fa6bc4b2a1cda76280c277c868a978d48fb2eaeb0086a`
- `ft-meta/submission.yaml`: `52eb3063b06d9d30dee9e3b2de1f3a7ea11afff27183fcd7e19484a1e2803a74`
- `hf_cards/MODEL_CARD_GEMMA4_31B.md`: `a2cda58b690b4afb220a4d37ca83a7e1dcbe74481caaad91648fac33c2309dd0`
- `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md`: `acdd2f5e5ea0e827a8519bf56765073a486528c0b7f4e60ade896ce240ede2f5`
- `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md`: `a1fa0e7707d79bca569777bdd46c2e2b6f374107636dcc4aba7e9948ffc57753`

---

## 5. Remaining Human Pre-Public Cutover Gates (Before `2026-12-10 22:59 UTC`)

1. **PI Terms §5.1(f) Collaborator Hygiene:** Confirm `<= 4` team members on private staging repos (`Foundation-0/wc-opti` currently `12`, `Foundation-0/wc-spec` currently `13` due to `11` `Foundation-0` org members; `ahrazzle/halo` & `ahrazzle/halo-private` already `1` collab `ahrazzle`).
2. **PI 1-Click `halo-competition` GitHub App Verification:** Verify `https://github.com/apps/halo-competition/installations/new/permissions?suggested_target_id=38987266&repository_ids[]=1481755208&repository_ids[]=1481755280` selects ONLY `ahrazzle/halo-private` (`1481755280`) and `ahrazzle/halo` (`1481755208`).
3. **Final Pre-Cutoff Cutover (after PI greenlight):** Populate public writeup URL, X post URLs, trajectories archive, acknowledgment date, optional 3-seed eval (`repeats: 3`), flip the 2 model + 2 dataset HF repos `private=False` (keeping `gemma-4-31b-it-orthtriad-lora-wave2` permanently `private=True`), set `final_review: true`, and push `ft-gemma` & `ft-meta` to public `ahrazzle/halo` before `2026-12-10 22:59 UTC`.
