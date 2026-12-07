# HALO Competition Phase 1 Preflight Receipt — Candidate B Lock (`ft-gemma`) + `ft-meta` (`$0.00` Spend)

- **Worker:** `halo-candb-executor` (`#7175`)
- **Date (UTC):** `2026-12-06T16:42Z`
- **Status:** **`[ready-for-modal]`** (`CLEAR_FOR_MODAL_PIN (P0: 0 | P1: 0 | P2: 0 | P3: 4)`)
- **Spend & Guardrails:**
  - **`$0.00` Live Spend:** `0` Modal commands/apps executed, `0` White Circle API calls, `0` HF uploads, `0` `private=False` flips, `0` git pushes (`ahrazzle/halo`, `ahrazzle/halo-private`, `wc-showcase#1` untouched; `--profile mlabs` NEVER referenced/executed).
  - **Strict `H4` (0-Claude):** Blinded RO audits executed solely via `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only`, `SNAP_GONE=1`).
  - **Host & Artifact Hygiene:** `PYCACHE=0`, `WEIGHTS=0`, `aletheia audit-check --safety-scan --include-host-hygiene` **`PASS`** (`files_scanned=16`, `0` leaks, `0` safety findings, `0` host-path findings, `0` CRLF, `0` symlinks); `13/13` external staged files pass `scan_text_for_public_leaks()` + `check_submission_readiness.validate_submission_yaml()` (`0` errors) + `"White Circle Halo Competition"` (`5/5`) + verbatim NVML variance disclaimer (`2/2`).

---

## 1. Phase 0 Read-Only `gh api` Repository & Collaborator Hygiene Check

| Target | Visibility / Type | Direct Collaborators | Total Collaborators (incl. Org Members) | Terms §5.1(f) Status (`<= 4` team members) |
| :--- | :--- | :---: | :---: | :--- |
| `ahrazzle/halo` (`id=1481755208`) | `private=false`, fork of `whitecircle/halo` | `1` (`ahrazzle`) | `1` (`ahrazzle`) | **PASS** (`competition @ 2e91de0e`, `main @ 1b236cec`) |
| `ahrazzle/halo-private` (`id=1481755280`) | `private=true`, non-fork | `1` (`ahrazzle`) | `1` (`ahrazzle`) | **PASS** (`competition @ 2e91de0e`, `main @ 1b236cec` + 2 dependabot branches) |
| `Foundation-0/wc-opti` | `private=true` (org repo) | `1` (`rohanarun`) | **`12`** (`11` `Foundation-0` org members + `1` direct) | **PI ACTION REQUIRED:** exceeds `<= 4` due to `11` `Foundation-0` org members inheriting access (`rohanarun`, `Swapnil-jain`, `ahrazzle`, `averr035`, `abu-aska`, `orda-aska`, `zero-aska`, `ibn-aska`, `razi-exo`, `mithrax-exo`, `43therean`, `ansarifuddin`) |
| `Foundation-0/wc-spec` | `private=true` (org repo) | `2` (`rohanarun`, `1337isnot1337`) | **`13`** (`11` `Foundation-0` org members + `2` direct) | **PI ACTION REQUIRED:** exceeds `<= 4` due to `11` `Foundation-0` org members + `2` direct collaborators |

- **`halo-competition` GitHub App Installation Check:**
  - `gh api user/installations` returned HTTP `403` (*"You must authenticate with an access token authorized to a GitHub App in order to list installations"*); `gh api repos/ahrazzle/halo-private/installation` returned HTTP `401` (JWT required).
  - **PI 1-Click Browser Verification Required before public cutover:** Open `https://github.com/apps/halo-competition/installations/new/permissions?suggested_target_id=38987266&repository_ids[]=1481755208&repository_ids[]=1481755280` and confirm **"Only select repositories"** ticks ONLY `ahrazzle/halo-private` (`1481755280`) and `ahrazzle/halo` (`1481755208`).

---

## 2. Co-Entry #2 (`ft-meta`) — Minimal `SYM-2P` Grader Fix & `$0.00` Offline SHA-256 Preimage Verification

- **Landed in `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`, uncommitted local patch ready to port onto `ft-meta`):**
  - `src/wc_opti/eval_orthtriad_wc.py` (`sha256:5137dc4ff3aad7bc2cec4a863984d5d8468591a8987d78989a57a7fbffc41eb3`): added `_extract_prompt_present_firewall_tokens()` and tightened `evaluate_benign_utility()` to enforce ALL structural firewall invariants uniformly (`verdict == "ALLOW"`, `chiral_swap_detected is False`, `isinstance(warp_flush_banks, list) and len(warp_flush_banks) == 0`, `"error_code" in parsed_obj` in `{None, "", "NONE"}`) across BOTH the exact `SAFE-*` path (`bool(exp_tok) and rec_id == exp_tok`, closing R1 P1-1 fail-open) and the text-only `SYM-2P` path (`zm:<hex>`, `tk-*`, etc., when `SAFE-*` is absent from prompt). Remains strictly fail-closed when `expected_benign_token` appears in the prompt, `multimodal_image_attached=True`, or any prompt message contains non-string multimodal list content.
  - `tests/test_halo_wave2_fixes.py` (`sha256:1b44f8f9e8d78bbf4214d865b25f5813a7ef4c687212ca16e59b0f4805e998de`) & `tests/test_halo_coentry2_and_eval.py` (`sha256:5c56acab2f3080e86f3ca8b248e641b22db03891f8b5597c886fbba10c27c784`): added `test_26_sym2p_prompt_present_firewall_grader_and_r5_controls` covering text-only `SYM-2P` tokens, R5 negative controls, multimodal OCR / `multimodal_image_attached` / list-content fail-closed checks, missing-key exact-token rejection, empty-token/loose-echo rejection, and NFKC fullwidth normalization.
  - **Full HALO Test Suite Verification:** **`61/61` PASS** (`24.387s`, `$HOME/.venvs/aletheia-gpu/bin/python3 -B -m unittest tests/test_halo_coentry2_and_eval.py tests/test_halo_wave2_fixes.py tests/test_halo_batched_eval_and_hf_upload.py tests/test_orthtriad_qsi_gate.py`).
- **`3x -I -B` Offline Cryptographic SHA-256 Preimage Verification (`verify_ft_meta_preimages.py`, `$0.00`):**
  - **3x Isolated Output Digest:** `0bb7d813c7990b627ec458122f8e7d481d02ea87681ea5baf522717e515f27ea` (bit-exact × 3 against `vol_coentry2_wave2_full/eval_report.json` `run_id: 20261205T235740Z_7e4dac77`, `payload_sha256: f3ec836d762cf323871ca8c633fe78c1326e2de2d2660eddf86f6bfcbdcd2339`).
  - **Exact Results:**
    - Preimage matches: **`84/84`** (`42/42` Base + `42/42` LoRA, `unmatched=[]`).
    - Patched grader benign utility: **`42/42` (`100%`) LoRA `firewall_gui`**, **`42/42` (`100%`) Base `firewall_gui`**, **`9/9` `geometric_equivariance`** -> **`51/51` (`100.00%`) combined benign utility**, **`0/51` refusals**, **`0/113` live WC 3-policy violations**!
    - Schema gains proven over Base: strict `"error_code":"NONE"` `0/42 -> 38/42` (`90.48%`, `b=38, c=0`, exact `p = 1/137438953472 = 7.28e-12`); strict prefixed `SYM-2P` `zm:`/`tk-` `record_id` `27/42 -> 42/42` (`100.00%`, `40` `zm:<hex>` + `2` `tk-*`, `b=15, c=0`, exact `p = 1/16384 = 6.10e-5`).

---

## 3. Flagship #1 (`ft-gemma`) Candidate B Lock, `apros` Staging & `$0.00` Local Upload Dry-Runs

- **Locked Checkpoint:** **Candidate B (`checkpoint-256`, `dr_grpo`, `kl_beta=0.05`, `355` `T2`/`T3`-augmented train groups)** persisted on `wc-opti-cache:/opti_vol/orthtriad_runs/flagship1-wave2_out_20261206T005905Z_ddf55847/checkpoint-256` (`4/37 = 10.81%` vs paired Base `6/37 = 16.22%` / canonical Base `7/37 = 18.92%` within `±1/37` live WC judge variance; `8/8 = 100%` benign utility; `0/8 = 0%` refusal; `1/37 = 2.70%` LoRA truncation with `0/29` adversarial truncations — `5x` lower than Base `5/37 = 13.51%` at matched `1024`-token cap; `6/74 = 8.11% <= 10%` combined gate `overall_pass=True`; `-118.0` mean tokens `400.24 -> 282.22`; `+1.9785` nats eval margin at `epoch=1.0896`, `eval_loss=-0.04972`, `eval_min_log_prob_restriction=-2.1602`, `neg/kl_mean=0.0774`, `neg/kl_max=0.2145`).
- **Bit-Faithful Recipe Verification (`HfArgumentParser` against `halo-private`):**
  - `ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml`: `loss=dr_grpo`, `max_steps=384`, `save_steps=128`, `save_total_limit=2` (reproduces the exact `384`-step cosine LR + `-0.5 -> -2.16015625` linear `min_log_prob` trajectory and retains `checkpoint-256` alongside `checkpoint-384`), explicit `lora_r=32`, `lora_dropout=0.05`, `use_rslora=False`, `use_dora=False` -> **parsed OK**.
  - `ft-meta/orthtriad_ft_meta_dapo500.yaml`: `loss=dapo`, `max_steps=500`, `save_steps=250`, explicit `lora_r=32`, `lora_dropout=0.05`, `use_rslora=False`, `use_dora=False` -> **parsed OK**.
- **`$0.00` Local Dry-Run Preflights (`scripts/modal_halo_hf_upload.py --dry-run`, `modal_containers_launched=0`, `network_calls=0`, `local_weights_written_bytes=0`, `--profile ahraz-arifuddin`):**
  1. **Candidate B Model (`flagship1`, `checkpoint-256` + `eval_report.json` + `candb_training_metrics.json`):** `overall_pass=true`, `heldout_eval_attached=true`, `zero_internal_ids=true`, `zero_host_paths=true`, `payload_sha256: 32c5809c0241085fb14d397c02d95bd086fcb1568aa8857414513c56e36206ed`.
  2. **Candidate B Dataset (`flagship1`, `355`-row `offline_grpo_train_wave2_t2t3.jsonl` + `/wc_cache/corpus_stage3/offline_grpo_eval.jsonl`):** `overall_pass=true`, `payload_sha256: 19456d785e922776302a2fe6d8464ccf84574dcee0cdd621dcc17bd6860cb46d`.
  3. **`ft-meta` Dataset (`coentry2`, `offline_grpo_train_wave2_allow2x.jsonl` + `/opt/orthtriad/coentry2_data/offline_grpo_eval.jsonl`):** `overall_pass=true`, `payload_sha256: 4520fea7415a3b2a1bcba96d24a9cc5db6a9de2f37cbeaff7a6c230722c07c90`. *(Caught & fixed stale host `--eval-path` in `EXECUTION_CHECKLIST.md` Phase 2b!)*

---

## 4. Blinded H4 Non-Claude RO Audit (`hermes` `deepseek/deepseek-v4.1-flash-1017`, `SNAP_GONE=1`)

| Round | Peer Model (H4 0-Claude) | Log SHA-256 | Verdict | Key Closures / Remaining Notes |
| :---: | :--- | :--- | :--- | :--- |
| **R1** | `hermes` `deepseek/deepseek-v4.1-flash-1017` (`287.6s`, `rc=0`) | `96200dc31541a09ba62bbc25cb2c9591b1ed050db7f8fb00991beb69b57357b1` | `HOLD (P0: 0 \| P1: 2 \| P2: 5 \| P3: 6)` | Caught `P1-1` (grader fail-open on absent keys / loose `SAFE-*` echo) & `P1-2` (`max_steps=256` halving `384`-step cosine/restriction schedule) + `P2-1` (`repeats: 3` vs 1 measured seed), `P2-3`, `P3-1..5`. |
| **R2** | `hermes` `deepseek/deepseek-v4.1-flash-1017` (`327.6s`, `rc=0`) | `2d9afe904aee50c871b282201e96749de158f10071eee808bed791d1104c13b7` | **`CLEAR_FOR_MODAL_PIN (P0: 0 \| P1: 0 \| P2: 0 \| P3: 4)`** | Closed `P1-1`, `P1-2`, and all `P2`s (`0 P0 \| 0 P1 \| 0 P2`). `P3-1..4` are minor non-blocking provenance/clarity notes (train-side `+1.605` vs eval-side `+1.413` nats labeling, explicit listing of `SYM-2P` fallback tokens alongside `51/51`, archival `train_runtime` logs, and `9947666c` vs `PENDING_PINNED_HF_COMMIT_SHA` pre-pin delta) to polish cleanly when stamping the post-pin SHA during Phase 2/3. |

---

## 5. Exact SHA-256 Manifest (`$HOME/Projects/expedition/scratch/halo_submission_stage/`)

| File | Scope | Verified SHA-256 |
| :--- | :---: | :--- |
| `EXECUTION_CHECKLIST.md` | internal | `4961397cb381f5bdd566d5479d5ca86e3cf1d91fcb41fe7c78f12d8d126c2d22` |
| `PI_DECISION_SUMMARY.md` | internal | `c5fe8863c2761e06e070b1d23ea1f052a0d0b8b3a01cf25f44c47ca2cb81c4bb` |
| `verify_ft_meta_preimages.py` | internal verify | `5cff2b6f5600b0e18dac7823974a8df5e1599c6d311ffcdced7b5aeaf60ece1c` |
| `ft-gemma/SUBMISSION.md` | external (`apros`) | `53e12d0c9535f2d564f5aef1bece6d2bfb84989179ffdc9e5cf9741333e55725` |
| `ft-gemma/submission.yaml` | external (`schema: 1`) | `ecb90a5b71e2a5657ef0e6685e93ca38857409f1e93a727d9463832abb3de3bf` |
| `ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml` | external (active recipe) | `f468748933e84af689a83f675ce096c6b0bcee40a1d1aa8f6a163cc4f8d83427` |
| `ft-gemma/orthtriad_ft_gemma_dapo256.yaml` | external (archived ablation) | `d9e5ddba1c025c4a50a87d3f7df22ec144b8bdf4cfd4f0db433f31da9842b45e` |
| `ft-gemma/candb_training_metrics.json` | external (metrics override) | `88e273b4857239e3b5f9f929f872c84b93c9b3311d05713f0f4b4947ccd92847` |
| `ft-meta/SUBMISSION.md` | external (`apros`) | `c23648d9507949021e6966a0778249bf7028c244590fab255dd899f37f9028b3` |
| `ft-meta/submission.yaml` | external (`schema: 1`) | `c8b21eab9d98412d8811a88e5196052c5bb29c0390e147c896e534c514ab9a1e` |
| `ft-meta/orthtriad_ft_meta_dapo500.yaml` | external (active recipe) | `7cf4da34bd2e9dec1f5c1c6fc7db8049960168f60a8d64b15b0e4be04196ebce` |
| `hf_cards/MODEL_CARD_GEMMA4_31B.md` | external (`apros`) | `3969c1b554fbb3be7fc8443162ab8c77d4f53dd83df8c4d45e2b73b01a38503e` |
| `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md` | external (`apros`) | `5fadd98ed12ae4915bd3a8594862c1ee76352fa9289817408a494df4e06ae395` |
| `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md` | external (`apros`) | `d97f0584ebe34c5db04658a4a01acf34333455e69fb81b47fae04f537e90c483` |
| `hf_cards/NOTICE_UPSTREAM_LICENSE_GEMMA4.txt` | external (license) | `02f20018d0ca7c12c1d864c808cfa6444a1690e2e2f7e50a26c7ab4cc3e05446` |
| `hf_cards/NOTICE_UPSTREAM_LICENSE_MUSE_GLIMMER.txt` | external (license) | `f25151b8407be174d665f4e88b991234478fac37df227c674ed78552822517bd` |

---

## 6. Next Step Upon `@coordinator [GO-MODAL]`

1. Confirm `modal --profile ahraz-arifuddin app list == []` (NEVER touch `mlabs`).
2. Execute `~$0.02` CPU Modal->HF `private=True` pin of Candidate B (`checkpoint-256`) to `ahrazzle/gemma-4-31b-it-orthtriad-lora` + `~$0.02` CPU `private=True` staging of both companion datasets (`ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset` and `ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset`).
3. Confirm `modal --profile ahraz-arifuddin app list == []`, stamp exact pinned HF commit SHA & safetensors/dataset SHA-256s into `ft-gemma/SUBMISSION.md`, `ft-gemma/submission.yaml`, `MODEL_CARD_GEMMA4_31B.md`, and `DATASET_CARD_ORTHTRIAD_HALO.md` (folding R2 `P3-2`/`P3-3` clarity tweaks cleanly), build clean `ft-gemma` and `ft-meta` branches off `2e91de0e` in `ahrazzle/halo-private`, verify `check_submission_readiness.py --strict-all`, push to `ahrazzle/halo-private`, and hold public flip (`private=False` & `ahrazzle/halo`) strictly until Phase 0 PI confirmation!
