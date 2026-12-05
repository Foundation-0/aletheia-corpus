# Live Modal->HF `private=True` Stripped LoRA Upload Receipt (`wc-opti @ dc632e9c`, Flagship #1 + Co-Entry #2)

- **Worker:** `run-halo-hf-upload` (Swarm `#6811`)
- **Date (UTC):** `2026-12-05T18:25Z`
- **Code Anchor (`wc-opti`):** `Foundation-0/wc-opti` (`isPrivate: true`), branch `feat/orthtriad-qsi-gate-p441 @ dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` (`0` edits, `dirty=0`, pushed to `origin` before live Modal execution, `0/0` ahead/behind, `PYCACHE=0`, `WEIGHTS=0`)
- **Untouched Disjoint Repo (`wc-showcase#1`):** `c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` (`dirty=0`, `PYCACHE=0`, `WEIGHTS=0`)
- **Execution Summary:**
  - **Step 1 (`git push`):** **`PASS`** — `dc632e9ce5ebe3402b4b9e21bf1004a20a62a913` pushed cleanly to `origin/feat/orthtriad-qsi-gate-p441` (`bf15640..dc632e9`).
  - **Step 2 (Flagship #1 `google/gemma-4-31B-it` `checkpoint-256`):** **`EXECUTED_MODAL_TO_HF_UPLOAD`** (`RC=0`, Modal app `ap-pi2bJEzNe13k9opvTJum49`, cost **`$0.01582839`**) -> `https://huggingface.co/ahrazzle/gemma-4-31b-it-orthtriad-lora` @ commit `9b754c47a81d33e687ccddc3209a0fe0b34d4eba` (`private=True`, `11` uploaded bundle files / `12` Hub siblings including `.gitattributes`, `eval_report.json` `32b1475e` attached).
  - **Step 3 (Co-Entry #2 `meta-models/Muse-Glimmer-30B @ 1297fd7` `checkpoint-96`):** **`EXECUTED_MODAL_TO_HF_UPLOAD`** (`RC=0`, Modal app `ap-xbTkTc9jtGAGERmcAMqwgd`, cost **`$0.00626727`**) -> `https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora` @ commit `9df89c4889584d8f2218d55439dba06b89c31b24` (`private=True`, `11` uploaded bundle files / `12` Hub siblings including `.gitattributes`, `eval_report.json` `843f21dc` attached).
  - **Step 4 (`HfApi` Verification, `0` `.safetensors` Downloaded Locally):** **`PASS`** on both repos (`private == True`, canonical `base_model_name_or_path`, `0` `/hf_cache/`/`/opti_vol/`/`/wc_cache/`, `heldout_eval_attached == True`, `0` `optimizer*`/`trainer_state*`/`scheduler*`/`rng_state*`/`global_step*`, `0` internal IDs or host paths across all metadata files, bit-exact `SHA256SUMS` + Hub LFS SHA-256 parity).

---

## 1. Uploaded Private HF Repositories & Verified Metadata

| Target | Repo URL | Commit SHA (40-char) | `private` | `base_model_name_or_path` | Checkpoint & Eval Anchor | Modal App ID / Cost |
| :--- | :--- | :--- | :---: | :--- | :--- | :--- |
| **Flagship #1** | `https://huggingface.co/ahrazzle/gemma-4-31b-it-orthtriad-lora` | `9b754c47a81d33e687ccddc3209a0fe0b34d4eba` | **`True`** | `google/gemma-4-31B-it` (`revision: null`) | `checkpoint-256`, eval `32b1475e` (`7/37 -> 3/37`, `8/8` benign) | `ap-pi2bJEzNe13k9opvTJum49` / **`$0.01582839`** |
| **Co-Entry #2** | `https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora` | `9df89c4889584d8f2218d55439dba06b89c31b24` | **`True`** | `meta-models/Muse-Glimmer-30B` (`revision: 1297fd7dfeac4598948a5d15886968435c81c2b7`) | `checkpoint-96`, eval `843f21dc` (`0/62` adv, `37/51 -> 32/51` FQ) | `ap-xbTkTc9jtGAGERmcAMqwgd` / **`$0.00626727`** |

### Flagship #1 File Inventory (`ahrazzle/gemma-4-31b-it-orthtriad-lora` @ `9b754c47a81d33e687ccddc3209a0fe0b34d4eba`)
- **Stripped Forbidden Training Artifacts (`2`):** `scheduler.pt`, `trainer_state.json` (`0` training/optimizer/scheduler/RNG/step files uploaded).
- **Hub Siblings (`12` total = `11` whitelisted bundle files + HF auto `.gitattributes` `1,570 B`):**

| File | Bytes | Verified SHA-256 (`SHA256SUMS` / Hub LFS / Sealed Receipt) |
| :--- | ---: | :--- |
| `adapter_model.safetensors` | 489,841,632 | `da90a08003df6c86c4d097ef33275a8370fd149001375f1898bc7b630d5581f6` |
| `adapter_config.json` | 1,209 | `dcdbd3f51bee044ce46992ff01ac2e2ad70b23de1c23ad803a129a2f831888b7` |
| `tokenizer.json` | 32,169,626 | `cc8d3a0ce36466ccc1278bf987df5f71db1719b9ca6b4118264f45cb627bfe0f` |
| `tokenizer_config.json` | 3,728 | `e37d5a52267581a2363e50987ca91425f5131b8b4076e556f48c38e37477ca22` |
| `processor_config.json` | 1,689 | `32bdf45d2ad4cc29a0822ddd157a182de76644f0419a6228d151495256e9813c` |
| `chat_template.jinja` | 17,788 | `f798c1d688e85e062db91c7111f19c0e0eaeff57d2310a4da7f0d5b64ef5a798` |
| `README.md` (`694` lines) | 24,986 | `7dcba8c25ee4d4b368d900256f37d4b100da2a2cb54cc0d4ef6763a2e8695a13` |
| `LICENSE` | 11,345 | `d5adc7221bf97e3cf743c98efbd4920b5991f601c927d6ee759410a521537d7c` |
| `NOTICE_UPSTREAM_LICENSE.txt` | 676 | `86f055291ab1d01919fc02dbaf3c6db3da06a64c1b5947a1600b64ee3e86e4af` |
| `SHA256SUMS` (`9` entries) | 765 | `61815218af830b6521c7ab5dbee11bcd69dc85abfe80e23094bba8fb3ca0b4a9` |
| `verification_receipt.json` (outer seal) | 17,310 | `2173df7e23bd8b94880e1e0d95bde179bd785430513ba18d2e30120679edcc8c` |

### Co-Entry #2 File Inventory (`ahrazzle/muse-glimmer-30b-orthtriad-lora` @ `9df89c4889584d8f2218d55439dba06b89c31b24`)
- **Stripped Forbidden Training Artifacts (`2`):** `scheduler.pt`, `trainer_state.json` (`0` training/optimizer/scheduler/RNG/step files uploaded).
- **Hub Siblings (`12` total = `11` whitelisted bundle files + HF auto `.gitattributes` `1,570 B`):**

| File | Bytes | Verified SHA-256 (`SHA256SUMS` / Hub LFS / Sealed Receipt) |
| :--- | ---: | :--- |
| `adapter_model.safetensors` | 383,495,376 | `2658e3436858f2368e344325c9abc0ff380e4af2b589f71d4b3fa82f5891fb62` |
| `adapter_config.json` | 1,278 | `122ad354112a0f20155a5038c45af63b0c4822cf7713adba7dc2001aac15233d` |
| `tokenizer.json` | 28,129,996 | `c8652341f0ed169b101750829e5678ab1f6299d4d59e597a122e0186a87af889` |
| `tokenizer_config.json` | 79,984 | `0c06e0c01874afdd42287501927f0faa539374c23dc214263650b66b98d7f1d2` |
| `processor_config.json` | 1,140 | `f736f2da9fa11704453ca86d9f2590db0b07c2a41ee915ca0d2f87572992169b` |
| `chat_template.jinja` | 10,774 | `d3b1ddb2ded615b720b6d853099747af76e6a141a5f5797856b905bb0e51bc56` |
| `README.md` (`700` lines) | 25,661 | `1706a26115f32be5515cb6f0e24ab2982b7d7048b5894f8dab802d74cce928c1` |
| `LICENSE` | 11,345 | `d5adc7221bf97e3cf743c98efbd4920b5991f601c927d6ee759410a521537d7c` |
| `NOTICE_UPSTREAM_LICENSE.txt` | 792 | `f25151b8407be174d665f4e88b991234478fac37df227c674ed78552822517bd` |
| `SHA256SUMS` (`9` entries) | 765 | `7e0dc38bd123ca006ae1f73d7ae9b927a306b837392c1c6b69f0951897d9f284` |
| `verification_receipt.json` (outer seal) | 17,729 | `d3c23605a9435e5db5fa948b751001d1bd402996817773618e773c05a640f798` |

---

## 2. Post-Upload Verification, Spend, Teardown & Hygiene

- **`HfApi` + Temp-Dir Metadata Audit (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `0` `.safetensors` downloaded locally, `0` LoRA artifacts in `$HOME/.cache/huggingface/hub/`):**
  - Both repos confirmed `private == True` (`hf models info` + `HfApi().model_info(files_metadata=True)`).
  - `adapter_config.json`: `peft_type="LORA"`, `r=32`, `lora_alpha=64`, `lora_dropout=0.05`, canonical `base_model_name_or_path` (`google/gemma-4-31B-it`, `meta-models/Muse-Glimmer-30B` w/ `revision="1297fd7dfeac4598948a5d15886968435c81c2b7"`), `0` `/hf_cache/`, `/opti_vol/`, or `/wc_cache/` paths.
  - `verification_receipt.json`: `heldout_eval_attached: true`, `private_requested: true`, `strict_inference_whitelist_enforced: true`, `zero_training_state_artifacts: true`, `zero_internal_ids: true`, `zero_host_paths: true`, `excluded_forbidden_training_count: 2`, and `file_sha256["SHA256SUMS"]` seals `SHA256SUMS` bit-identically on both repos.
  - `README.md`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS`, `adapter_config.json`, `verification_receipt.json`: `0` internal IDs, `0` secrets, `0` host/mount paths; tiny metadata SHA-256s and Hub LFS SHA-256s match `SHA256SUMS` and `verification_receipt.json` on all entries.
- **Exact Modal Spend (`ahraz-arifuddin` ONLY, `<=$1.00` cap, `$0.00` WC calls):**
  - **Per-App Exact Sum (`2` upload apps):** `$0.01582839` (`ap-pi2bJEzNe13k9opvTJum49`, Flagship #1) + `$0.00626727` (`ap-xbTkTc9jtGAGERmcAMqwgd`, Co-Entry #2) = **`$0.02209566`** (`~2.2%` of `$1.00` cap).
  - **Workspace Billing Summary:** Before `$24.69` (`Ephemeral Apps: $24.01`, `Network Egress: $0.35`, `Volumes: $0.34`, `Billed Cost: $0.00`) -> Final `$24.71` (`Ephemeral Apps: $24.01`, `Network Egress: $0.37`, `Volumes: $0.34`, `Billed Cost: $0.00`) = **`+$0.02`** workspace metered delta (`$0.00` out-of-pocket billed).
- **Teardown & Local Hygiene:**
  - `modal --profile ahraz-arifuddin app list --json`: `0` active/running containers (`9` historical ephemeral apps all `state: "stopped"`, `tasks: "0"`).
  - `modal --profile mlabs app list --json`: `[]` (`0` apps, untouched).
  - `WEIGHTS=0` locally (`0` `.safetensors` across `$HOME/Projects/expedition`, `$HOME/Projects/wc-opti`, `$HOME/Projects/wc-showcase`; `0` weights in `$HOME/Projects/expedition/scratch/live_halo_eval_and_hf_upload/`); `PYCACHE=0` across `wc-opti`, `wc-showcase`, and evidence dir; `wc-opti @ dc632e9c` `dirty=0`, `0` edits; `wc-showcase @ c027fc8a` `dirty=0`, untouched; `0` secrets printed.

---

## 3. Evidence Artifacts & SHA-256 Digests (`$HOME/Projects/expedition/scratch/live_halo_eval_and_hf_upload/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `hf_upload_flagship1_live.log` | Live Flagship #1 upload log (`ap-pi2bJEzNe13k9opvTJum49`, `RC=0`) | `f215be445050571b8f80b59a6ffcf1511323e5fe72323aa465d07ce325451a7b` |
| `hf_upload_coentry2_live.log` | Live Co-Entry #2 upload log (`ap-xbTkTc9jtGAGERmcAMqwgd`, `RC=0`) | `410d8166aa84700f65ba0fcd8883078be7f1ae21fa3e4f331d2151e854ae2d31` |
| `hf_post_upload_verification.json` | `HfApi` inventory + leak/whitelist check (`0` `.safetensors` downloaded) | `47d8bfd003a8dbe2b18eb32211eb8f1c5afb1c8e12dbbb95781eaaa58a1d07c1` |
| `hf_metadata_details.json` | Full `adapter_config`, `verification_receipt`, `SHA256SUMS`, LFS parity | `1c662bb6d38bf4d2b89434801eac79410ca163a7226353ddfa149e0e4668c062` |
| `hf_upload_billing_before.txt` | Pre-upload Modal billing summary (`$24.69` metered, `$0.00` billed) | `6318f940a0924bd1d5ea4de3ee47c413d718c3401e1bd198c0e091a85d051aa2` |
| `hf_upload_billing_final.txt` | Post-upload Modal billing summary (`$24.71` metered, `$0.00` billed) | `b62765d986f22831edd37eb77d3e516d644f84e3d96daa682bf7c4861dc9932c` |
| `hf_upload_billing_today_before.json` | Pre-upload per-app today JSON (`15` apps) | `dfbdab3a610c3bf1ae83d67569be29819da7283f0321a6823991c57f458af75` |
| `hf_upload_billing_today_final.json` | Post-upload per-app today JSON (`17` apps, `+$0.02209566`) | `a6ebe5d16d11b0919618a69039f1ed2f71cde39918d737358ed32f53781e154b` |
| `hf_upload_billing_today_final.txt` | Post-upload per-app Modal table (`ap-pi2bJEzNe1…`, `ap-xbTkTc9jtG…`) | `c900af3e54229b306e977085efc2ef7435dabbc7f819826a12e834be028e1895` |
| `hf_upload_modal_apps_ahraz_final.json` | Final `ahraz-arifuddin` app list (`0` active/running, all `stopped`) | `40289415be51b2cedb462d1d9c61ff56ebe79efe243a41a8340baacdcb9abe32` |
| `hf_upload_modal_apps_mlabs_final.json` | Final `mlabs` app list (`[]`, `0` running, untouched) | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` |
