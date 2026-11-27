# Post-Reboot Data-Loss & Corruption Integrity Audit (`2026-11-27`)

- **Auditor:** `@reboot-auditor` (`gemini-4-hydrogen-xhigh`, `CUDA_VISIBLE_DEVICES=""`, strictly read-only inspection)
- **Audit Timestamp (UTC / CST):** `2026-11-27T11:13:00Z` (`2026-11-27 05:13 CST`)
- **Host / Boot Context:**
  - `last -x` & `journalctl -b -1` show an OOM kill event at `2026-11-27 04:57:34 CST` where `systemd-oomd` killed `211` processes in `app-Hyprland-xdg\x2dterminal\x2dexec-1a7fe9ec.scope` (`22.2G` current / `27.7G` peak RAM, `44.9G` swap peak, `50.56% > 50.00%` memory pressure), followed by a clean systemd reboot (`omarchy-system reboot --execute` at `05:01:11 CST`, clean unmount of `/home` and `/boot` at `05:01:13 CST`, and boot at `05:01 CST`).
  - GPU at audit time (`nvidia-smi`): `NVIDIA GeForce RTX 3080 Laptop GPU`, `1 MiB / 8192 MiB` used, `0 %` util, `54 C`, `0` running GPU processes.
- **Overall Verdict:** **`CORRUPTION_STATUS = CLEAN`**
  - **Zero** truncated files, **zero** JSON/AST/SQLite corruption, **zero** damaged model weights or HF cache `.incomplete` blobs, **zero** accidental HF uploads, **zero** `/dev/shm` or `/tmp` crash residue, and **zero** crash-induced Git object corruption.
  - **Non-corruption in-flight work items / pre-existing hygiene notes** are explicitly itemized below so `@cartographer-p76`, `@s175f-qwen-finale`, `@s182b-gemma4-deep-opt`, and `@s182c-siliqwen-opt` can resume cleanly without re-doing completed work.

---

## 1. Shared Cartography & SQLite Integrity (`cartographer-p76`)

All shared cartography files and `verification/AUDIT_LOG.md` are **valid, non-empty, LF-only, ending cleanly in newline, and schema-intact**.

### 1.1 SQLite (`$HOME/Projects/expedition/cartography/epistemic_rag.sqlite`)
- **Mtime / Size / SHA-256:** `2026-11-27 04:55:19 CST` · `6,369,280 B` · `09b60e88a03aa9ae5b92b0d4fd1cdc4b2de29211c9bb62dfb2d99469a90034d3`
- **WAL / Journal / Lock Hygiene:** **0** `.wal`, `-wal`, `-shm`, `.journal`, `-journal`, or `.tmp*` files. Three `0`-byte `flock` anchor files (`.epistemic_web_index.lock`, `.epistemic_rag_sqlite.lock`, `.value_capture_ledger.lock`, Nov 26) have **0** active locks (`lslocks` clean).
- **`sqlite3 -readonly ... "PRAGMA integrity_check;"`:** **`ok`** (`PRAGMA quick_check;` -> **`ok`**; `PRAGMA journal_mode;` -> `delete`).
- **Table Counts & Meta (`mode=ro`):**
  - `nodes`: `952` · `edges`: `13,890` · `dense_embeddings`: `952` (`384`-d `multilingual-e5-small`) · `fts_chunks`: `952` · `meta`: `6` (`schema_version=aletheia.epistemic_rag_graph.v1`, `built_utc=2026-11-27T10:54:46Z`, `graph_sha256=4a2e78830fe2682685d2ed1e2f87a02f0788b35995cdcd5e4196ab94b14ff5db`, `source_index_sha256=09a32bf9d44ea41d82b0de0d8cd90af6d1679cb3779a9b57a753b5f39e51fec0`).
- **Tool Verification (`python3 -I -B tools/epistemic_rag_graph.py --verify --json`):** **`verified: true`**.

### 1.2 Cartography JSON, Markdown, & Verifier Checks

| Artifact | Mtime (CST) | Bytes | SHA-256 | Parse / Verifier Result |
|---|---|---:|---|---|
| `cartography/VALUE_CAPTURE_LEDGER.json` | `04:53:39` | `336,798` | `3470e0cdc649efd3a1fb912d78d9fbfa20a981bfa2ea85c67000fde662e4316e` | **JSON OK** (`aletheia.value_capture.v1.2.45`, `v1.2.70`, `updated_utc=2026-11-27T10:53:39Z`, `204` tracks, `306` publish_repos, `26` hf_artifacts, `210` queue_items). `aletheia_value_capture_audit.py --check-live-gh --json`: **`PASS` (`total_violations=0`)**. |
| `cartography/UNLOCK_TREE.json` | `04:55:23` | `1,936,186` | `8b926e1a18c68bfb17f6095fd4f2d8f86e15c47672abac44262e5c3a037b8e2a` | **JSON OK** (`aletheia.sop22.forward_unlock_tree.v1`, `det=451a8366...`, `1,017` cards, `15` seeds, `110` depth-1, `425` depth-2 = `535` paths). `forward_unlock_explorer.py --self-test --json`: **`passed: true`** (`13` R5 killed). |
| `cartography/EPISTEMIC_WEB_INDEX.json` | `04:54:45` | `2,995,899` | `e021db9af1d402c01fd317c14a9c002fbfd6dc32bdc8c73bb12c4a7b9872b21b` | **JSON OK** (`aletheia.hyperspheric_epistemic_web_index.v1`, `built_utc=2026-11-27T10:54:45Z`, `899` nodes, `index_sha256=09a32bf9...`, `99,030` cross-org, `42,220` SOP-16). `epistemic_web_indexer.py --verify --json`: **`verified: true`**. |
| `cartography/kaizen_watermark.json` | `04:25:21` | `4,512` | `e632c6d57f43ebf62b725693653f43f26ce8b6cb8f1415fd0480df6a21a49c55` | **JSON OK** (`aletheia.kaizen_watermark.v1`, `scan_count=8`, `board_seq=4509`, `transcript_line=25361`, `28` `audit_files`). |
| `cartography/EXPERIMENTATION_QUEUE.md` | `04:57:24` | `205,777` | `e09109edf658337c89c1ad185d681523451520374069c5baf1c832617a0bdb1d` | **MD OK** (`214` lines, LF-only, ends with newline + full `EXP-Q78b` row). |
| `cartography/frontier_portals.md` | `04:57:28` | `986,407` | `9213cd5dfb89309a47f4bb12c3fa8fa87d991026c1adc13484628ac04e4acbbf` | **MD OK** (`3,501` lines, LF-only, ends cleanly after `Pass 76` `Portal 224` Web/RAG/Unlock sync). |
| `verification/AUDIT_LOG.md` | `04:51:24` | `2,492,158` | `7d69d8959573173641f21626ca9d8221408b14c7d99fe4a923ac4209d2c4b339` | **MD OK** (`7,551` lines, LF-only, ends cleanly after Pass 76 `PI SOP-12 Roadmap Lock`). |
| `cartography/UNIFIED_OPERATOR_ATLAS.md` | `03:55:59` | `468,150` | `6e6f6798df4f94d9d1b785d7ded7309687aa14c6cf71283f83f42daeeb5b211f` | **MD OK** (`1,161` lines, LF-only; `verify_unified_atlas.py --check` `valid: true`), **pre-Pass-76** (ends at `§6.78 Pass 75`). |

- **Legacy lint note (`aletheia audit-check cartography/ --safety-scan`):** `0` syntax errors, `0` JSON errors, `0` CRLF, `0` bare asserts, `0` safety findings (`2` large index/db files skipped over size limit); `32` pre-existing `unix_home_path` occurrences in Nov-20 legacy files (`entry_points.json`, early lines of `frontier_portals.md`, `session1_instrument_map.md`, `session2_verification_map.md`).
- **Exact Resume State (`@cartographer-p76`):** `cartographer-p76` was OOM-killed at `04:57:34 CST` just 6 s after flushing `frontier_portals.md` (`04:57:28`). Already completed & verified: `VALUE_CAPTURE_LEDGER.json`, `EPISTEMIC_WEB_INDEX.{json,md}`, `epistemic_rag.sqlite`, `UNLOCK_TREE.json`, `UNLOCK_FRONTIER.md`, `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `frontier_portals.md`. **Remaining delta to close Pass 76:** (1) add `§6.79 Continual Hyperspheric Fold Pass 76` to `cartography/UNIFIED_OPERATOR_ATLAS.md` + update `cartography/SHARED_WORKSPACE.md` pinboard (`Pass 75` -> `Pass 76`), (2) amend `track-s168-aletheia-velocity-engine` / `aletheia-s168-velocity-engine` notes in `VALUE_CAPTURE_LEDGER.json` for `#4522` (`15/15 CI GREEN` + `#110#issuecomment-7216459163`, which landed at `04:55:11`/`04:55:40` after `VCL` was written at `04:53:39`), (3) re-run `verify_unified_atlas.py` / `CS-25`, and post `[done]`.

---

## 2. Active In-Flight Tracks & Staging Artifacts

### 2.1 `Track S175f` — `$HOME/Projects/expedition/track-s175f-qwen-finale-hf/`
*(Note: directory name is `track-s175f-qwen-finale-hf/`, not `track-s175f-qwen-finale/`.)*
- **Files on Disk (all LF-only, `0` bare asserts, `0` weights, `0` `__pycache__`):**
  - `test_s175f_stage1.py` (`04:31:21`, `7,773 B`, SHA-256 `779ed248a1353dd120f509234dbdcbb30094bb92ee4ff196b8dcc95c96f627a8`) — AST OK
  - `PREREG_W22_QWEN_FINALE.json` (`04:51:29`, `8,237 B`, SHA-256 `ee6f4806fc2f051fec7a5ff586304422070a12ec6ec1fcff12c224d593e16787`) — JSON OK
  - `s175f_qwen_finale.py` (`04:52:22`, `138,398 B`, `3,108` lines, SHA-256 `16294ac7ccd53cb2518a11897c7a08d50aecbda2ba2b59a7a8e140af09938377`) — AST OK
- **Checks Verified (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
  - `$HOME/.venvs/aletheia-gpu/bin/python -I -B test_s175f_stage1.py`: **`5/5 OK`** (`3x -I` `--cpu-selftest` bit-identical `PASS`). *(Bare `/usr/bin/python3` lacks `pyarrow`, failing only that import.)*
  - `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors`: **`PASS`** (`3` files, `0` findings).
- **Staging & Public HF Check:**
  - **No** `STAGE1_VERDICT.json`, **no** `STAGE1_REPORT.md`, **no** `verification/reports/AUDIT-S175F*`, **no** `$HOME/hf-releases/staging-s175f*`, and **no** `$HOME/hf-releases/Qwen2.5-1.5B-Siliquant-A16-Wave22-Finale/`.
  - Live read-only check on `huggingface.co/api/models?author=ahrazzle`: `16` public repos present; `ahrazzle/Qwen2.5-1.5B-Siliquant-A16-Wave22-Finale` and `ahrazzle/SiliQwen-1.0` both absent (`HTTP 401`). **Zero accidental HF upload occurred.**
- **Exact Resume State:** Phase 1 CPU code + PREREG + `5/5` CPU selftest/R5 suite **COMPLETE**; halted cleanly **before** Phase 2 GPU execution (`--torch-selftest` -> `--run-live-gpu`). Must run Phase 2 -> local staging -> Phase 3 non-Claude audit (`muse` + `vibe`) while honoring `#4511`/`#4518` **HF upload HOLD** (`upload_authorized=false`).

### 2.2 `Track S182b` — `$HOME/Projects/expedition/track-s182b-gemma4-deep-opt/`
- **Files on Disk (all LF-only, `0` bare asserts, `0` weights, `0` `__pycache__`):**
  - `test_s182b_stage1.py` (`04:42:23`, `10,492 B`, SHA-256 `ab741a58e15286335b907fe925d3d78b6d686e51370a630f55178ebe15742426`) — AST OK
  - `PREREG_W22_GEMMA4_DEEP_OPT.json` (`04:43:15`, `10,595 B`, SHA-256 `88990a567347483c6db57b03bc83fff8f58c66b0917750d4817d42afff9ba07f`) — JSON OK
  - `s182b_gemma4_deep_opt.py` (`04:53:17`, `175,231 B`, `4,018` lines, SHA-256 `f7048dfd0f4d5ada106713f69f8ecc3021f8c41fd3a05b10a70252547b4356e1`) — AST OK
- **Checks Verified (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
  - `test_s182b_stage1.py`: **`PASS`** in both `/usr/bin/python3 -I -B` and `$HOME/.venvs/aletheia-gpu/bin/python -I -B` (`3x -I` `--cpu-selftest` bit-identical + `ALL_6_GROUPS_REFUSED_CLEANLY`).
  - `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors`: **`PASS`** (`3` files, `0` findings).
- **Staging:** **No** `STAGE1_VERDICT.json`, **no** `STAGE1_REPORT.md`, **no** `$HOME/hf-releases/staging-s182b*`.
- **Exact Resume State:** Phase 1 CPU code + PREREG + `3x -I` selftests **COMPLETE**; halted cleanly **before** `--torch-selftest` and Phase 2 GPU execution (`--run-live-gpu`, serialize on GPU `< 300 MiB`).

### 2.3 `Track S182c` — `$HOME/Projects/expedition/track-s182c-siliqwen-revfunctor/`
- **Files on Disk (all LF-only, `0` bare asserts, `0` weights, `0` `__pycache__`):**
  - `BRIEF_S182C.md` (`04:31:02`, `7,407 B`, `47` lines, SHA-256 `6a8b985b08643f9819b2342fa79afce3c1a4e095b095f086e723077c59082571`) — MD OK
  - `QWEN_REVERSE_FUNCTOR_SILIQWEN.md` (`04:46:14`, `13,432 B`, `103` lines, SHA-256 `50746e039a294cedc915e0c1ab64010134e8d3a20bcf422090c10024f9250ff6`) — MD OK
  - `test_s182c_stage1.py` (`04:51:22`, `5,963 B`, `131` lines, SHA-256 `fdf7c20d1373437cda457158fb38b6bd99fcd4b75061a352a2c0d2752edfa2c5`) — AST OK
  - `PREREG_W22_SILIQWEN_REVFUNCTOR.json` (`04:52:04`, `8,858 B`, SHA-256 `c7bcd1c38e8da3b5ea3461c02c1478cb37bf392e7d71684d0faf22c15b49a7a4`) — JSON OK *(Note: updated 40 s after `AUDIT_LOG.md` recorded earlier `0f056746...`, prior to any GPU run.)*
  - `s182c_siliqwen_revfunctor.py` (`04:56:11`, `126,447 B`, `2,707` lines, SHA-256 `74f62ecd7a85a784f578f37595cfcfebf33a10b20f00031a9d25aa7e53a0d2ad`) — AST OK
- **Checks Verified (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
  - `test_s182c_stage1.py`: **`4/4 OK` (`passed: true`)** in both `/usr/bin/python3 -I -B` and `$HOME/.venvs/aletheia-gpu/bin/python -I -B` (`3x -I` `--cpu-selftest` bit-identical + R5 negative controls).
  - `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors`: `4/5` checks clean (`0` syntax/JSON/bare-assert/CRLF/safety findings), `1` non-corruption lint finding: `unix_home_path` on `QWEN_REVERSE_FUNCTOR_SILIQWEN.md:4` (`file://` absolute link — sanitize to relative path on resume).
- **Staging:** **No** `STAGE1_VERDICT.json`, **no** `STAGE1_REPORT.md`, **no** `$HOME/hf-releases/staging-siliqwen*`.
- **Exact Resume State:** Phase 1 CPU code + PREREG + `4/4` `--cpu-selftest` **COMPLETE** (last file written at `04:56:11`, 83 s before `04:57:34` OOM kill); halted **before** `--measure-cpu` / `--torch-selftest` / Phase 2 `--run-live-gpu` (and needs `QWEN_REVERSE_FUNCTOR_SILIQWEN.md:4` path sanitization).

### 2.4 `Track S183b` — `$HOME/Projects/expedition/track-s183b-inkling2-fusion-s1/` + `$HOME/hf-releases/Inkling-2-Mini-Siliquant-A16-H1/`
*(Note: directory name is `track-s183b-inkling2-fusion-s1/`, not `track-s183b-inkling2-stream/`.)*
- **Track Files (`6/6` verified intact):** `INKLING2_DEEP_FUSION_PLAN.md` (`db3da49e...`), `PREREG_W22_INKLING2_FUSION.json` (`0d213f2f...`), `s183b_convert_receipt.json` (`c59317e0...`), `s183b_inkling2_stream_quant.py` (`97898069...`, AST OK), `s183b_parity_needles.json` (`3959ad62...`, JSON OK), `test_s183b_fusion.py` (`f6f6df72...`, AST OK).
  - `test_s183b_fusion.py`: **`PASS`** in stdlib and `.venvs/aletheia-gpu` (`max_ml_diff_vs_2048_bf=0`, `c99_vs_pt=0/0`, `csr_overflow_rt_diff=0.0`, `11/11` R5 controls).
  - `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors`: **`PASS`** (`6` files, `0` findings).
- **Staged Model Artifacts (`$HOME/hf-releases/Inkling-2-Mini-Siliquant-A16-H1/`, `11` files, INTACT):**
  - `model-00001-of-00002.safetensors`: `507,186,260 B` (`60` tensors, safetensors header+data length exact match `507186260 == 8 + 6696 + data`), SHA-256 `b95e20c60e7c3468de8648cc444a23a205a6e38cf7e64df7e9c2ae9fd1fa592f`.
  - `model-00002-of-00002.safetensors`: `507,235,907 B` (`60` tensors, exact match `507235907 == 8 + 6696 + data`), SHA-256 `d91e1ecf9a26ec2cc8c54ba32636ede7ddb25f379920c48a85df2398fc4158c5`.
  - `model.safetensors.index.json` (`10,360 B`): JSON OK, `120/120` `weight_map` entries match shard headers (`0` missing, `0` extra).
  - `siliquant_h1_receipt.json` (`7,287 B`, SHA-256 `c59317e06ca9a8f1fab21e2923263bc8ec25bc26d07c4a67a38de5d403354eff`): byte-identical to `s183b_convert_receipt.json` (`2,092,105,728` weights, `130,756,608` blocks, `0` syndromes, `0` OOB).
  - `config.json`, `generation_config.json`, `processor_config.json`, `special_tokens_map.json`, `tokenizer_config.json`, `tokenizer.json` (`26,178,678 B`), `chat_template.jinja` (`6,868 B`): all valid JSON / non-empty.
- **Exact State:** **COMPLETE (`#4519`)**, 100% intact.

---

## 3. Git Repos & Plugin Integrity

- **`$HOME/Projects/expedition`:** Not a Git repository (`repos/` and `publish/` hold individual clones).
- **Zero `.git/*.lock` files** found anywhere under `$HOME/Projects/`.
- **Target Git Repositories (`git status --short` + `git fsck --no-dangling`):**
  - `$HOME/Projects/expedition/publish/aletheia-corpus` (`corpus/bulk-initial-import @ f2227726`, `9.4 GiB`): `status=0`, **`fsck=OK`**.
  - `$HOME/Projects/expedition/publish/aletheia` (`feat/aletheia-v1-framework @ 85830ca`): `status=0`, **`fsck=OK`**.
  - `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (`feat/study-s168-velocity-engine @ 81542364`): `status=0`, **`fsck=OK`**.
  - `$HOME/Projects/expedition/publish/siliquant` (`d4c54e4`) and all `43` sibling `publish/siliquant*` clones: `status=0`, **`fsck=OK`**.
  - `$HOME/Projects/holosphere` (`feat/holosphere-v2-convergence-s117-razor-barrington @ 6f75548d`): `status=0`, **`fsck=OK`**.
  - `$HOME/Projects/silikernels` (`cf73672`), `silisense` (`a3b059b`), `ml-os` (`bf24ac1`), `fractal-neural-synthesis` (`bdbd568`), `holoemit` (`e0e843e`): all `status=0`, **`fsck=OK`**.
- **Full `333`-Repo Sweep (`publish/*`, `repos/*`, `Projects/*`):**
  - `332/333` clean `git status --short`; `1` pre-existing `SUPERSEDED_OR_CLEANUP` dirty clone `publish/sc-warp-fix-issue16` (Nov 22–24, already shipped in `siliconcordat/warp#23`).
  - `330/331` non-corpus repos `fsck=OK`; `1` pre-existing `SUPERSEDED_OR_CLEANUP` clone `publish/aletheia-s62-ceer-silicon` (Nov 24) fails `fsck` solely due to a dangling `refs/remotes/origin/HEAD` symref (`evidence/track-s65-two-way-barrier-and-jensen-compute-unlock` not fetched in single-branch clone; `status=0`, `0` object corruption).
- **Plugin Integrity (`agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research`):**
  - **`Validation passed`** (`RC=0`, `skills 1 · agents 0 · rules 1 · hooks 1 · mcpServers 0 · sidecars 0`, `0` errors, `0` warnings; 1 info note regarding optional `"logo"`).
  - All `19` files in plugin tree valid UTF-8 LF-only (`crlf=False`), `0` `__pycache__` / `.pyc` / `.tmp*` files, JSON & Python AST valid (`AGENTS.md` = `18,700 B < 24,000 B`).

---

## 4. HF Caches & `/dev/shm` / Temp Hygiene

- **HF Cache Blobs & Incomplete/Temp Check (`$HOME/.cache/huggingface/`):**
  - **0** `.incomplete` files, **0** `.tmp*` files, **0** broken symlinks, and **0** unexpected `0`-byte files across all of `$HOME/.cache/huggingface/hub/` (only standard `.locks/*.lock` and `multilingual-e5-small/.no_exist/*` negative markers).
  - **`Qwen/Qwen2.5-1.5B`** (`snapshots/8faed761d45a263340a0528343f099c05c9a4323`, `2.9G` dereferenced):
    - `model.safetensors`: `3,087,467,144 B` (`338` tensors, header+data exact), SHA-256 `a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796` (**EXACT match** to PREREGs).
    - `config.json`: `684 B`, SHA-256 `0e8c8aa86468aba09c9d32157ff4bc2301c7e6c50e4398960425b2ea71e66f77` (**EXACT match**).
  - **`google/gemma-4-E2B-it`** (`snapshots/4adf15748de9e1a0097b6274cee9c15836c41c37`, `9.6G` dereferenced):
    - `model.safetensors`: `10,246,621,918 B` (`2,011` tensors, header+data exact), SHA-256 `2db5482b20d746879bb3ef79b5203e9075a2e2b98f54ec7c2f281c1477ddc550` (**EXACT match** to PREREG).
    - `config.json`: `4,954 B`, SHA-256 `1b28f3d2c3100f6c594754b81107428bd7b822a7f48272ca681dae9d2ec38330` (**EXACT match**).
  - **`thinkingmachines/Inkling-2-Mini`** (`snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195`, `19G` dereferenced):
    - `model-00001-of-00001.safetensors`: `19,526,019,168 B` (`1,244` tensors, header+data exact), SHA-256 `65e60f51aa1284d4fb022584908c315270334d991828bb774af60584523539d1` (**EXACT match** to blob/LFS pointer).
    - `mtp.safetensors`: `635,801,416 B` (`54` tensors, header+data exact), SHA-256 `7c3b651317f01f73bcf4e1dceba66ef8b7e1a1eac6bc171e882e690a4b10a1d2` (**EXACT match**).
  - **Dataset & Anchor Checksums:** `openai/gsm8k` `test` (`ee7b8da9...`) & `train` (`ea82612e...`), `Salesforce/wikitext` `test` (`5f1bea06...`) & `validation` (`204929b7...`), and `$HOME/hf-releases/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw/model.safetensors` (`3dce94e4...`, `1,319,757,780 B`) all **EXACT match** PREREG pins.
- **`/dev/shm` & `/tmp` Hygiene:**
  - `/dev/shm`: **completely empty** (`0` files/directories besides `.` and `..`, timestamp `05:05:35`).
  - `/tmp`: contains **only** current-boot (`05:01:39+`) system/desktop entries (`systemd-private-*`, `.X11-unix`, `.X0-lock`, `sddm-auth-*`, `checkup-db-1000`, `org.chromium.Chromium.ylPMr0`); **zero** stale crash residue or temporary build/audit artifacts.
