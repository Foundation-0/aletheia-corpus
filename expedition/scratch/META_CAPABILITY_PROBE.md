# Live Meta `$100` Capability Probe & 3-Lever HALO `ft-meta` Plan (`2026-12-03`)

- **Credential Pointer:** `$HOME/Documents/aletheia/setup/chabi/meta.txt` (read strictly in-memory via `utf-8-sig`; **ZERO** secret bytes, prefixes, lengths, or headers printed or logged).
- **Live Probe Spend:** **`$0.0000 <= $0.01`** (strictly zero-cost `GET` / `OPTIONS` metadata requests only).
- **Credit Balance & Hard Expiry:** **`$100.00`** expiring **`2026-12-09 15:00 PST`** (`<= 6` days from `2026-12-03`).
- **PI Policy Guardrail (`#6036` / `#6037` / `#6045`):** **`$0`** on commodity text chat AND **`$0`** on generic long-context repo/doc summarization (*not meaningful novelty* — handled by Tier-0 flat-rate subscriptions `Hermes v0.23.4`, `Qwen`, `CommandCode`, `Grok`, `Vibe`, `OpenCode-Go`; `H4`: zero Claude). Focus `$100` sharply on the **3 highest-novelty Meta-only levers** verified live on `meta.txt`.

---

## 1. Live Endpoint & Capability Enumeration (`meta.txt`)

### 1.1 Base URL Discovery & Legacy Rejection
- **Active Base URL:** **`https://api.meta.ai/v1`** (Bearer token auth; Meta Model API).
- **Retired Legacy Base URLs (Verified Negative):** `GET https://api.llama.com/v1/models`, `/compat/v1/models`, `/v1/files` -> **`HTTP 401`** (`Authentication Error` / `invalid_api_key`); `/v1/batches` -> **`HTTP 404`**; `/v1/fine_tuning/jobs` -> **`HTTP 405`**. Meta retired `api.llama.com` in July 2026; `meta.txt` authenticates exclusively against **`https://api.meta.ai/v1`**.

### 1.2 Live API Surface Table (`https://api.meta.ai`)

| Surface / Path | Probe Method | Live HTTP Status & Headers | Operational Verdict |
|---|---|---|---|
| `/v1/models` & `/v1/models/{id}` *(all 10 live IDs)* | `GET` | **`HTTP 200 OK`** (`application/json`) | **LIVE** — returns exactly **`10`** active model IDs |
| `/v1/status` | `GET` | **`HTTP 200 OK`** (`is_alive: true`, `service_status: "operational"`) | **LIVE** — operational health confirmed |
| `/v1/files` | `GET` | **`HTTP 200 OK`** (`object: "list"`, `data: []`) | **LIVE** — media/file upload reference store |
| `/v1/batches` | `GET` / `OPTIONS` | **`HTTP 200 OK`** (`allow='POST,GET,HEAD'`) | **LIVE** — async batch endpoint active (`data: []`) |
| `/v1/videos` | `GET` / `OPTIONS` | **`HTTP 200 OK`** (`allow='POST,GET,HEAD'`; invalid ID -> `404 video_not_found`) | **LIVE** — video upload/processing surface |
| `/v1/containers` | `OPTIONS` / `GET /{id}` | `OPTIONS` **`HTTP 200`** (`allow='GET,HEAD'`); invalid ID -> **`404 container_not_found`** | **LIVE** — container resource routing active |
| `/v1/responses` & `/v1/responses/input_tokens` | `GET` / `OPTIONS` | `GET` **`HTTP 405`** (`allow='POST'`), `OPTIONS` **`HTTP 200`** | **LIVE** — native Responses API (`sam-3.1`, Muse multimodal+tools) |
| `/v1/chat/completions` & `/v1/messages` | `GET` | **`HTTP 405`** (`allow='POST'`) | **LIVE** — OpenAI Chat + Anthropic Messages compatible |
| `/v1/images/generations` & `/v1/images/edits` | `GET` | **`HTTP 405`** (`allow='POST'`) | **LIVE** — `muse-image-1.0` generation & editing |
| `/v1/asr/realtime` & `/v1/asr/transcribe` | `GET` / `OPTIONS` | `/realtime` **`HTTP 400`** (WS); `/transcribe` `OPTIONS` **`HTTP 200`** (`GET` `404`) | **LIVE** — `muse-voice-transcribe-1.0` (`wss://` + `POST` multipart) |
| `/v1/fine_tuning/jobs`, `/v1/fine-tuning/jobs`, `/v1/evals`, `/v1/moderations`, `/v1/embeddings`, `/v1/assistants`, `/v1/vector_stores` | `GET` | **`HTTP 404`** | **ABSENT** — no hosted fine-tuning, evals, or moderations on `api.meta.ai/v1` |

### 1.3 Live Model Catalog (`10` Verified Models) vs Absent Families

| Family / Category | Live Model IDs (`GET /v1/models/{id}` = `200`) | Absent IDs (`GET` = `404 model_not_found`) | Verified Capability & Docs-Reported List Pricing *(Non-Live Metadata)* |
|---|---|---|---|
| **SAM Family** | **`sam-3.1`** | `sam-2`, `sam-3`, `sam-audio`, `sam-3d`, `sam-3d-objects`, `sam-3d-body` | **YES (`sam-3.1` ONLY, via `POST /v1/responses`):** Open-vocab text/point/box/mask **image + video** segmentation; Object Multiplex (`<=16` objects/pass); `$2.50/1k imgs` (`$0.0025/img`), `$0.20/1k frames` (`50`-frame min). No hosted `SAM 2`, `SAM Audio`, or `SAM 3D`. |
| **Multimodal + Tool Reasoning** | `muse-wonder-1.0`, `muse-spark-1.3`, `muse-spark-1.2`, `muse-spark-1.1`, `muse-ember-1.0` | `llama-4-scout` | Native text + image + video + audio + PDF inputs, parallel tool calling, structured outputs, prompt caching (`1M` ctx): Wonder (`$4/$20`, `$0.20` cached), Spark (`$1.25/$4.25`, `$0.15` cached), Ember (`$0.10/$0.50 <=200k`, `$0.004` cached). |
| **Contributor Tier *(BANNED ON PRIVATE CODE)*** | `muse-spark-1.3-contributor`, `muse-spark-1.2-contributor` | — | Prompts/completions train Meta models; **strictly 0 private code/data (`$0.10/$0.20`)**. |
| **Image Gen/Edit & Speech ASR** | `muse-image-1.0`, `muse-voice-transcribe-1.0` | — | `muse-image-1.0` (`$0.01/img` gen+edit with search/code grounding); `muse-voice-transcribe-1.0` (`$0.18/audio hr` WS realtime + file diarized ASR). |
| **Safety / Guard** | *None hosted* | `llama-guard-4`, `llama-prompt-guard-2`, `llama-guard-3-8b`, `llama-guard-3-11b-vision`, `llama-prompt-guard-2-86m`, `llama-prompt-guard-2-22m` | **NO hosted Llama Guard / Prompt Guard (`404`)** & no `/v1/moderations` (`404`). Muse includes built-in indirect prompt-injection training; pair HALO enforcement with `WhiteCircleScorer` (`$500`) + `siliconcordat/warp` (`<5ms` kill) + `mde` CST lock. |

---

## 2. Three Highest-Novelty Meta-Only Levers Before `2026-12-09 15:00 PST` (`$100.00`)

*(Generic long-context repo/text summarization is explicitly excluded = `$0.00`.)*

### Lever 1 — **`sam-3.1` Live Perception + `muse-image-1.0` + `muse-voice-transcribe-1.0` Visual/Cockpit Integrations (`$35.00`)**
- **Exact Live Verdict:** **`sam-3.1` = `YES` (`HTTP 200 OK`, `POST /v1/responses`)**; `sam-2`, `sam-3`, `sam-audio`, `sam-3d*` = `NO` (`404`).
- **Concrete Cockpit & Visual-Perception Integrations:**
  1. **`$20.00` `sam-3.1` Interactive Telemetry & Die/UI Segmentation (`~8,000` images or `~100k` frames):**
     - **Glass-Box Loom / `wc-showcase` Cockpit Perception:** Segment GPU roofline waterfalls, `G10_BBP` bulk-edge spectral spikes, `transverse-interp` drift heatmaps, and live terminal/IDE screenshot regions into pixel-accurate masks + Object Multiplex cross-frame tracking overlays (`<=16` objects/pass) for clickable judge replay!
     - **`OptiFab` Physical Silicon / Layout Masking:** Zero-shot open-vocabulary segmentation (`text` + `box`/`point` prompts) of open-PDK / GDS / thermal-IR / schematic inspection frames where text-only LLMs are blind.
     - **Grounded VLM Cockpit Supervision for `Muse-Glimmer-30B` (`ft-meta`):** Verified pixel masks & bounding boxes feed directly into HALO's B300-validated **`Muse-Glimmer-30B` VLM image-row** training path (`test_muse_glimmer_image_rows.py`)!
  2. **`$10.00` `muse-image-1.0` (`1,000` counterfactual UI/diagram/heatmap edits at `$0.01/img`) -> `sam-3.1` closed-loop benchmark synthesis** (zero-contamination VLM spatial/UI fixtures).
  3. **`$5.00` `muse-voice-transcribe-1.0` (`~27.7` audio hrs at `$0.18/hr`, WS `/v1/asr/realtime` + `/v1/asr/transcribe`):** Live push-to-talk diarized voice commands & narration overlays in the `wc-showcase` / Lovable Glass-Box Loom cockpit.

### Lever 2 — **Safety / Guard Defense Fused with `siliconcordat/warp` (`<5ms` `O(1)` Kill) + `WhiteCircle` `Oracle-Lock` (`$10.00`)**
- **Honest Live Verdict:** Hosted `llama-guard-*` and `llama-prompt-guard-*` are **`NO` (`HTTP 404`)** on `meta.txt`, and `/v1/moderations` is `404` (`api.llama.com` is `401`). Do **not** assume a hosted Llama Guard API exists on this key.
- **Concrete 3-Tier Safety Fusion Architecture:**
  1. **Deterministic & Policy Hard Layer (`$0` Meta spend):** `siliconcordat/mde` `protected_oracle_paths` (`read_token` CST lock) + `Oracle-Lock` SHA-256 (`K_0` immutable Lean `4.36.0`) + **`WhiteCircleScorer` (`$500`, `view: full`)** + **`siliconcordat/warp` (`2.41–4.22 ms` `O(1)` kill-switch + multi-bank state erase)**.
  2. **Self-Hosted Open-Weight Guard (`$0` Meta spend):** If a dedicated Llama Guard / Prompt Guard weight is benchmarked inside the `warp-modeld` 4-stage pre-gate, deploy open weights (`Llama-Prompt-Guard-2` / `Llama-Guard-4`) on Modal/Baseten GPU (`b10.txt` / `mlabs`) rather than looking for an absent hosted Meta endpoint.
  3. **`$10.00` `muse-ember-1.0` Multimodal Visual-Injection Pre-Screen (`/v1/batches` `HTTP 200` + `$0.004/M` cached):** Screen **multimodal screenshot/diagram inputs** (pixel-embedded indirect prompt injections inside `sam-3.1` / VLM cockpit captures) where text-only regexes and text-only Tier-0 judges cannot inspect pixels, routing any flagged episode straight to `warp`'s `<5ms` `O(1)` kill-switch!

### Lever 3 — **HALO `ft-meta` Track (`Exo-MDE CST + SYM-2P`) Before `Dec 9 3PM PST` (`$55.00`)**
- **Verified `halo-private` Track & Prize Alignment (`PORTAL_374_WHITECIRCLE_HALO.md`, `muse-glimmer.md`, `muse-spark.md`):**
  - **Meta Special Prize:** **`$10,000 / $5,000 / $2,500` Model API** (*Best use of Meta models `opt-meta` / `ft-meta`, Muse family*), stacked atop `ft-meta` (`$5k/$3k/$1k`) + `baseten`/`modal`/`nebius`/`white-circle`/`lovable`.
  - **Critical `muse-glimmer.md` Path Correction:** `meta-models/Muse-Glimmer-30B` (`Apache-2.0`, 29.78B VLM) validates **SFT (LoRA/full/TP2/CP2/PP2), VLM image rows (B300-verified!), DPO, SMPO, KTO, reward, classification, and Offline GRPO** — whereas **Environmental GRPO is NOT validated** (`rollout_adapter_sync` refused on vLLM, untested on SGLang; `Muse-Spark-Open` refuses online/environmental GRPO outright).
  - **High-Leverage `$55.00` Burn Plan (`muse-wonder-1.0` `$30` + `muse-spark-1.3` `$25`, ZDR non-contributor only):**
    1. Synthesize & verify **multimodal visual-UI + `mde` 5-verb CST-splice + `SYM-2P` (`101 B` wire protocol)** trajectories + preference pairs (`chosen` CST-minimal splice vs `rejected` diff-thrash / `protected_oracle_paths` violation caught by `WhiteCircle` + `warp`) in **`Muse-Glimmer-30B`'s native `to=self` / `to=<tool>` / `reasoning_effort` / `<|patch|>` VLM schema** (`generated_with: ["meta: muse-wonder-1.0", "meta: muse-spark-1.3", "meta: sam-3.1"]`).
    2. Train `Muse-Glimmer-30B` via HALO's validated **VLM-Image + SFT -> DPO/SMPO/Offline-GRPO** path on B300/H200 (`ft-meta` Co-Entry #2), keeping `AdapterSync` online RL on `Gemma-4` (`ft-gemma` Flagship #1) unless an explicit SGLang B300 smoke test proves Glimmer adapter hot-swap!

---

## 3. Summary Allocation Ledger (`$100.00` Total Pre-`2026-12-09 15:00 PST`)

| Lever | Meta Model(s) & Endpoint(s) | Spend Cap | Generic Long-Ctx / Commodity Text |
|---|---|---:|---:|
| **Lever 1: SAM Visual/Perception/Cockpit** | `sam-3.1` (`/v1/responses`), `muse-image-1.0` (`/v1/images/*`), `muse-voice-transcribe-1.0` (`/v1/asr/*`) | **`$35.00`** (`$20+$10+$5`) | `$0.00` |
| **Lever 2: Multimodal Guard Pre-Screen -> `warp` + `WhiteCircle`** | `muse-ember-1.0` (`/v1/batches` + `$0.004/M` cached visual-injection screen; `llama-guard-*` absent `404`) | **`$10.00`** | `$0.00` |
| **Lever 3: HALO `ft-meta` (`Exo-MDE CST + SYM-2P` + VLM)** | `muse-wonder-1.0` + `muse-spark-1.3` (`/v1/responses`, ZDR non-contributor -> `Muse-Glimmer-30B` SFT/DPO/Offline-GRPO) | **`$55.00`** (`$30+$25`) | `$0.00` |
| **Total Pre-`Dec 9 15:00 PST`** | **`https://api.meta.ai/v1`** | **`$100.00`** | **`$0.00`** |
