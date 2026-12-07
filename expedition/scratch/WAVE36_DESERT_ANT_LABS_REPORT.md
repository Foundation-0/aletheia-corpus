# WAVE-36 / Portal 346 — `desert-ant-labs` Specialized Micro-Models (Hugging Face) → `EXP-Q122` Coordinator Automation

- **Date:** 2026-12-01 · **Mode:** single autonomous researcher, CPU-only, **0 weight loads**, metadata-only (READMEs ≤24 KiB, `config.json`, file trees, API JSON)
- **Law-4:** **`N0`** default (published prior art; internal `S95` foundry + `EXP-Q122` prereg already own the neuro-symbolic coordinator pattern). `N1` candidates only inside `EXP-Q122` pending KG gates + blinded R2.
- **Evidence:** `scratch/WAVE36_DESERT_ANT_LABS_RAW.json` (full dump), `scratch/WAVE36_DESERT_ANT_LABS_DAG.json` (**129 nodes / 181 edges, DFS-verified acyclic**), `scratch/WAVE36_DESERT_ANT_LABS_INTERPOSE.json` (SOP-19, **1/7 pillars**, `rag_available=true`).
- **Method:** ONE script `scratch/fetch_desert_ant_labs.py` (`HfApi()` + `ThreadPoolExecutor(max_workers=8)`, **3.5 s** wall) + one patch pass `scratch/fetch_desert_ant_labs_sizes.py` (exact tree byte sizes via `/api/{kind}s/{id}/tree/main?recursive=true`, license sections, config anatomy). GitHub verified via `gh api` / public API (`isPrivate==false` before logging).

## 0. Org Profile & Honest Negatives

- **Org:** `desert-ant-labs` ("Desert Ant Labs"), verified team plan, 12 users, 473 followers, homepage `https://desertant.com`. **Mission (GitHub desc):** *"On-device AI SDKs for iOS, macOS, Android, and the web. Small, focused models that run fully offline in Swift, Kotlin, and JavaScript with Core ML, LiteRT, and WebAssembly."*
- **Counts:** **18 models, 0 datasets, 6 public spaces, 0 collections, 1 public GitHub repo.** Profile reports `numSpaces=7` vs 6 listed ⇒ 1 non-public space (honest gap, not excavated). `numBuckets=1`, `numPapers=0`.
- **License (ALL 18 models + spaces):** `license: other` = **Desert Ant Labs Source-Available License** (`https://license.desertant.com/`), card-stated: *"Free for most apps, and a commercial license is required at scale."* **NOT OSI open-source.** Full terms page not fetched this fold ⇒ conservative gate applied (§3.1). Per-repo `THIRD_PARTY_NOTICES.md` documents upstream bases/datasets.
- **GitHub honest negatives (4):** `Desert-Ant-Labs/desert-ant-core.` (regex trailing-dot artifact), `Desert-Ant-Labs/emo`, `.../gist`, `.../shapes` → **404 Not Found** (`public_verified=false`). Only `desert-ant-core` exists.
- **Sibling sizes** came back `null` from `list_models(files_metadata=True)` on this hub version ⇒ exact bytes recovered from the tree API (recorded in RAW `tree_files`/`tree_total_bytes`).

## 1. Complete Catalog

**License key:** `DAL-SAL` = Desert Ant Labs Source-Available (all assets below). Params `n/p` = not published on card. Disk = repo tree total (all runtime variants); primary runtime file given separately.

### 1.1 Models (18)

| ID (`desert-ant-labs/…`) | Task | Base / architecture | Params | Disk (repo / primary runtime) | Reported benchmark / latency | Key outbound |
|---|---|---|---|---|---|---|
| `align` | ASR word-timestamp refinement (forced align, coarse+fine) | custom mel front-end, 2-stage tiny nets | n/p | **1.72 MB** / `align-coarse.tflite` 512 KB + `align-fine.tflite` 511 KB | clean boundaries 124.2→**43.9 ms (−65%)**; vs WhisperX 53.5 ms/67%, raw Whisper 100.8 ms/43%; `gold-en-us` 258 hand-corrected | license.desertant.com |
| `clear` | audio-to-audio speech enhancement (denoise/dereverb/loudness; natural+studio) | n/p | n/p | 277.5 MB / **24.8 MB ONNX or 49.3 MB tflite per mode** | iPhone 16 Pro first load 3.4 s (ANE compile), warm **62 ms** | license.desertant.com |
| `clips` | text-ranking: highlight/clip scoring from talking video | scorer + selector twin encoders | n/p | 854.0 MB / `clips-scorer.tflite` 282.6 MB, `clips-selector.tflite` 283.2 MB | **2.78–3.13 ms per candidate** (encoder only) | license.desertant.com |
| `ear` | audio-classification: spoken LID **102 languages** + recognizer routing | **`openai/whisper-tiny` (Apache-2.0)** encoder reuse | n/p | 15.8 MB / **5.0 MB Core ML 6-bit (7.6 ms ANE)**, 10.7 MB int8 LiteRT (26.8 ms CPU 4T) | FLEURS-102 acc **0.954**; routing right-model **0.993** / wrong-model **0.010**; VoxLingua107 0.942 | HF whisper-tiny; FLEURS |
| `emo` | text-classification: emoji suggestion, **22 languages** | tiny encoder + `emo_tokenizer.bin` 733 KB | n/p | 15.7 MB / `emo.tflite` **10.2 MB** | tuned for to-dos/calendar/notes/drafts; 24,743 downloads | license.desertant.com |
| `eye` | image-classification: photo understanding (scenes/quality/faces/people/pets/crops/sharpness) | **`facebook/PE-Core-S16-384` (Apache-2.0)** fine-tuned + DAL heads | n/p | 111.8 MB / `eye.tflite` 63.5 MB | honest low-light/crowd/low-res degradation; pulls `face` detector | HF PE-Core |
| `face` | image-feature-extraction: face detect (5 landmarks) + faceprint matching | detector + embedder pair | n/p | 78.7 MB / detect **7.6 MB Core ML / 15 MB tflite**; embed 18 MB Apple / 37 MB else | cutoffs calibrated on **~7 M cross-person pairs**, 7 public sets; <0.5 conf excluded | license.desertant.com |
| `gist` | text-classification: **36-topic taxonomy, 101 languages** | **two-stream symbolic-hybrid: static embedding + hashed n-grams (NOT a transformer)** | n/p | 119.4 MB / **74 MB multilingual, 15 MB `en/`** (`gist_embedding.i8` 66.9 MB) | recall@1 **71%** / @3 **91%** vs e5-small 74/92 (110 MB), bge-small 71/92, MiniLM 68/90, mDeBERTa-NLI 50/73, GLiClass 44/65, Qwen2.5-7B cloud 79% | license.desertant.com |
| `moderator` | image-classification: NSFW detection | n/p | n/p | 19.3 MB / `moderator.tflite` **9.9 MB** | **trained only on licensed + synthetic data** (zero scraped provenance) | license.desertant.com |
| `redact` | token-classification: PII detection/redaction, **24 EU languages** | **`BertForTokenClassification`, 6L × 384h × 12 heads, vocab 31,475** (`config.json`) | **23 M** | 38.3 MB / **11.6 MB Core ML**, 23.9 MB int8 tflite, ~12 MB 4-bit (demo) | **recall 88.8 / precision 99.6** vs GLiNER-PII 570M 91.1/90.4 (2.3 GB), Rampart 18.5M 61.4/97.2, OpenAI privacy filter 1.5B 60.2/93.5 (3 GB); structured 95.0; EN composite 86.5 vs AWS Comprehend 91.6 | license.desertant.com |
| `schemer` | structured extraction into **caller-supplied JSON schema** (encoder + decode + label heads) | encoder-decoder + `embeddings.q` 79.6 MB; FunctionGemma-style contract | **211 M** | 367.3 MB / **230 MB on disk (card)**; encoder int8 117 MB, decode 20 MB, label 3 MB | **overall 0.800** vs Gemma-4-26B-A4B-int4 0.834 / Haiku-4.5 0.816 / Qwen3.5-9B 0.812; **Absence-boolean 0.911 vs ~0.43 for ALL LLMs**; calendar 0.946, nested 0.988; 13 langs spread 0.075; short 4-field record **~85 ms**; int8 within **0.004** of fp32 | license.desertant.com |
| `shapes` | image-classification: pen/touch/mouse stroke shape recognition | tiny stroke net, palette4 Core ML | n/p | **2.75 MB** / **1.84 MB int8 tflite**, 741 KB Core ML palette4 | **0.56 ms** M5 Pro / **1.4 ms Linux** (median 100 SDK calls, warm) | license.desertant.com |
| `title` | text-generation: factual title + 1–2 sentence description | **`GraniteMoeHybridForCausalLM`** 28L × 1024h × 16 heads, vocab 100,352; **6-bit affine g64** (`quantization_config`) | **~380 M derived** (286.4 MB safetensors @ 6 bpw; not card-published) | 1,027.6 MB / `model.safetensors` 286.4 MB, `litert/title.litertlm` **364 MB int8** | Nothing Phone (3) CPU **1.20 s/card median** (220 clips); **99.4% Latin vs 17.5% non-Latin** both-fields-and-stop (published failure mode); 29,840 downloads | license.desertant.com |
| `tongue` | text-classification: short-text LID **84 languages** | **59 model labels + script-decided routing, hashing constants** (symbolic-hybrid) | n/p | 11.7 MB / ONNX 8.4 MB, **int8 2.1 MB, int4 1.06 MB** | FLORES-200 truncated 2/3/5-word benches; **int4 collapses on 1–2-word input** (published quant failure mode); 0 downloads / 16 likes (new) | license.desertant.com |
| `toxic` | text-classification: hate-speech triage **35 languages** | mixed-precision encoder (layers 8-bit) + `toxic_table.bin` 49.7 MB | **0.14 B** | 276.0 MB / ONNX 112.4 MB, tflite 44.2 MB, Core ML 42.3 MB | macro-F1 hateful **0.652** / abusive **0.683** / threat 0.516 — beats Detoxify-0.28B & Qwen3Guard-0.6B on 2/3; **1.6 ms M5 Pro / 2.0 ms iPhone / 8.6 ms Linux x86-64 CPU / 17 ms Galaxy S26 / 20 ms Windows** | license.desertant.com |
| `uhm` | audio-classification: filler-word ("uh/um/hmm") spans, **20 ms frame resolution**, 6-class softmax/frame | **`ntu-spml/distilhubert`** (distilled `facebook/hubert-base-ls960`) | n/p | 259.5 MB / ONNX 94 MB, tflite 23.9 MB, web-fp16 47 MB | recall **0.74** / F1 **0.77** @ precision 0.80 — **identical Core ML vs browser LiteRT** (runtime parity); PodcastFiller bench | HF distilhubert/hubert |
| `voz` | ASR **25 languages**, word-level timestamps (encoder-decoder) | custom encoder-decoder; WebGPU encoder + WebNN decoder in browser | n/p | 3,203.4 MB all variants / **337 MB Apple set (card)**; encoder fp16 1.19 GB, Core ML 312 MB | **WER 6.43%** (6 Open ASR Leaderboard sets) vs Whisper large-v3-turbo **7.00%** at **1/5 size** (337 MB vs 1.6 GB); M3 Ultra 5 s clip **38 ms (130×)**, 10 s **48 ms (210×)** | Open ASR Leaderboard; FLEURS |
| `who` | voice-activity-detection / speaker diarization (per-person turns ±10 ms) | `encoder_6000`/`encoder_30000` (60 s/300 s) + `voice_3256` + queries | n/p | 265.5 MB / **litert-int8 32 MB**, coreml-fp16 81 MB, coreml-int8 42 MB, onnx-int8 99 MB (int8 matmuls, rest fp32) | Android CPU int8 32 MB; open PR #255 improves call-audio speaker separation | license.desertant.com |

### 1.2 Spaces (6 public; profile says 7 ⇒ 1 non-public)

| ID | Function | Disk | Stack |
|---|---|---|---|
| `emo-demo` | emoji suggestion demo | 33.6 MB | LiteRT WASM (`EmoWeb.wasm` 3.9 MB) + `emo.tflite` |
| `gist-demo` | topic tagging demo | 0.06 MB | static HTML/CSS/JS (calls model elsewhere) |
| `readable-demo` | Whisper-transcript readability/punctuation cleanup | 46.3 MB | **MiniLM encoder + 6 tag heads, vocab-trimmed to 8 Latin-script langs**, int8 ONNX 29.2 MB via onnxruntime-web; ships `tests/contraction_parity.json` |
| `redact-demo` | PII redaction demo | 23.8 MB | int8 LiteRT ~24.5 MB / 4-bit ~12 MB; `RedactWeb.wasm` 5.0 MB |
| `shapes-demo` | stroke shape demo | 22.7 MB | LiteRT WASM (`ShapesWeb.wasm` 4.0 MB) |
| `toxic-demo` | hate-speech triage demo | 84.3 MB | `ToxicWeb.wasm` 46.3 MB + 4 LiteRT WASM builds (threaded/jspi/compat) |

### 1.3 Datasets / Collections / GitHub

- **Datasets: 0. Collections: 0.** (Both endpoints queried live; empty.)
- **`Desert-Ant-Labs/desert-ant-core`** — `isPrivate=false` live-verified, **472★**, created 2026-07-09, pushed **2026-12-01** (same day), license **NOASSERTION** (custom `LICENSE.md` + `LICENSES/` + `THIRD_PARTY_NOTICES.md`), **32 branches (31 non-main)**, **1 open PR: #255 "Who: call audio keeps its speakers apart" (`djui`)** (SOP-9). Top-level: `AGENTS.md`, `CLAUDE.md`, `.claude/`, `.codex/`, `.mcp.json`, `Sources/`, `Tests/`, `Tools/`, `js/`, `kotlin/`, `packages/`, `docs/`, `examples/`, Swift/Kotlin/Gradle/npm build files — **agent-driven development convergent with Aletheia coordinator discipline**.

## 2. Design Philosophy & Architecture Anatomy

1. **One model = one function = one contract.** 18 hyper-narrow models, primary runtimes **0.5 MB (align-fine) → 337 MB (voz)**; every card states inputs/outputs, failure modes, and a median-of-N warm SDK latency. No generalist chat model except `title` (itself a single-function generator).
2. **Single training → multi-runtime export matrix:** Core ML (ANE; fp16 / **6-bit** / palette4), LiteRT/TFLite (**int8 CPU**), ONNX (**mixed: int8 matmuls + fp32 rest**, `who`), WASM (LiteRT-wasm, WebGPU/WebNN browser). Per-runtime precision is a *product decision*, not an afterthought (`ear` 6-bit ANE 5.0 MB vs int8 CPU 10.7 MB).
3. **Symbolic-hybrid beats small transformers on narrow taxonomies:** `gist` (static embedding + **hashed n-grams**, no transformer) matches bge-small at 74 MB and crushes mDeBERTa-NLI/GLiClass; `tongue` uses **script-decided routing + hashing constants** outside the net. This is the desert-ant analogue of Tier-0-symbolic + Tier-2-neural layering.
4. **Apache-2.0 backbone reuse + distillation:** `whisper-tiny`→`ear`, `distilhubert`→`uhm`, `PE-Core-S16-384`→`eye`, MiniLM→`readable`. Clean upstream licenses, custom heads/finetunes, per-repo third-party notices.
5. **Absence-honesty as the product:** `schemer`'s **0.911 absence-boolean vs ~0.43 for every LLM** (26B MoE included) — calibrated "field not present" is worth more than +0.034 overall accuracy. Direct lesson for receipt/verdict null-field discipline.
6. **Quantization discipline with published failure modes:** int8 QAT parity ≤0.004 (`schemer`); **int4 short-input collapse** (`tongue`); 6-bit affine g64 production (`title` GraniteMoeHybrid, `ear`); mixed per-layer precision (`toxic`).
7. **Provenance & parity:** `moderator` trained *only* on licensed + synthetic data; `uhm` reports identical F1 across Core ML and browser LiteRT; `readable-demo` ships a contraction-parity test fixture.
8. **Commercial source-available licensing + SDK metering** (API key / install id, `DAL_STATE_DIR`) — the business model is SDK distribution, not weight openness.

## 3. Direct Mapping to Aletheia Formally-Enforced Coordinator Functions (`EXP-Q122`)

Reference fleet (per `PREREG-EXP-Q122` ledger entry + task brief): **Tier-0** symbolic invariants (`hooks/hygiene_core.py` H1–H4, `host_resource_guard.py` K-06, SHA-256 receipts, JSON verdict re-derivation, `audit-check`/`mutate`/`gate-v2`, Lean kernel + `#print axioms`, NO-LICENSE/`isPrivate` gates) — **never neural**; **Tier-1** `ahrazzle/aletheia-prover-0.5b` (audit 25/25 F1 1.0000, 0 false kernel accepts); **Tier-2** `aletheia-{router,interposer,clerk}` on Qwen2.5-0.5B tied-emb (<800 MiB RSS, 0 GPU, guard-yield). Silicon substrate: `holosphere-v3-unified-sm86-15m` (8.80 MiB L3-resident), `aletheia-hygiene-v1`, `aletheia-s168-velocity-engine`.

### 3.1 Direct-reuse verdict (license gate FIRST)

**No desert-ant weight is directly reusable in any public Expedition artifact.** All assets are DAL-SAL (source-available, commercial-at-scale) — not Apache/MIT; full terms unread ⇒ treat as **evaluation-only internally, zero redistribution** (no `ground0`, no `aletheia-corpus`, no `ahrazzle` mirrors). GitHub `NOASSERTION` ⇒ **issues-only contribution mode** (TRMP precedent). **Clean path = mirror the architecture + recipe, train our own weights on Apache-2.0 bases + synthetic corpora** (moderator provenance discipline). This is a Law-5 *legal* obstruction, not a technical one.

### 3.2 Coordinator function → desert-ant-style micro-model (all <50–500M quantized, CPU-only, 0 GPU, Tier-0-gated)

| Coordinator function | Desert-ant exemplar | Micro-model spec (our build) | Tier-0 invariant that stays authoritative |
|---|---|---|---|
| Secret/PII/path-leak scrubber backup (`audit-check`, `SECRET_SCRUB_RECEIPT`) | **`redact`** (23M BERT 6L×384, R88.8/P99.6) | `aletheia-redact-micro` ~23M token-classifier, int8 ≤24 MB, ≤50 ms CPU; retrained on **our** leak taxonomy (API keys, tokens, `/home/` paths — NOT EU-PII) + synthetic obfuscations | `hygiene_core.py` regex/symbolic scrub remains the hard gate; neural only *adds candidate spans*, Tier-0 re-verifies every hit |
| Strict JSON / verdict / receipt schema enforcement + brief-compiler field extraction | **`schemer`** (211M enc-dec, absence 0.911) | `aletheia-schemer-micro` ≤60M mirror (encoder + constrained decode + absence head), int8 ≤70 MB, ≤400 ms CPU; **absence-boolean metric adopted verbatim** | JSON schema re-derivation + SHA-256 receipt recomputation stay symbolic; KG-2 ≥90% field exact-match, 0 false schema accepts |
| Task-router / policy-class classifier (H4, Law-5 routing) | **`gist`** two-stream + **`tongue`** script-routing | `aletheia-router-micro` static-emb + hashed n-grams, ≤15 MB, ≤5 ms CPU (no transformer needed) | keyword/template symbolic B0 baseline must be beaten ≥10 pp (KG-3) or baseline stays production |
| Interposer smuggling triage | **`toxic`** (140M, macro-F1 discipline, 8.6 ms Linux CPU) | optional triage prior only | **0 false-CLEAN traps** stays Tier-0 symbolic; neural triage can never clear a flag |
| Prover goal-routing / tactic selection | **`ear`** recognizer routing (right 0.993 / wrong 0.010) | routing-confidence contract pattern for `aletheia_specialist_router.py` | Lean kernel acceptance never neural (0 false accepts) |
| Flagship PTQ cross-link (`EXP-Q121`) | **`title`** GraniteMoeHybrid **6-bit affine g64** production choice | evidence point for SiliQuant bpw menu; S251 `(P,S)` folding interaction untested | no claim (`N0`) |
| Audio/vision family (`align clear clips eye face moderator shapes uhm voz who emo`) | — | **N/A — structural domain wall** (Law-5): no coordinator analogue; ideas-only (frame-precise event spans → audit-event streams is speculative, not claimed) | — |

### 3.3 Concrete 5-Model Aletheia Micro-Model Fleet (3 existing + 2 immediate CPU builds)

1. **`ahrazzle/aletheia-prover-0.5b`** (existing, ledger-verified) — Tier-1 proof/tactic specialist.
2. **`ahrazzle/aletheia-scribe-0.5b`** (existing per brief) — receipt/ledger prose specialist.
3. **`ahrazzle/aletheia-weaver-0.5b`** (existing per brief) — synthesis/weave specialist.
4. **`aletheia-redact-micro`** (NEW, build now): 6L×384 BERT token-classifier (~23M), int8 ONNX/LiteRT ≤24 MB, AVX-512 CPU ≤50 ms, 0 GPU; wired as **second-pass recall booster behind `hooks/hygiene_core.py`** for `audit-check` + `SECRET_SCRUB_RECEIPT`; trained on synthetic leak corpus (licensed/synthetic-only provenance); KG: recall ≥88 / precision ≥99 on held-out leak taxonomy, **0 Tier-0 bypasses**.
5. **`aletheia-schemer-micro`** (NEW, build now): ≤60M encoder + constrained decoder + **absence head**, int8 ≤70 MB, ≤400 ms CPU, 0 GPU; strict-JSON receipt/brief field extractor behind symbolic schema re-derivation; KG: ≥90% field exact-match, absence-boolean ≥0.90, int8↔fp32 parity ≤0.005 (schemer discipline).

`holosphere-15M` + `aletheia-hygiene-v1` + `s168-velocity-engine` remain the Tier-0/silicon substrate **outside** the 5-model neural fleet. All five: <800 MiB RSS each, 0 MiB VRAM, guard-yield via `ALETHEIA_RESOURCE_GUARD_ACTIVE`, matched nulls (keyword/template/majority/shuffled) at seed 42, disjoint splits — exactly the `EXP-Q122` KG-1..4 frame. **Top-2 immediate integrations: (1) redact-micro behind hygiene_core, (2) schemer-micro behind receipt re-derivation.** Stretch third: gist-style two-stream router (cheapest, ≤5 ms, no transformer).

### 3.4 Law-5 exact operator transfer vs structural obstruction

- **Transfers (exact, recipe-level):** absence-boolean calibration metric; two-stream static-emb + hashed-n-gram classifier; script-routing outside the net; int8 QAT parity bound; mixed-precision export matrix; median-of-N warm latency reporting; licensed/synthetic-only provenance; runtime-parity fixtures (`contraction_parity.json` pattern → our `3x -I` parity discipline).
- **Obstructions:** DAL-SAL legal wall (no weight reuse/redistribution); GitHub NOASSERTION (issues-only); EU-PII taxonomy ≠ secret/path leak classes (retrain mandatory); natural-language schema extraction ≠ formal verdict re-derivation (Tier-0 never replaced); audio/vision domain wall; `title` non-Latin 17.5% stop-rate warns against multilingual overclaim; `tongue` int4 short-input collapse warns our quant arms to test short-input regimes explicitly.

## 4. SOP-9 / SOP-19 / SOP-23 Disposition

- **SOP-9:** `desert-ant-core` = 32 branches / 31 non-main / **1 open PR (#255)**; 4 linked-repo 404s logged as honest negatives.
- **SOP-19:** interpose **1/7** pillars (`optimization_quantization` via quantization/mask primitives); `verification_swarm` + `architecture_silicon` **lexical misses flagged** — genuine bridges manually confirmed (redact→hygiene scrubber, schemer→schema gate, int8 CPU→AVX-512/silikernels, WASM/WebGPU deployment). `rag_available=true`.
- **SOP-23:** issues-only until `LICENSE.md` terms clarified; **nothing filed this fold**. Candidate future issue: none verified-bug-grade found in metadata-only pass (no code read beyond top-level listing).
- **Law-4:** `N0` on Portal 346. `N1` candidates (coordinator-specific redact/schemer distillation behind Tier-0 validators; two-stream symbolic-hybrid router) live only inside `EXP-Q122` pending KG pass + blinded R2 + prior-art check.
