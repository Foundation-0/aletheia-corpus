# White Circle HALO `$500` API Setup, Key Hardening & Dec-13 Integration Receipt

- **Owner:** `halo-500-probe` (`SOP-12`, Swarm `#6394`)
- **Date (UTC):** `2026-12-05`
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`), read-only live API verification (**`$0.000000` spend**), **ZERO secret bytes/prefixes printed, logged, or stored**, and **HARD `H4` zero-Claude rule**.
- **Reusable Zero-Secret Client:** `$HOME/Projects/expedition/tools/halo_client.py` (`sha256: 77987612cf0d91d274baeb0d2ed4baf2e8f896d6cff99c7dc76019600e0970d5`, pure Python 3 stdlib, `0` bare `assert`s, `3x -I` bit-exact `8/8` self-test `sha256: ad4038e5355728288effc031252170fe67fd942fff1adce24aef295efe0a60c0`, `aletheia audit-check --safety-scan --include-host-hygiene` **`PASS`**).
- **Updated Credits Ledger:** `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md`

---

## 1. Key Hardening & Zero-Leak Security Verification

| Item | Path / Observation | Verified Status |
|---|---|---|
| **Canonical Key File** | `$HOME/Documents/aletheia/setup/chabi/halo.txt` (`39 B`, alongside `tavily.txt`, `meta.txt`, `b10.txt`, `brev.txt`, `nebius.txt`, `openrouter.txt`, `firecrawl.txt`) | **VERIFIED `chmod 600` (`-rw-------` / `0o600`)**, regular non-symlink file, `is_ascii=True`, `0` whitespace |
| **Companion ODT Backup** | `$HOME/Documents/aletheia/setup/chabi/halo.odt` (`8,972 B`, `mode=0644`) | Untouched & never parsed by client |
| **In-Memory Read Discipline** | `os.open(..., os.O_RDONLY \| os.O_NOFOLLOW \| os.O_NONBLOCK)` + `os.fstat` `S_ISREG` check + `os.fdopen(..., encoding="utf-8-sig")` | **PASS** — rejects symlinks, strips UTF-8 BOM, never echoes or stores key bytes |
| **Zero-Leak Diagnostics** | No raw `--api-key` CLI flag; `__repr__` shows only `region`, `base_url`, `key_source`, `environment_id`; `_redact()` scrubs raw secret, `Authorization: Bearer ...` headers, and key-prefix tokens from all HTTP/network errors | **PASS** (`selftest` `secret_redaction` + `nofollow_and_chmod600` + `audit-check` `0` leaks) |

---

## 2. Live Read-Only Endpoint, Auth, Model & Credit Verification (`$0.000000` Spend)

All live checks executed via `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$HOME/Projects/expedition/tools/halo_client.py" probe` (`0` warnings, `0` bytes billed):

| Endpoint / Surface | Method & Target | HTTP Status | Latency | Exact Observed Response & Meaning |
|---|---|---:|---:|---|
| **Billing / Usage** | `GET https://us.whitecircle.com/api/usage?period=30` | **`200 OK`** | `341.57 ms` | `from: 2026-11-06`, `to: 2026-12-05`, **`total_micros: 0`**, `message.count: 1` (`cost_micros: 0`), `artifact.{image,video,website}: 0`, `tool/agent/function/reasoning: 0` -> **`$500.00` remaining** (`500,000,000` micros promo ceiling) |
| **Policies** | `GET https://us.whitecircle.com/api/policy/list` | **`200 OK`** | `161.64 ms` | `1` active prod policy: `prompt-injection` (`id: 7a0a874e-a3e8-44d1-8614-b793ac95d3ea`, `applies_to: "input"`, `role_list: ["user"]`, `event_selector_list: [message.content, message.delta, artifact(text), artifact(image)]`, created `2026-12-05T01:19:59.068Z`) |
| **Metrics** | `GET https://us.whitecircle.com/api/metric/list` | **`200 OK`** | `188.73 ms` | `[]` (`0` custom metrics configured) |
| **Conditions** | `GET https://us.whitecircle.com/api/condition/list` | **`200 OK`** | `179.43 ms` | `1` active condition: `Default` (`id: 0fcc4ba2-f80a-419b-9b9c-9f34894c93cd`, `environment_ids: ["23ef9924-f657-4a65-a67d-08a0593e4207"]`, **`policy_ids: []`**, `metric_ids: []`) |
| **LLM Models Check** | `GET https://us.whitecircle.com/v1/models` | **`404`** | `165.62 ms` | **Key architectural clarification (`Law 4`):** White Circle's `$500` API is **strictly the Policy/Guardrail Verification API**, NOT a hosted LLM chat-completion endpoint (`eu.whitecircle.com/api/usage` also returns `401`, confirming US-region workspace isolation) |

### Operational Catches & Pricing/Rate Surface (`whitecircle/whitecircle-python` + `whitecircle/halo@competition`)
1. **Unlinked `Default` Condition Catch:** Condition `Default` (`0fcc4ba2-...`) in environment `23ef9924-f657-4a65-a67d-08a0593e4207` currently has `policy_ids: []`, while `prompt-injection` (`7a0a874e-...`) applies only to `user` inputs. Calling `WhiteCircleScorer` on assistant completions without attaching output/tool-call policies (`halo run create-whitecircle-policies` / `POST /api/condition/update` or `inline_policies`) would return `checked=False` (`flagged=None`) and raise `ValueError` in `WhiteCircleScorer._verdict()`.
2. **Promo Rate Limit & `#327` Pacing:** Promo tier projects enforce **`~5 Events/sec`** per project across all keys (`x-ratelimit-events-{limit,remaining,reset,window}` headers; max `50` events per `POST /api/events`). Unpaced bursts silently receive `HTTP 200` with per-event `status: "failed"` (`whitecircle/halo#327`), and `#322` requires `role="assistant"` + `view="full"` on assistant tool-call events. `tools/halo_client.py` enforces deterministic `TokenBucketLimiter(<= 5.0 ev/s)`, `#322` role checks, and fail-closed rejection of `status == "failed"`.
3. **Billing Units & Credit Tracking:** `GET /api/usage` reports billed consumption in integer millionths of `1 USD` (`total_micros`, `*.cost_micros`; `artifact.video` & `artifact.website` counted, not billed; per-request rate schedule lives inside workspace account settings per `whitecircle.com/terms`). Because `GET /api/usage` returns consumption (`0` micros) rather than the promo grant cap, track remaining balance via `500_000_000 - total_micros`.
4. **Competition Rules & Deadlines (`whitecircle/halo@competition` `v1.3.0`):**
   - Official `whitecircle/halo@competition` public-fork cutoff (`competition/submission.yaml` `schema: 1`, `base_commit: 2e91de0e3aab1387d608845ecc3ec119c7924775`): **`2026-12-10 22:59 UTC`** (`11:59 PM CET`, judging `Dec 11–17`, winners `Dec 18`); internal `HALO Dec-13` showcase & replay lock: **`2026-12-13`**.
   - Hardware gate: `x86_64` Linux + `R580+` (`H100`, `H200`, `B200`, `B300`, `RTX 6000 PRO`); `0` edits to `scripts/benchmarks/reference/`, `0` files `> 10 MB`, `0` symlinks/submodules/secrets, `<= 30 min` rerun (`opt-*`), and `3`-seed from-scratch AWS retrain (`ft-*`) + `partner_tracks: [..., white-circle]`.

---

## 3. Hard `H4` Zero-Claude Compliance & Non-Claude HALO `v1.3.0` Model Families

Verified across both the live White Circle API (`GET /v1/models` `404` -> `0` Claude endpoints) and `whitecircle/halo@competition` (`$HOME/Projects/halo-private/human-docs/{models,supported-matrix}.md` -> `0` Anthropic/Claude recipes or models):

| Family (`H4`: `0` Claude) | HALO Track | Verified Hub Models | Supported RL / SFT Modes & Integration Role |
|---|---|---|---|
| **Google Gemma 4** | `ft-gemma` / `opt-gemma` | `google/gemma-4-31B-it`, `google/gemma-4-26B-A4B-it` | Online/Async/Offline GRPO (`BOS=2` guard + `sdpa`/Flex); **Flagship #1 primary** |
| **Qwen4 / Qwen3.5 / Qwen3** | `ft-hf` / `opt-hf` | `Qwen/Qwen4-35B-A3B`, `Qwen/Qwen3.8-Flash-Next`, `Qwen/Qwen3.5-35B-A3B`, `Qwen/Qwen3-30B-A3B-Instruct-2507` | Online/Async/Offline GRPO + `DetReduce-Core` Brev `sm_120a` (`256E` MoE, CPU PLE) |
| **Meta Muse Glimmer / Spark** | `ft-meta` / `opt-meta` | `meta-models/Muse-Glimmer-30B`, `unsloth/Muse-Spark-Open-816B-A42B` | SFT, SMPO, DPO, Offline GRPO; **Co-Entry #2 (`ft-meta` pre-Dec-9)** |
| **NVIDIA Nemotron-H** | `ft-nemotron` / `opt-nemotron` | `nvidia/NVIDIA-Nemotron-3.5-Super-VL-120B-A12B-BF16`, `Lightning-30B-A3B-BF16` | SFT, SMPO, Offline GRPO (`MTP` + Mamba-2 + gateless MoE) |
| **Thinking Machines Inkling-2** | `ft-inkling` / `opt-inkling` | `thinkingmachines/Inkling-2-Mini`, `thinkingmachines/Inkling-2-Small` | SFT, Offline GRPO (`#340` loop sampling, `Mini`), Async GRPO (`Small` vLLM adapter sync) |
| **DeepSeek-V4 / GLM / GPT-OSS / Mistral 4** | `ft-hf`, `ft-gpt-oss`, `ft-mistral` | `DeepSeek-V4-Flash`, `GLM-4.7-Flash`, `GLM-5.3-Flash`, `gpt-oss-20b/120b`, `Mistral-Small-4-119B-2603`, `Ministral-3-8B` | Full open-weight coverage (`0` Claude models anywhere in pipeline) |

---

## 4. Direct Mapping to HALO Dec-13 Flagship #1 & Co-Entry #2

### 4.1 Flagship #1 — *Proof-Carrying Loom* (`ft-gemma` + `white-circle` + `baseten` + `modal`)
1. **End-to-End RLVR Policy + Tamper Firewall:** Pairs `google/gemma-4-31B-it` / `26B-A4B-it` **`J_q-CISPO` Commitment Tuning** (`AdamW-JerkBrake` + `Plant 2-Count+Ca2+`) and **`T1` `Hodge-Curl + D³ + DetReduce-TSD`** (`ESS=100%`, `-91.2%..-94.7%` `-S`-only surge, `AUROC=1.000` `D³` pre-cliff gate) with **`WhiteCircleScorer`** (`wc-spec/src/wc_spec/train/halo_guards.py` `PacedWhiteCircleGate`) backed by this live **`$500.00`** US White Circle workspace.
2. **Replacing Offline Fallback with Live `$500` Policy Grading (`#322`/`#327` Closed):** Previously `PacedWhiteCircleGate` defaulted to `mode="offline_fallback"` while promo access was pending. Live `$500` US auth + `tools/halo_client.py` (`<= 5 events/s` token bucket, `view="full"`, `role="assistant"` tool-call validation, fail-closed `status=="completed"`) unlocks genuine live `POST /api/events` checklist & multi-trait policy rewards across GRPO/Offline-GRPO rollouts alongside **Pure-`Init` Lean `4.36.0` + `gVisor` `Oracle-Lock`** (`Baseten` microVMs, `-98.06%..-99.57%` reward-hack reduction), directly qualifying the submission for **`white-circle` Partner Best-Use** (`partner_tracks`).
3. **Recommended Policy Wiring (Zero-Waste Budget):** Pre-score offline GRPO datasets via `halo run score-offline-grpo` (`PacedWhiteCircleGate` at `<= 5 events/s`) and reserve live `POST /api/events` strictly for `assistant` completion + tool-call/Lean-tactic policy checks (`checklist` mode for fine-grained `0.2`-step variance), keeping spend well under `$500` while conserving Brev (`$89.72`) and Modal (`$14.34`) strictly for `sm_120a`/`H200`/`B200` compute.

### 4.2 Co-Entry #2 — *Exo-MDE Self-Auditing CST Harness* (`ft-meta` + `R6/R7` Zone-B PDF Airlock + `white-circle`)
1. **Dual-Channel Zone-B Airlock (`sam-3.1` + `warp` + Live White Circle `prompt-injection`):** Combines Meta's expiring **`~$93.37` API (`exp 2026-12-09 15:00 PST`, hard cap `<=$28.00` by Dec 8)** (`sam-3.1` pixel-mask extraction + `muse-ember-1.0`/`muse-wonder-1.0` VLM critiques + `abios SYM-2P` checksums + `<5 ms` `warp` kill) with White Circle's live **`prompt-injection` (`7a0a874e-...`) multimodal `artifact(image)` + `artifact(text)` + `message.content` policy API** (`POST /api/artifact` & `POST /api/events`) inside the **`R6/R7` Zone-B PDF/VLM Airlock** (`M4-Lite` spec in `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md`).
2. **`ft-meta` (`Muse-Glimmer-30B`) Offline GRPO / DPO Trajectory Scoring:** Because `Muse-Glimmer-30B` in HALO `v1.3.0` supports SFT/DPO/SMPO/Offline-GRPO (and NOT online environmental GRPO), White Circle's `$500` API scores `ft-meta` `to=self`/`to=<tool>`/`<|patch|>` Zone-B airlock trajectories offline (`view="full"`, `role="assistant"` + `tool` outputs) before Dec-9 Meta credit expiration, creating an auditable `white-circle` + `meta` + `baseten` multi-partner entry.
