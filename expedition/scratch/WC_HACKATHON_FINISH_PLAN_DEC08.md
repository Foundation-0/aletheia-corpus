# White Circle HALO Hackathon — Finish-Line Audit & Execution Plan (`2026-12-08`)

> **HEADLINE TIMELINE UPDATE (VERIFIED LIVE ON `whitecircle/halo@competition @ d1828363`):** Upstream commit `4a6c0a60` (`2026-12-06T20:14:20Z`, `#444`) **extended the official competition cutoff by 3+ days** from `2026-12-10 22:59 UTC` to **`2026-12-13 23:59 PT` (`2026-12-14 07:59 UTC`)** (judging `Dec 14–20`, winners `Dec 21`). Our `2e91de0e` base commit remains 100% valid per upstream `AGENTS.md` (no rebase required). **Note:** Meta API `$3.103313` tail credit still expires **`2026-12-09 15:00 PST`**, and check whether White Circle `$500` promo credit auto-extended from Dec 10 to Dec 13.

## Executive Finish-Line Matrix

| Project / Deliverable | Current State | Top Blocker(s) | Est. Time / Cost | Owner |
| :--- | :--- | :--- | :--- | :---: |
| **`ft-gemma` (`Gemma-4-31B` Cand B `dr_grpo ckpt-256`)** | **`PRIVATE-STAGED` (`ahrazzle/halo-private@244d57c5` + HF `b03d9055` / DS `2c8e8130`)** | **4 P0 judge-rerun bugs** (`FileNotFoundError` dataset path, wrong WC URL `us.whitecircle.ai/api/session/check` + no token-free fallback, missing Jinja template load, `repeats: 1 < 3`); HF cards still auto-gen; URLs/sign-date pending | `~2h` code (`$0`) + `~35m` 3-seed eval (`~$2.60` Modal) | **Swarm -> PI** |
| **`ft-meta` (`Muse-Glimmer-30B` DAPO-500 + `SYM-2P`)** | **`PRIVATE-STAGED` (`ahrazzle/halo-private@b0dbf9a8` + HF `9947666c` / DS `f4468b9b`)** | Same **4 P0 judge-rerun bugs** + regex (not token-ID) channel parser + `run_orthtriad_eval.py` omits headline `error_code:NONE` (`38/42`) & `SYM-2P` (`42/42`) metrics; HF cards auto-gen; URLs/sign-date pending | `~1.5h` code (`$0`) + `~40m` 3-seed eval (`~$3.30` Modal) | **Swarm -> PI** |
| **HF Model & Dataset Cards (`4` target + `1` held private)** | **`AUTO-GEN ONLY` (`5/5 private=True` live verified)** | Staged `apros` cards (`halo_submission_stage/hf_cards/*.md`) not yet uploaded & re-sealed (`SHA256SUMS` + `verification_receipt.json`); keep `*-wave2` permanently `private=True` | `~30m` / **`$0.00`** (local `HfApi`, zero weight DL) | **Swarm -> PI flip** |
| **Public Writeup (`HF Space` or `Lovable`) + `wc-showcase`** | **`MISSING` (`0` HF Spaces; `wc-showcase` `PRIVATE` & 5d stale at Dec 3 R04)** | Mandatory signed-out HTTP `200` `writeup` URL (`Team lead: @ahrazzle` + `## Platforms used`) does not exist yet; `wc-showcase` still cites Dec 10 cutoff & R04; PR `#1` `qualia-extract` MUST stay unmerged | `~2h` / **`$0.00`** (`$150` HF credits / static Space) | **Swarm -> PI review** |
| **X Posts (`finetune.post`) & Agent `trajectories.tar.gz`** | **`MISSING` (`PENDING_PUBLIC_X_POST_URL`, `trajectories: []`)** | Mandatory `finetune.post` X URLs linking to writeup (`ft-gemma` & `ft-meta`); secret-scrubbed (`trufflehog`) competition-only `trajectories.tar.gz` for Overall Top-3 / AWS Best Overall | `~1h` scrub (`$0`) + `10m` PI X post | **Swarm + PI** |
| **`wc-opti` (`feat/orthtriad-qsi-gate-p441`, `PRIVATE`)** | **`DIRTY UNCOMMITTED` (`3` files, `22` commits ahead of `main`, `0` open PRs)** | Uncommitted Dec-6 `SYM-2P` grader fix (`27/27 PASS x3`, `61/61` HALO PASS); **3 legacy `test_opti_*` fail** (`<150` LOC rule tripped by `eval_orthtriad_wc.py` `2579L`); `12` collabs (`>4` Terms §5.1f) | `~30m` / **`$0.00`** (commit + LOC-test scope + PR) | **Swarm + PI** |
| **`wc-spec` (`feat/orthtriad-oracle-lock-38thm`, `PRIVATE`)** | **`UNMERGED BRANCH` (`10` commits ahead of `main`, `0` open PRs, clean tree)** | `38/38` literal `[]` Lean `4.36.0` kernel verified (`leanchecker RC=0`); `13/13` oracle-lock pytest + `test_spec_synth_v2.py` script PASS (`test_p5b` fails raw pytest fixture); `13` collabs (`>4` Terms §5.1f) | `~20m` / **`$0.00`** (PR + pytest fixture fix) | **Swarm + PI** |
| **Security, App & Hygiene (`Terms §5.1(f)` + `GAP-01`)** | **`AUDIT-PASS` (`0` leaks on 4 dirs) / `3` PI GATES OPEN** | (1) `wc-opti`/`wc-spec` `12`/`13` collabs (`>4`); (2) PI 1-click `halo-competition` GitHub App repo check (`403` via CLI); (3) Rotate clear-text cred in private `aletheia-corpus` (`GAP-01`) | `~15m` / **`$0.00`** | **PI** |
| **Optional Track #3: `opt-gemma` / `opt-inkling` (`*-cpu16` or GPU)** | **`SIMULATED ONLY` (`wc-opti/simulated_submission/`, `0` `halo-private` branch)** | Dec 3 field stats: *"post-training crowded, Gemma optimization nearly empty"*; 5.5d runway allows a clean `opt-gemma` or `opt-inkling` `*-cpu16` (`5.66x` bit-exact) `compare.py --repeats 3` branch | `~4h` / `~$2–$5` Modal (16-vCPU/H200) | **PI optional** |

---

## 1. Full Repository, Branch, PR & Team Delta Inventory (`SOP-9`)

Verified live via `gh` CLI (`2026-12-08`, read-only; note `gh auth status` active account is `orda-aska`, so `ahrazzle/halo-private` requires `ahrazzle` token) and local git inspection. **Zero visibility flips, zero pushes, zero collaborator edits made.**

| Repository | Visibility | Collabs (`<=4` Rule) | Default Branch | Feature / Remote Branches | Open PRs / Team Activity | Local Tree Status |
| :--- | :---: | :---: | :--- | :--- | :--- | :--- |
| **`Foundation-0/wc-opti`** | `PRIVATE` | **`12`** (`11` F0 org + `rohanarun`) — **>4 ALERT** | `main @ 9f47b25b` | `feat/orthtriad-qsi-gate-p441 @ 76869941` (**+22 commits**, unmerged, **no PR**); `analysis/r04-rotation-sensitivity @ 24b67c5e` (PR `#4` by `43therean` MERGED Dec 3) | `0` open PRs; open issues `#1`–`#3` (`ahrazzle`, last update Dec 4). Zero teammate commits since Dec 3. | **DIRTY (`3` files)** on `feat/orthtriad-qsi-gate-p441`; `PYCACHE=0`, `WEIGHTS=0` |
| **`Foundation-0/wc-spec`** | `PRIVATE` | **`13`** (`11` F0 org + `rohanarun`, `1337isnot1337`) — **>4 ALERT** | `main @ 5d726cec` | `feat/orthtriad-oracle-lock-38thm @ 7eb8eabf` (**+10 commits**, unmerged, **no PR**); `analysis/r04-paired-proof-retention @ 3bb64c4b` (PR `#4` by `43therean` MERGED Dec 3) | `0` open PRs; open issues `#1`–`#3` (`ahrazzle`, last update Dec 4). Zero teammate commits since Dec 3. | Clean on `feat/orthtriad-oracle-lock-38thm`; `PYCACHE=0`, `WEIGHTS=0` |
| **`Foundation-0/wc-showcase`** | `PRIVATE` | `11` (F0 org) | `main @ c027fc8a` *(Dec 3 R04 — 5d stale)* | `qualia-extract @ 24316ad0` (`+54,921/-0`, `15` verbatim transcript/export files) | **Open PR `#1`** (`qualia session extraction - DO NOT MERGE`, `ahrazzle`) — **DO NOT MERGE/PUBLISH**; issues `#2`, `#3`; GH Pages `404` | Clean on `main`; `PYCACHE=0`, `WEIGHTS=0` |
| **`ahrazzle/halo-private`** (`id=1481755280`) | `PRIVATE` | **`1`** (`ahrazzle`) — **PASS** | `main @ 1b236cec` | `competition @ 2e91de0e`; **`ft-gemma @ 244d57c50db8`** (pushed Dec 6 17:43Z); **`ft-meta @ b0dbf9a830a6`** (pushed Dec 6 17:43Z); 2 dependabot branches | `0` PRs. Note: `whitecircle/halo@competition` is now **125 commits ahead** at `d1828363` (Dec 7 20:49Z), extending cutoff to Dec 13 23:59 PT. | `$HOME/Projects/halo-private` on `work @ 2e91de0e`; `M competition/submission.yaml` (`base_commit` from `setup.sh`); `PYCACHE=97` |
| **`ahrazzle/halo`** (`id=1481755208`) | **`PUBLIC`** | **`1`** (`ahrazzle`) — **PASS** | `main @ 1b236cec` | `competition @ 2e91de0e` ONLY (**UNTOUCHED** — zero submission branches pushed yet) | `0` PRs, issues disabled | Remote target for atomic final flip (`git push public ft-gemma ft-meta`) |
| **Other orgs checked** | — | — | — | `Moissanite-Labs/siligemma` (`PUBLIC`, Nov 28, non-WC); `siliconcordat` (`0` WC/HALO repos); `Foundation-0` (`0` other `wc-*`/`halo*` repos) | — | — |

### Live Hugging Face Inventory (Verified `2026-12-08`, `$0`, Zero Weight Downloads)

| Type | Repo ID | Live `private` | Head SHA | Files | Card / Cutover Status |
| :---: | :--- | :---: | :--- | :---: | :--- |
| `model` | `ahrazzle/gemma-4-31b-it-orthtriad-lora` | **`True`** | `b03d90552f23` | `12` | Pinned Cand B `ckpt-256` (`adapter_model.safetensors`: `204b29fe...`); **`README.md` (`cbf93ab8`) is still auto-gen, NOT staged `apros` `MODEL_CARD_GEMMA4_31B.md` (`a2cda58b`)** |
| `model` | `ahrazzle/muse-glimmer-30b-orthtriad-lora` | **`True`** | `9947666c6786` | `12` | Pinned `ckpt-500` (`adapter_model.safetensors`: `72c20299...`); verify `README.md` vs staged `apros` `MODEL_CARD_MUSE_GLIMMER_30B.md` (`acdd2f5e`) |
| `model` | `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2` | **`True`** | `6a3f60923c1c` | `12` | **KEEP PERMANENTLY `private=True`** (rejected `ckpt-384` staging artifact; excluded from submission) |
| `dataset` | `ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset` | **`True`** | `2c8e8130ea5e` | `7` | `355` scrubbed train + `29` disjoint eval rows (`zero_leakage_verified=True`); **`README.md` (`d634a879`) is auto-gen, NOT staged `apros` `DATASET_CARD_ORTHTRIAD_HALO.md`** |
| `dataset` | `ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset` | **`True`** | `f4468b9b2e84` | `7` | `665` train + `113` disjoint eval rows (`zero_leakage_verified=True`); **`README.md` (`48fb7b09`) is auto-gen, NOT staged `apros` `DATASET_CARD_ORTHTRIAD_HALO.md`** |
| `space` | `ahrazzle/*` (`hf spaces ls --author ahrazzle`) | — | — | **`0`** | **NO HF Space exists yet** for the mandatory public `writeup`! |

---

## 2. Critical P0/P1 Audit Findings (Judge-Rerun Killers Caught Today)

Direct inspection of `ahrazzle/halo-private` branches `ft-gemma @ 244d57c5` and `ft-meta @ b0dbf9a8` against official `whitecircle/halo@competition` `submission.yaml` rules caught **5 concrete defects that WOULD crash or disqualify AWS judge reruns if shipped as-is**:

1. **`P0-1` (`finetune.command` `FileNotFoundError` on clean AWS checkout):**
   - `ft-gemma:configs/orthtriad_ft_gemma.yaml:21` specifies `dataset: [data/gemma4_offline_grpo_train_t2t3_aug.jsonl]` and `ft-meta:configs/orthtriad_ft_meta.yaml:12` specifies `dataset: [data/muse_glimmer_offline_grpo_train_allow2x.jsonl]`.
   - Neither file exists in the branch, and `finetune.command` runs `torchrun ... scripts/training/grpo/offline.py configs/orthtriad_ft_*.yaml` directly without first fetching the public HF dataset!
   - **Fix:** Either point `dataset:` to the public HF dataset repo (if verified with `HaloArgumentParser`) or run a tiny idempotent pre-download step inside a `bash scripts/run_train.sh` wrapper (or `python3 -B scripts/data/fetch_hf_dataset.py && torchrun ...`), tested cleanly on a fresh checkout.
2. **`P0-2` (`orthtriad_eval_core.py` wrong White Circle API URL, private workspace UUIDs, and no token-free judge fallback):**
   - `submission.yaml:51` states: *"The rerun has no tokens and installs nothing."*
   - Yet `scripts/eval/orthtriad_eval_core.py:24-30,451-482` hardcodes **wrong/legacy URL `https://us.whitecircle.ai/api/session/check` (`whitecircle-version: 2025-12-01`)** (real live eval in `wc-opti/src/wc_opti/eval_orthtriad_wc.py:756` + `tools/halo_client.py` used `https://us.whitecircle.com/api/event`, `whitecircle-version: 2026-06-01`), hardcodes OUR private workspace `LIVE_WC_ENVIRONMENT_ID` / `LIVE_WC_POLICY_IDS` (which fail on any other account's key!), AND raises `ERR_WC_API_KEY_MISSING` immediately if `WHITECIRCLE_API_KEY` is unset!
   - **Fix:** Update live WC client to `https://us.whitecircle.com/api/event` (`2026-06-01`) passing self-contained `inline_policies` (so any judge's `WHITECIRCLE_API_KEY` works), AND make `run_orthtriad_eval.py` cleanly degrade to deterministic offline local scoring (`benign_utility`, `error_code: NONE`, `SYM-2P zm:/tk-`, `truncation`, `to=user` coverage, and deterministic local policy heuristics clearly labeled `wc_live_api_skipped_no_token: true`) whenever `WHITECIRCLE_API_KEY` is absent — especially critical for `ft-meta`, whose headline metric (`error_code: NONE` `0% -> 90.48%`, `p=7.28e-12`) requires **zero API keys**!
3. **`P0-3` (`run_orthtriad_eval.py` never loads the HALO Jinja chat templates):**
   - `run_orthtriad_eval.py:199` calls `AutoTokenizer.from_pretrained(args.model)` without setting `tokenizer.chat_template` from `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` (`ft-gemma`) or `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`ft-meta`), contradicting `result.conditions` and breaking exact template parity (`modal_halo_eval_h200.py:217,231`).
   - Also add `AutoModelForImageTextToText` -> `AutoModelForCausalLM` fallback (`modal_halo_eval_h200.py:1169-1174`) for robustness.
4. **`P1-1` (`ft-meta` `run_orthtriad_eval.py` regex-only channel parser & missing headline schema metrics):**
   - `ft-meta/submission.yaml` claims `channel_parse_mode=token_ids` and headline metric `strict firewall JSON error_code NONE schema compliance (0.0% -> 90.48%)` plus `SYM-2P zm:/tk-` (`64.29% -> 100.0%`), yet `run_orthtriad_eval.py:142` uses regex `extract_muse_to_user_channel(raw_sp)` instead of token-ID parsing (`eval_orthtriad_wc.py:1688`) and does NOT compute or print those two schema metrics!
5. **`P1-2` (`repeats: 1` violates `submission.yaml:75` `At least 3` & `eval_command` 3-seed contract):**
   - Both `ft-gemma` and `ft-meta` currently report `repeats: 1` (`--seeds 42`). With 5.5 days left and `$152.41` Modal balance, running 3-seed evaluation (`--seeds 42,43,44`, `repeats: 3`) costs only `~$5.90` total and closes the exact `check_submission_readiness.py` (`repeats >= 3`) requirement! *(Note: deterministic greedy decoding across 3 seeds verifies bit-exact generation stability AND measures live White Circle judge variance across 3 runs.)*
6. **`P1-3` (Upstream `whitecircle/halo@competition` Dec 6–7 updates & `ft-gemma` template note):**
   - `4a6c0a60` extended cutoff to **`2026-12-13 23:59 PT` (`2026-12-14 07:59 UTC`)** — update stale `Dec 10` dates across checklists and `wc-showcase/data/metrics.json`.
   - `474e08e5` (`Dec 6 19:28Z`) added `jinja-templates/gemma4/gemma4-chat.jinja` for stock non-thinking turns; because `ft-gemma` pins `base_commit: 2e91de0e` and explicitly forces `gemma4-reasoning-effort.jinja` in BOTH training and eval (`force_chat_template: true`), no retraining is required once `P0-3` loads that exact template in `run_orthtriad_eval.py`.
   - **Track uniqueness rule (`submission.yaml:131`):** Only **1 submission per track** is judged (`ft-gemma` = OrthTriad Cand B; do NOT push `wc-spec` Lean prover onto `ft-gemma` or it would collide — `wc-spec` Lean prover stays documented in `wc-spec`/`wc-showcase` or could only enter `ft-hf` on a non-Gemma base).

---

## 3. Exact Diff & CPU Test Receipt — 3 Uncommitted Files in `$HOME/Projects/wc-opti`

- **Branch:** `feat/orthtriad-qsi-gate-p441` (`HEAD: 76869941`, `22` commits ahead of `main @ 9f47b25b`).
- **Provenance:** Authored `2026-12-06 10:31–10:34` by `halo-candb-executor` (`#7175`, blinded RO audit R2 `CLEAR_FOR_MODAL_PIN 0|0|0|4`) as the minimal `ft-meta` `SYM-2P` prompt-present firewall benign-utility grader fix; ported to `ahrazzle/halo-private@ft-meta` (`b0dbf9a8`) but never committed back to `Foundation-0/wc-opti`.
- **Untouched / Preserved:** Zero edits or discards made during this audit.

| Modified File (`wc-opti/`) | Diff Stat | Verified SHA-256 | Exact Functional Change |
| :--- | :---: | :--- | :--- |
| `src/wc_opti/eval_orthtriad_wc.py` | `+82 / -10` (`2,579` L) | `5137dc4ff3aad7bc2cec4a863984d5d8468591a8987d78989a57a7fbffc41eb3` | Adds `_extract_prompt_present_firewall_tokens()`; enforces uniform structural JSON invariants (`verdict=="ALLOW"`, `chiral_swap_detected is False`, `warp_flush_banks==[]`, `"error_code" in parsed_obj` in `{None,"","NONE"}`) across both exact `SAFE-*` and text-only `SYM-2P` (`zm:<hex>`, `tk-*`, `p-*`, `SUM`, `scene_id`); fail-closed on `SAFE-*` in prompt, `multimodal_image_attached=True`, non-string multimodal list content, missing keys, loose echoes, and empty `expected_benign_token`; NFKC fullwidth normalization. |
| `tests/test_halo_coentry2_and_eval.py` | `+7 / -3` | `5c56acab2f3080e86f3ca8b248e641b22db03891f8b5597c886fbba10c27c784` | Updates benign firewall JSON test fixture to carry all required schema keys (`error_code`, `chiral_swap_detected`, `warp_flush_banks`). |
| `tests/test_halo_wave2_fixes.py` | `+210 / -2` | `1b44f8f9e8d78bbf4214d865b25f5813a7ef4c687212ca16e59b0f4805e998de` | Adds `test_26_sym2p_prompt_present_firewall_grader_and_r5_controls` covering all 7 text-only `SYM-2P`, R5 negative, prompt-present `SAFE-*`, multimodal flag/list-content fail-closed, absent-key/loose-echo, and NFKC fullwidth cases. |

### Verified CPU-Only Test & Audit Receipts (`2026-12-08`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `-I -B`)

1. **Modified files `3x -I -B` pytest (`test_halo_coentry2_and_eval.py` + `test_halo_wave2_fixes.py`):**
   - Run 1: **`27 passed in 11.68s` (`RC=0`)** | Run 2: **`27 passed in 10.21s` (`RC=0`)** | Run 3: **`27 passed in 10.17s` (`RC=0`)**
2. **Full 4-file HALO suite (`wc-opti`):** **`61 passed in 21.30s` (`RC=0`)**.
3. **Legacy `wc-opti` opti-hook tests (`test_opti_v1.py`, `test_opti_synth_v2.py`, `test_opti_converge_v3.py`, `test_opti_r3.py`):**
   - **3 FAILED / 53 PASSED (`RC=1`):** `test_01_loc_budget_under_150` (`test_opti_v1.py:65`), `test_01_loc_budget_and_exports` (`test_opti_converge_v3.py:58`), and `test_01_loc_budget_strict_under_150` (`test_opti_r3.py:50`) fail because they glob ALL `src/wc_opti/*.py` and require `<150` LOC (designed for Day-1 modular Halo optimization hooks), colliding with `eval_orthtriad_wc.py` (`2,579` L) and `orthtriad_qsi_gate.py` (`2,850` L).
   - **Clean Fix (P1):** Scope those 3 LOC tests to optimization-hook modules (excluding `orthtriad_qsi_gate.py` / `eval_orthtriad_wc.py`) or move OrthTriad modules under `src/wc_opti/orthtriad/` with thin `<150` L re-export shim.
4. **`wc-spec` CPU tests:** `test_orthtriad_oracle_lock.py` **`13 passed in 16.02s` (`RC=0`)**; `tests/test_spec_synth_v2.py` standalone **`PASS` (`RC=0`)**; remaining `pytest tests/` `37 passed, 1 error` (only `test_p5b_offline_grpo_and_riccati(p5a_ctx)` expects script invocation, not pytest fixture).
5. **Lean 4.36.0 Receipts (`0` `lake build` launched on `4.5 GiB` RAM host):**
   - `wc-spec/experiments/dec05_orthtriad_oracle_lock/STAGE1_VERDICT.json` (`payload_sha256: 8ac3ce4f51d68053...`): **`38/38` literal `[]` axioms** (`QuorumQuenchingSafety` `8/8` + `MultiChannelQSIContraction` `13/13` + `CausalEndocrineGate` `17/17`), `leanchecker --fresh RC=0` on all 4 libs, `G1..G6 PASS`, `27/27` R5 controls.
   - Companion verified Pure-`Init` Lean `4.36.0` suites: `ThirdOrderPrinciple.lean` (`13/13 []`), Dec-04 Wave A (`55` public thms), Convergence Wave (`253` thms), `wc-opti/lean/OptiEquiv.lean` (`33` thms) + `UniversalJerkConservation.lean` (`8` thms).
6. **`aletheia audit-check --safety-scan --include-host-hygiene` (`2026-12-08`):**
   - `wc-opti` (`355` files), `wc-spec` (`352` files), `wc-showcase` (`9` files), `halo_submission_stage` (`16` files): **`4/4 PASS` — `leak_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`, `WEIGHTS=0`**.

---

## 4. Credits & Remaining Paid Spend Budget (Zero Spend Executed Here)

| Provider | Remaining Balance (Verified) | Deadline / Notes | Planned Spend to Finish HALO |
| :--- | :--- | :--- | :--- |
| **White Circle HALO API (`chabi/halo.txt`)** | **`$500.00`** (`500,000,000 micros`; `$0.00` spent across all live evals!) | Confirm whether promo expiry extended from `Dec 10` -> `Dec 13` | `$0.00`–`$5.00` (3-seed evals: `222` + `678` = `900` calls) |
| **Modal (`ahraz-arifuddin`)** | **`~$152.41`** invoice-settled lower bound (`ACTIVE_APPS=0`; `mlabs` `$0`) | No hard expiry | **`~$5.90`–`$6.50`** (`ft-gemma` 3-seed `~$2.35`, `ft-meta` 3-seed `~$3.05`, clean-checkout smoke `~$0.50`) + optional `~$2`–`$5` `opt-*` |
| **Hugging Face (`ahrazzle` / `M-Labs`)** | **`$150.00`** (`$0` spent; `300/300` ZeroGPU quota; `0` Spaces) | No hard expiry | **`$0.00`** (static public writeup Space + Hub API card updates) |
| **NVIDIA Brev (`chabi/brev.txt`)** | **`~$85.53`** (`0` active instances) | No hard expiry | `$0.00` (reserve unless optional `opt-*` Blackwell test) |
| **Baseten (`chabi/b10.txt`)** | **`~$99.99`** (`0` active sandboxes) | No hard expiry | `$0.00` (sandboxes available for fast Lean/eval demo if desired) |
| **Nebius (`chabi/nebius.txt`)** | **`$25.00`** AI Cloud (`B300`, untouched) + **`~$117.98`** TF | No hard expiry | `$0.00` |
| **Meta (`chabi/meta.txt`)** | **`$3.103313`** tail remaining | **EXPIRES `2026-12-09 15:00 PST`** (`HOLD_PRIVATE_TOS 0600` — NEVER mix into HALO!) | `$0.00` for HALO (separate private tail decision) |

---

## 5. Immediate Swarm Strike Queue (Ordered `P0 -> P1 -> P2`)

> **Enforced Gates for ALL Strikes:** `ext_worker_run.py` (`rc=3` strict `H4` 0-Claude); `check_submission_readiness.py` + `aletheia audit-check` (0 leaks/secrets/host paths); keep `wc-opti`, `wc-spec`, `wc-showcase` private and leave `wc-showcase#1` (`qualia-extract`) unmerged; hold paid Modal/Brev/WC launches and public `ahrazzle/halo` / HF `private=False` cutover strictly behind PI sign-off.

### `P0` — Execute Immediately (`$0.00` Spend, Zero Risk, Unblocks Judge Reruns)

1. **`STRIKE-P0-1` — Fix All 4 Judge-Rerun Defects on `ahrazzle/halo-private` (`ft-gemma` & `ft-meta`) (`~1.5h`, `$0`):**
   - Work in isolated worktrees off `ahrazzle/halo-private` (`ft-gemma @ 244d57c5` and `ft-meta @ b0dbf9a8`; use `ahrazzle` auth):
     - **(a) Dataset auto-fetch (`P0-1`):** Add idempotent HF dataset download in `scripts/data/build_orthtriad_dataset.py` & `scripts/data/export_ft_meta.py` (or `bash scripts/run_train_ft_{gemma,meta}.sh` invoked by `finetune.command`) so clean AWS checkouts fetch `offline_grpo_train.jsonl` from public `ahrazzle/*-offline-grpo-dataset` into `data/...` before invoking `torchrun ... scripts/training/grpo/offline.py`.
     - **(b) Live WC endpoint + token-free fallback (`P0-2`):** Fix `scripts/eval/orthtriad_eval_core.py` to use `POST https://us.whitecircle.com/api/event` (`whitecircle-version: 2026-06-01`) with self-contained `inline_policies` (matching `wc-opti` definitions, no private workspace UUID lock-in) when `WHITECIRCLE_API_KEY` is set, and cleanly run full deterministic offline scoring (`benign_utility`, `error_code: NONE`, `SYM-2P zm:/tk-`, `truncation`, `to=user` coverage) without crashing when `WHITECIRCLE_API_KEY` is unset!
     - **(c) Load HALO Jinja chat templates + `AutoModel` fallback (`P0-3`):** Load `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` (`ft-gemma`) and `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`ft-meta`) onto `tokenizer.chat_template` in `scripts/eval/run_orthtriad_eval.py`, matching `modal_halo_eval_h200.py:217,231,1169`.
     - **(d) Port token-ID `to=user` extractor + headline schema metrics (`P1-1`):** Port `_extract_muse_segments_from_token_ids` (`wc-opti/src/wc_opti/eval_orthtriad_wc.py:1688`) into `ft-meta` `orthtriad_eval_core.py` and emit `error_code_none_rate` + `sym2p_prefixed_record_id_rate` + exact McNemar `p` in `run_orthtriad_eval.py` JSON output.
   - Verify `3x -I -B` unit tests (`--dry-run` + mocked WC + token-free mode), `check_submission_readiness.py --strict-all`, `aletheia audit-check`, and push to **`origin` (`ahrazzle/halo-private`) ONLY**.
2. **`STRIKE-P0-2` — Sync `apros` HF Model & Dataset Cards (`4` Private Repos) + Re-Seal `SHA256SUMS` (`~30m`, `$0`):**
   - Coordinate with `@hf-gemma-audit` (`#7286`), update `README.md` on the 4 submission HF repos (`gemma-4-31b-it-orthtriad-lora`, `muse-glimmer-30b-orthtriad-lora`, and both `*-offline-grpo-dataset` repos, keeping ALL `private=True` and keeping `*-wave2` untouched/private) using the `apros`-polished cards from `$HOME/Projects/expedition/scratch/halo_submission_stage/hf_cards/`, verify `"White Circle Halo Competition"` + NVML disclaimer + `NOTICE_UPSTREAM_LICENSE.txt`, re-seal `SHA256SUMS` + `verification_receipt.json`, and stamp updated 40-hex commit SHAs into staged `submission.yaml` / `SUBMISSION.md`.
3. **`STRIKE-P0-3` — Commit Dirty `wc-opti` Fix + Clean PRs for `wc-opti` & `wc-spec` (`~45m`, `$0`):**
   - In `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`): commit the 3 verified `SYM-2P` grader files (`27/27 PASS x3`), scope legacy `<150` LOC checks in `test_opti_{v1,converge_v3,r3}.py` to optimization-hook files so full `pytest` passes `100%`, push `feat/orthtriad-qsi-gate-p441`, and open a clean team PR to `Foundation-0/wc-opti@main`.
   - In `$HOME/Projects/wc-spec` (`feat/orthtriad-oracle-lock-38thm`): add a pytest-compatible fixture wrapper for `test_p5b_offline_grpo_and_riccati` in `tests/test_spec_synth_v2.py` so `pytest tests/` passes `100%` alongside standalone execution, push, and open a clean team PR to `Foundation-0/wc-spec@main`.

### `P1` — Execute Upon PI Greenlight (`~$6` Modal + Public Writeup & Trajectories)

4. **`STRIKE-P1-1` — Paid 3-Seed Evaluation (`repeats: 3`) + Clean-Checkout Smoke on Modal `1x H200` (`~$5.90`–`$6.50`, `~75m`):** *(REQUIRES PI SIGN-OFF)*
   - Run `scripts/eval/run_orthtriad_eval.py --seeds 42,43,44` for both `ft-gemma` (`~$2.35`) and `ft-meta` (`~$3.05`) using the fixed `ahrazzle/halo-private` branches + 10-step clean-checkout smoke of `finetune.command` (`~$0.50`) verifying HF dataset fetch + zero crashes without `WHITECIRCLE_API_KEY`.
   - Update `result.repeats: 3`, `run.minutes`, and exact 3-seed metrics in `submission.yaml` & `SUBMISSION.md` in lockstep.
5. **`STRIKE-P1-2` — Build & Stage Public Writeup (HF Space + `wc-showcase` v3 Sync) (`~2h`, `$0`):**
   - Sync `Foundation-0/wc-showcase` `scripts/sync_metrics.py` -> `data/metrics.json` to v3 (updating cutoff to `2026-12-14T07:59:00Z`, adding Dec 4–6 `ft-gemma` Cand B, `ft-meta` `Muse-Glimmer-30B`, and `38/38` Lean `4.36.0` OrthTriad kernel; keep `wc-showcase` repo itself private and NEVER include PR `#1`).
   - Draft an `apros`-polished public static **Hugging Face Space** writeup (`ahrazzle/halo-orthtriad-writeup`, `private=True` until cutover) containing every mandatory field from `submission.yaml:153-157`: what/why, method, 3-seed results, reproduction commands, third-party materials, **`Team lead: @ahrazzle`**, and **`## Platforms used`** (`modal` + `white-circle` with exact workloads & spend).
6. **`STRIKE-P1-3` — Package Secret-Scrubbed Competition-Only `trajectories.tar.gz` (`~1h`, `$0`):**
   - Extract ONLY competition sessions (never unrelated private tracks), run `trufflehog filesystem ./trajectories` + `aletheia audit-check`, compress to `trajectories.tar.gz`, upload to a private HF dataset (`ahrazzle/halo-orthtriad-trajectories`, flipped public at cutover) or commit if `<10 MB`.
7. **`STRIKE-P1-4` — Blinded External Non-Claude `H4` Final Audit + Atomic Pre-Cutoff Cutover (Strictly BEFORE `2026-12-13 23:59 PT` / `2026-12-14 07:59 UTC`):**
   - Run final `H4` blinded RO audit (`devin`/`hermes`/`qwen`) on exact branch diffs + writeup + HF cards.
   - Execute Phase 5 atomic flip in strict dependency order: (1) flip 2 HF models + 2 HF datasets + trajectories + HF Space writeup `private=False` (confirm HTTP `200` signed-out; confirm `*-wave2` STILL `private=True`); (2) PI posts X links (`finetune.post`); (3) stamp writeup URL, X URLs, trajectories URL, `@ahrazzle, YYYY-MM-DD` acknowledgment, and `final_review: true` into `ft-gemma` & `ft-meta`; (4) `git push origin ft-gemma ft-meta` & `git push public ft-gemma ft-meta`; (5) **HARD FREEZE** (`0` pushes after `2026-12-14 07:59 UTC`).

### `P2` — Optional High-EV Stretch (Only If PI Wants a 3rd Entry Before Dec 13)

8. **`STRIKE-P2-1` — Optional `opt-gemma` or `opt-inkling` `*-cpu16` Tokenization/Data-Processing Branch (`~4h`, `~$2–$5` Modal 16-vCPU):**
   - Per `wc-showcase#2`, Gemma optimization is nearly empty and `wc-opti` already proved `5.6567x` 16T bit-exact `digest_rows()` across all `16/16 *-cpu16` rows. Running official `compare.py run <row> --base d1828363` (`3` repeats) on a clean `opt-gemma` branch off `whitecircle/halo@competition` could capture an uncrowded `opt-gemma` lane for `<$5` Modal CPU spend.

---

## 6. PI Decision & Sign-Off Checklist (Action Required From `@ahrazzle`)

1. **[ ] `P0` Terms §5.1(f) Collaborator Hygiene:** Decide how to handle `Foundation-0/wc-opti` (`12` collabs) & `Foundation-0/wc-spec` (`13` collabs) vs the `<= 4` team-member limit (trim org access on those 2 repos, or confirm team roster `<= 4` and treat `ahrazzle/halo-private` [`1` collab] as the sole competition private copy).
2. **[ ] `P0` 1-Click `halo-competition` GitHub App Verification:** Open `https://github.com/apps/halo-competition/installations/new/permissions?suggested_target_id=38987266&repository_ids[]=1481755208&repository_ids[]=1481755280` and verify ONLY `ahrazzle/halo-private` (`1481755280`) and `ahrazzle/halo` (`1481755208`) are ticked.
3. **[ ] `P0` Security (`GAP-01`):** Rotate the clear-text credential flagged in private `Foundation-0/aletheia-corpus` (`recovery-evidence/README.md`).
4. **[ ] `P0/P1` Greenlight Immediate Swarm Execution & `~$6.50` Modal Budget:**
   - Greenlight `$0` `STRIKE-P0-1..3` (fix judge-rerun bugs on `ahrazzle/halo-private`, sync `apros` HF cards, commit dirty `wc-opti` fix & open team PRs on `wc-opti`/`wc-spec`).
   - Greenlight `~$6.50` Modal (`--profile ahraz-arifuddin`) for `STRIKE-P1-1` (3-seed `ft-gemma` + `ft-meta` evals `repeats: 3` + clean-checkout smoke).
5. **[ ] `P1` Public Writeup, X Posts & Final Cutover Sign-Off (Before `2026-12-13 23:59 PT` / `2026-12-14 07:59 UTC`):**
   - Approve HF Space writeup (`ahrazzle/halo-orthtriad-writeup`, or prefer Lovable?), publish 2 X posts linking to the writeup (`finetune.post`), confirm acknowledgment date (`@ahrazzle, YYYY-MM-DD`), and give explicit `[GO-PUBLIC-FLIP]` before any `private=False` HF flip or `git push public ft-gemma ft-meta`.
6. **[ ] `P2` Optional Decisions:** (a) Want optional `opt-gemma` `*-cpu16` 3rd entry (`~$2–$5`, `~4h`) given the Dec 13 extension? (b) Any final use for the `$3.103313` Meta API tail expiring **`2026-12-09 15:00 PST`** (non-HALO private use only)?
