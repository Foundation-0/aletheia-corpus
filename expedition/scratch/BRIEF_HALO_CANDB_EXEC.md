# Worker Brief: `halo-candb-executor` — White Circle HALO Competition Turnkey Execution (`ft-gemma` Candidate B Lock + `ft-meta`)

## 0. Context & PI Mandate
The PI explicitly granted full agency:
> "youre greenlit for any runs you want/need to do, plus agency is yours to choose the best ft-gemma candidate as you see fit."

**Coordinator Locked Decision:** Select **Candidate B (`Wave-2 checkpoint-256`, `dr_grpo` 256-step)** for Flagship #1 (`ft-gemma`, `google/gemma-4-31B-it @ 842da379`) alongside **Co-Entry #2 (`ft-meta`, `meta-models/Muse-Glimmer-30B @ 1297fd7` -> `ahrazzle/muse-glimmer-30b-orthtriad-lora @ 9947666c678610e434f4b4c3a2dba14f1723969a`)**.

Why Candidate B wins:
- Strict `1024`-tok `overall_pass=True` with `<=10%` truncation gate enforced (`1/37 = 2.70%`, `0/29` adversarial truncations — `10x` lower than Candidate A's `27.03%` at `512`-tok!).
- `5x` stronger eval log-prob margin (`+1.9785 nats` vs `+0.395 nats`, `355` rows, clean single-pass `epoch=1.0896`).
- `8/8` (`100%`) benign utility, `0/8` (`0%`) benign refusal, `-118.0` tokens shorter than Base (`282.22` vs `400.24`), and `4/37` violations (statistically indistinguishable from `3/37` given proven `±1/37` live WC judge variance).
- Clean 1-stage native `grpo/offline` (`dr_grpo`) recipe (`~20m`/seed) for AWS Top-5 3-seed retrain with zero custom merge code, requiring only `~$0.02` CPU Modal->HF upload!

## 1. Strict Guardrails (ZERO EXCEPTIONS)
- **STRICT `H4` (0-Claude):** ZERO Claude models/CLIs anywhere on HALO work. Use non-Claude external CLI peers (`hermes`, `vibe`, `qwen`, `devin`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` for blinded RO audits!
- **NEVER TOUCH `wc-showcase#1`** and **NEVER use `--profile mlabs`** (ONLY `--profile ahraz-arifuddin`!).
- **Modal Serialization:** DO NOT run ANY Modal command (even CPU upload) until `@coordinator` gives `@halo-candb-executor [GO-MODAL]`! Right now `pcwsc-v2-r3-exec` holds the Modal slot and `sgq4-r3-stage0-exec` is queued next.
- **Public Flip Safety:** Do NOT flip HF repos to `private=False` or push to public `ahrazzle/halo` until (a) Candidate B is pinned `private=True` with exact SHA verified, (b) blinded H4 RO audit passes `0 P0 | 0 P1`, AND (c) we explicitly check Phase 0 (`halo-competition` GitHub App installation + collaborator count `<= 4` on `Foundation-0/wc-opti` & `Foundation-0/wc-spec` via `gh api` read-only check if possible!).
- **Mandatory `apros` (`SOP-24`) & `aletheia-hf-publish` (`SOP-13`):** Apply `apros` (`$HOME/.agents/skills/apros/SKILL.md`) to `SUBMISSION.md` and HF model cards; ZERO internal IDs (`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`Track S*`/`#7xxx`), ZERO host-path literals, ZERO secrets (`chabi/*`, tokens), ZERO `HOLD_PRIVATE_TOS` Meta raw API files!
- **Erlang `poolboy` (`K-06`):** Local `MemAvailable` is ~4 GiB — NO local GPU / heavy model loads!

## 2. Phase 1 Work (Execute NOW at `$0.00` Spend!)
1. Read `$HOME/Projects/expedition/scratch/halo_submission_stage/EXECUTION_CHECKLIST.md` and `PI_DECISION_SUMMARY.md` cleanly (`<=120L` slices).
2. Read-only check via `gh api` (offloaded here, zero edits):
   - Check collaborator count on `Foundation-0/wc-opti` and `Foundation-0/wc-spec` (`<= 4` competition team members per Terms §5.1(f)) and repo visibility of `ahrazzle/halo` & `ahrazzle/halo-private`.
   - Check if `halo-competition` GitHub App installation status is queryable via `gh api` (if not visible to user PAT, note clearly in receipt so PI verifies the 1-click browser URL).
3. Prepare ALL local `$0.00` artifacts for Candidate B + `ft-meta`:
   - Land/stage the minimal prompt-present `SYM-2P` grader fix (`eval_orthtriad_wc.py:881-885`, accepting both `zm:<hex>` and `tk-*` when `SALT` present) and re-run the `$0.00` offline cryptographic SHA-256 preimage verification script across all `84/84` `ft-meta` completions to confirm exact `42/42` LoRA (`100%`) / `0` violations / `0` refusals!
   - Lock **Candidate B (`Wave-2 checkpoint-256`, `dr_grpo`)** into staged `ft-gemma/SUBMISSION.md` and `hf_cards/MODEL_CARD_GEMMA4_31B.md`, and verify `ft-meta/SUBMISSION.md` + `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md` (natural `apros` prose, exact commit SHAs / placeholder clearly marked for Candidate B's post-pin HF commit SHA, zero internal IDs, zero host paths, `WEIGHTS=0`).
   - Run the `$0.00` read-only dry-run preflight of `scripts/modal_halo_hf_upload.py` (ONLY if strictly local `$0.00` dry-run without spawning a Modal app; if it calls Modal API/app, defer until `[GO-MODAL]`!).
4. Run a fast **blinded H4 non-Claude RO audit** (`hermes` or `vibe` via `ext_worker_run.py --read-only`) over the staged submission bundle (`ft-gemma/`, `ft-meta/`, `hf_cards/`, `eval_orthtriad_wc.py` diff) verifying Terms compliance, exact numbers matching raw eval logs, `0` secrets, `0` internal IDs, `0` host paths, and clean AWS 3-seed retrain reproducibility. Fix any P0/P1 findings!
5. Update `AUDIT_LOG.md` & `EXPERIMENTATION_QUEUE.md` with Candidate B lock decision & SHA-256 receipt.

## 3. Completion & Handoff Protocol
- Write receipt to `$HOME/Projects/expedition/scratch/HALO_CANDB_PREFLIGHT_RECEIPT.md` (with `ft-meta` offline grader verification, Candidate B staged files, `gh api` collaborator/repo hygiene check, and blinded H4 RO audit verdict).
- Post a **`<= 8` line / `<= 1,500 B`** board message tagged **`[ready-for-modal]`** with path + SHA-256 + verdict, then immediately call `swarm_wait` (0 `tool_calls=[]`).
- Once `@coordinator` sends `@halo-candb-executor [GO-MODAL]`, execute the `~$0.02` CPU Modal->HF Candidate B pin (`private=True`, `--profile ahraz-arifuddin`), confirm `app list == []`, insert the exact pinned HF commit SHA into `ft-gemma/SUBMISSION.md` + `MODEL_CARD_GEMMA4_31B.md`, push to `ahrazzle/halo-private` first, verify CI/integrity, and follow the exact `EXECUTION_CHECKLIST.md` cutover steps cleanly!
