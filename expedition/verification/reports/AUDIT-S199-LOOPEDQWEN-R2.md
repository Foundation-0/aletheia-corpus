# SOP-17 R2 External 2-CLI Adversarial Closure Audit Report — Track S199 (`EXP-Q95b` Outbound Form-A PR + `EXP-Q95` Inbound Prototype)

- **Audit Target:** `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` (`6` files) + `$HOME/.cache/p241-loopedqwen-pr/` branch `fix/checkpoint-compat-and-loop-guards` @ `82dc27cb73dad7cacac3c35dc78d35136264ba51` atop `jasontitus/loopedqwen` @ `e48b14fc6b1c3cde655e3220d226a5ef9baf93b8` (`15` modified files, `+3722/-545` lines; combined R2 snapshot manifest `cc2b5de735a62b4a343a27b5ed6e6e6e969c319b20e15528c9771dc39367177f`).
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`9986df65adfaf99c93d259298540ba85e076035db827442b0fcfca4752ebeb9d`): `verdict = STAGE1_CPU_PASS_R2_REMEDIATED_PENDING_EXTERNAL_AUDIT_AND_GPU_PARITY`, `external_pr_opened = false`, `r1_audit_closure.closed_count = 16/16`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `0` GPU/CUDA invocations, `0` multi-GB downloads, `0` external pushes, `track-s193*`/`track-s194*`/`epistemic_rag.sqlite` untouched), zero Claude models or CLIs, blind prompts (`0` model/vendor/tier/CLI/username strings inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s199_audit/r2` (`PYTHONDONTWRITEBYTECODE=1`, verified `TARGET_PARITY_OK=1`, deleted post-audit: `SNAP_DELETED=1`).
- **Combined Adjudicated R2 Disposition:** **`NEEDS-FIX (HOLD OUTBOUND PR)`** — **`HIGH=1, MED=3, LOW=3`** (`12/16` R1 findings fully **`CLOSED`**, `4/16` R1 items **`PARTIAL` / residual** with live-reproduced CPU defects; raw external CLIs: `muse`: **`NEEDS-FIX | HIGH=2 | MED=3 | LOW=1`**, `vibe`: **`PASS | HIGH=0 | MED=0 | LOW=0`**).
  - Outbound `torch.compile(fullgraph=True)` (`0.0` diff across guards, `LoopedQwen3_5Model.forward`, and `LoopedQwen4ExpModel.forward`), exact 32-state 4-quadrant $[16,11,4]$ $A_{16}$ trellis (`0` gaps / `max_gap=1.998e-15` across `710` random/half-integer-tie/zero blocks vs $2^{16}$ enumeration), `ActGram-EF` Schur math (`4.441e-16`), `53.79 GB -> 15.72 GB` footprint parity, `3x -I` bit-identical suites, `aletheia` track hygiene, and `0` outbound leaks are verified **`PASS`**.
  - **Hold outbound PR** until **`R2-H1`** (1D vLLM packed-batch / decode-continuation `compute_thinking_token_mask` cross-sequence bleed + missing `ForCausalLM.forward(..., thinking_mask=...)` forwarding), **`R2-M1`** (`looped-qwen-cuda` CLI alias/underscore/prefix `--tensor_parallel_size`/`-tp` bypass), **`R2-M2`** (post-commit `sync_loop_cd_buffers` raise order in `load_loop_adapters`), and **`R2-M3`** (residual zero-`prev_delta` Riccati bypass in inbound `sililoop_inbound_proto.py`) are resolved.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`21` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `cc2b5de735a62b4a343a27b5ed6e6e6e969c319b20e15528c9771dc39367177f` (`21` files, `0444`) | `RC=0` (`14` model calls, `0` failed/cancelled, `0` delegation; `28` `tool.read_file` + `6` `tool.search` + `1` `tool.read_skill`; `1,392,428` in / `1,258,584` cached / `13,671` out / `6,967` reasoning tok; `1,417,968 B` JSONL `2db5bae5...` / `11,606 B` text `b7ab4d93...`) | **`NEEDS-FIX \| HIGH=2 \| MED=3 \| LOW=1`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_VIBE>` | `cc2b5de735a62b4a343a27b5ed6e6e6e969c319b20e15528c9771dc39367177f` (`21` files, `0444`) | `RC=0` (`read_file`-only, `bash` denied by tool policy; `30` lines / `5,227 B` text `754fe73b...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=0`** |

### Audited Snapshot File Manifest (`cc2b5de735a62b4a343a27b5ed6e6e6e969c319b20e15528c9771dc39367177f`, `TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `track/PR_DRAFT_LOOPEDQWEN.md` (`4e489acfb9a747b348c9e094e4cf1a1c447d39dc31d4abfa153ec0763fa156cd`)
- `track/STAGE1_REPORT.md` (`7d9afdbe38283ae72bf4a6d47a71b05624910dd8bb82db504860eacab5a7256c`)
- `track/STAGE1_VERDICT.json` (`9986df65adfaf99c93d259298540ba85e076035db827442b0fcfca4752ebeb9d`)
- `track/loopedqwen_p1_form_a.patch` (`02253c1982a63b061919b2ae801c282ff5c80ac44650bd3d4bb88c10faa8734e`)
- `track/sililoop_inbound_proto.py` (`c0dea133b72fbb4e960603b77244409e75121f90d5601a08ed3b54ed495f9492`)
- `track/test_s199_inbound.py` (`08780d71d549571a6058b64386b1c0dc78a23fef30c031cb102c6dbe716aef45`)
- `pr/README.md` (`f24276844d312410b93b38549dc45ac64c250e579222ea2e28b677bb0e60ef23`)
- `pr/install_cuda.sh` (`8cca89b64b32ed9c3297f8c2eb04de7e253a213c289aae96e2a4a64853f56230`)
- `pr/looped_qwen38.py` (`eb4759fa786a15df93f319808b219c51141f644543b90ea67b3584d2ac067055`)
- `pr/looped_qwen38_flash.py` (`69548783af7c1b98000dd93cae7050e36834a64713ee27bc148e2731f46a9d55`)
- `pr/scripts/eval_v31_regressions_m2.py` (`3fe823282aa5bbf3b7597bb57f75831d31218143de4054c85e28cc2ddd2a789c`)
- `pr/scripts/export_mlx_serve_pack.py` (`9c0ee29e04eb30189cd9be4902d940207f3d8caad6466143ea8bcf066d0e57a7`)
- `pr/scripts/run_mlx.py` (`c1f9ce27d199d17845bdf66e9b23e7c9e1a8aaec078b586095369f3f9b0a0f77`)
- `pr/tests/test_loop_guards_and_compat.py` (`2be316d4e2b0140d114f242b5685addfcfe6afdcdf4dafebbae9b1652bd48964`)
- `pr/vllm_looped_qwen38/README.md` (`33117f34a4c39220d114f474396bb4a1813b0733878993b80659bdd77264d6cea`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/form_a_u1_quant.py` (`a2dde78c343922f7be1fcf29cae4c1edcfe57d751b87909ec349f08b18eaec1e`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/layers.py` (`3291150ef7165dc1d22b3c8e225732db48a3f099c28c7606f02001298a6abb75`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/loop_guards.py` (`95ebd2e62e42e08f243354120c137480360cbb91ae3fb822a7b7a3bfcb693d4a`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen3_5.py` (`e60b46b4bde1041109a274a08f3a0f0f2dbbad2fe44861bf8717c8630ba2b804`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen4_exp.py` (`61601b48cdd0506fee2ab9317219abccd9fab234d882a08fec6c4af409d4c323`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/worker_ext.py` (`23a861d56ac651b7760ed7496ec05c600086cb4f2705c05ef35f2724be66dc8e`)

---

## 2. R1 -> R2 Remediation Closure Matrix (`12/16 CLOSED`, `4/16 PARTIAL`)

| R1 ID | R1 Sev | R2 Closure Adjudication & Verified `file:line` Evidence | R2 Status |
| :--- | :--- | :--- | :--- |
| **`H1`** | `HIGH` | `install_cuda.sh:36,41,85-95` aligns help text & installer to `TP=1`, and the generated launcher (`:203-229`) validates `--tp`, `--tensor-parallel-size`, and `--passes 1..8`; **however**, `--tensor_parallel_size`, `-tp`, and argparse prefixes slip into `EXTRA` after `--tensor-parallel-size 1` (`R2-M1`). | **PARTIAL** |
| **`H2`** | `HIGH` | Phase-1 staging (`modeling_looped_qwen3_5.py:706-795`, `modeling_looped_qwen4_exp.py:537-646`, `layers.py:446-519`) preserves `0.0` diff on missing files, shape mismatches, and bad slice topologies; **however**, `sync_loop_cd_buffers` runs *after* `_zero_all_adapters()` & weight commits (`:798-809`, `:649-668`) (`R2-M2`). | **PARTIAL** |
| **`H3`** | `HIGH` | `LoopConfig.from_metadata` (`looped_qwen38.py:320-339`) and `FlashLoopConfig.from_metadata` (`looped_qwen38_flash.py:95-111`) pop `T_max` from both `lc` and `meta` and filter via `dataclasses.fields(cls)` (`test_loop_guards_and_compat.py:434-469`); `FlashLoopConfig` intentionally requires explicit `"version"` for v1 (`R2-L3`). | **CLOSED** |
| **`H4`** | `HIGH` | `set_loop_cd_thinking` is scoped as engine-wide global (`worker_ext.py:31-34`, `vllm_looped_qwen38/README.md:38-45`, `PR_DRAFT_LOOPEDQWEN.md:17`), and 2D `[B, S]` `thinking_mask` works on both models; **however**, real vLLM 1D flattened `input_ids` bleed across sequence boundaries, tagless decode slices fall back to `default_thinking`, and `ForCausalLM` omits `thinking_mask` forwarding (`R2-H1`). | **PARTIAL** |
| **`H5`** | `HIGH` | `compute_thinking_token_mask` (`loop_guards.py:69-115`) uses vectorized `torch.cummax` (`0` `.item()`), `outlier_guarded_loopcd_hidden` (`:181`) & `riccati_damp_step` (`:293`) gate `.item()` behind `return_stats and not _is_compiling()`, and forwards call `return_stats=False`. Verified `torch.compile(fullgraph=True)` `0.0` diff on guards, `LoopedQwen3_5Model.forward`, and `LoopedQwen4ExpModel.forward`. | **CLOSED** |
| **`M1`** | `MED` | `refresh_loop_cfg_from_ckpt_json` (`modeling_looped_qwen3_5.py:290-375`) resets omitted keys (`loop_cd_omega`, `loop_cd_thinking`, guards) to `_init_loop_cfg` defaults and `sync_loop_cd_buffers` (`:411-435`) updates `cd_omega_buf` & `cd_thinking_buf` in-place preserving `data_ptr()`; minor omitted-`T_max` reset logged as `R2-L1`. | **CLOSED** |
| **`M2`** | `MED` | Both `LoopedQwen3_5Model.load_loop_adapters` (`:682-701`) and `LoopedQwen4ExpModel.load_loop_adapters` (`:513-532`) set `_loras_topology_frozen = True` on `"none"` startup; post-`"none"` wrapper creation fails closed (`test_loop_guards_and_compat.py:773-782, 1192-1195`). | **CLOSED** |
| **`M3`** | `MED` | `LoRALinear` (`looped_qwen38.py:379-395`) and `LoRAPair` (`looped_qwen38_flash.py:152-168`) initialize `_max_slot = None` and reset cleanly on `None`; `residual_gates` clamp via `max_slot` (`looped_qwen38.py:1131-1138`, `looped_qwen38_flash.py:1027-1034`, `modeling_looped_qwen4_exp.py:585,757`); `VLLM_LOOPED_CLAMP_PASS_IDX` parsed once at config load (`:229`). | **CLOSED** |
| **`M4`** | `MED` | `SlicedLoRALinear.validate_slices` (`layers.py:446-493`) checks slice count, range uniqueness, and `(a_t.shape, b_eff_t.shape)` before `.copy_()` identically for `allow_partial=False` and `allow_partial=True` (`test_loop_guards_and_compat.py:570-587`). | **CLOSED** |
| **`M5`** | `MED` | Outbound `riccati_damp_step` (`loop_guards.py:284-289`) damps `n_prev <= 1e-12` steps to `0`, `rms_match` (`:168-175`) averages strictly over `keep_mask` channels (`141` vs `1410` invariant), `EchoLock` is labeled standalone (`PR_DRAFT:32`), and early-halt (`T < t_max`) tests pass (`:917-935`). *(Inbound zero-`prev_delta` residual logged as `R2-M3`.)* | **CLOSED** |
| **`M6`** | `MED` | `PR_DRAFT_LOOPEDQWEN.md:34` aligns to `53.79 GB -> 15.72 GB` decimal GB (`26,893,352,960` params, `53.7867 -> 15.7216 GB`) with estimator assumptions explicit, and guard-enabled mock tests cover both `LoopedQwen3_5` (`:785-827`) and `LoopedQwen4Exp` (`:1125-1190`). | **CLOSED** |
| **`M7`** | `MED` | `sililoop_inbound_proto.py` removes per-term `kl_tail` clamp (`:365-369`, exact grouped KL `0.957923`), aligns `compute_tau` (`:110-124`, `T=2 -> 1.0`, `T=5 -> 1.5`), and validates all slices before `zero_slices_()` in `PreFoldedHotSwapLinear.update_slices_` (`:238-264`); **however**, `apply_dgs_riccati_bound` (`:324`) still bypasses `n_prev <= 1e-12` (`R2-M3`). | **PARTIAL** |
| **`L1`** | `LOW` | `_exact_a16_trellis_flips` (`form_a_u1_quant.py:110-209`) solves the exact 32-state 4-quadrant $[16,11,4]$ syndrome trellis (`0` gaps, `max_gap=1.998e-15` across `710` random/exact-tie/zero blocks vs $2^{16}$ brute force); `pack_u1_group32_45bpw` (`:268-284`) rejects FP16 scale overflow. | **CLOSED** |
| **`L2`** | `LOW` | `vllm_looped_qwen38/README.md:29-45` documents all 6 new env vars + mixed-batch scope; `scripts/run_mlx.py:76-107,162` honors metadata `loop_cd_omega`, prints `effective_omega`, and validates `--passes 1..8`. | **CLOSED** |
| **`L3`** | `LOW` | `test_s199_inbound.py:188` asserts `torch.isfinite(ref_lp).all()`, `eval_v31_regressions_m2.py:45-46` strips `\r`, `export_mlx_serve_pack.py:329-337` validates `--num-passes 1..8` prior to `--probe-local`. | **CLOSED** |
| **`L4`** | `LOW` | `0` internal expedition/swarm IDs or `/home/` leaks across all `15` `pr/` files, `PR_DRAFT_LOOPEDQWEN.md`, and `loopedqwen_p1_form_a.patch` (`5,207` lines, byte-identical to `git diff`). | **CLOSED** |

---

## 3. Adjudicated Residual & Newly Discovered Findings (`HIGH=1, MED=3, LOW=3`)

### `HIGH` Severity (Blocking External PR Push)

1. **`R2-H1` [Muse `H1` + Independently Verified & Reproduced] (`H4` PARTIAL) — Real vLLM 1D packed batches and decode/continuation slices mis-gate `<think>` spans; `ForCausalLM.forward` does not forward `thinking_mask`.**
   - **Evidence:**
     - `loop_guards.py:90-114` (`compute_thinking_token_mask`) treats any 1D `input_ids` tensor as a single sequence: `cummax` propagates `<think>`/`</think>` across packed sequence boundaries (`[seqA, seqB]`), and `has_any_tag` (`:111`) is computed over the whole 1D tensor.
     - `modeling_looped_qwen3_5.py:920-944` and `modeling_looped_qwen4_exp.py:775-799` pass flattened vLLM `input_ids` directly into `compute_thinking_token_mask(...)` with zero request-boundary metadata (`query_start_loc`) and zero cross-step KV state. Neither `LoopedQwen3_5ForCausalLM` (`:960-1031`) nor `LoopedQwen4ExpForCausalLM` (`:807-868`) overrides `forward()` to accept or forward `thinking_mask`. Moreover, `omega_eff = self.cd_omega_buf * self.cd_thinking_buf` (`:919`, `:774`) prevents an explicit `thinking_mask=True` from overriding `set_loop_cd_thinking(False)`.
     - `tests/test_loop_guards_and_compat.py:806-820` only exercises 2D `[B, S]` inputs via `lm_g(...)`.
   - **CPU Reproduction:**
     - `compute_thinking_token_mask(torch.tensor([2, 5, 3, 10, 11]), 2, 3, default_thinking=True, include_end_token=False)` returns `[True, True, False, False, False]` (sequence B `[10, 11]` is forced `False` by sequence A's `</think>`).
     - `compute_thinking_token_mask(torch.tensor([2, 5, 10, 11]), 2, 3, default_thinking=False, include_end_token=False)` returns `[True, True, True, True]`, and `LoopedQwen3_5Model.forward` on 1D `[2, 5, 10, 11]` mutates sequence B `[10, 11]` by `0.007050` vs `omega=0.0`.
     - Decode continuation `torch.tensor([10, 11])` returns `[True, True]` (`default_thinking=True`) regardless of whether `</think>` already closed in an earlier step, and `set_loop_cd_thinking(False)` with explicit `thinking_mask=True` produces `0.0` diff vs `omega=0.0`.
   - **Fix:** Either segment 1D vLLM batches via `ForwardContext`/request spans (tracking per-request `<think>` state across prefill/decode and forwarding `thinking_mask` through `ForCausalLM.forward`), OR remove automatic `VLLM_LOOPED_THINK_START_ID`/`END_ID` 1D heuristics from vLLM and scope `PR_DRAFT_LOOPEDQWEN.md:17` strictly to explicit per-token/2D `thinking_mask` + engine-wide `set_loop_cd_thinking`.

### `MED` Severity

1. **`R2-M1` [Muse `H2` + Verified & Reproduced] (`H1` PARTIAL) — Generated `looped-qwen-cuda` launcher forwards `--tensor_parallel_size`, `-tp`, and argparse prefix aliases into `EXTRA` after `--tensor-parallel-size 1`.**
   - **Evidence & Reproduction:** `install_cuda.sh:212-218` only matches exact `--tp`, `--tp=*`, `--tensor-parallel-size`, and `--tensor-parallel-size=*`. Unmatched spellings fall into `EXTRA+=("$1")` (`:217`) and are appended after `--tensor-parallel-size "$TP"` (`:235, 245`). Executing the rendered launcher with `--tensor_parallel_size=2`, `--tensor_parallel_size 2`, or `-tp 2` exits `RC=0` with the overriding flag appended at the end of `CMD` (`argparse` / vLLM `FlexibleArgumentParser` resolves last-flag-wins, including prefix abbreviations like `--tensor-parallel 2`). *(Adjudicated `MED` rather than `HIGH` because `LoopedQwen3_5Model.__init__:606` and `LoopedQwen4ExpModel.__init__:392` still reject `TP != 1` inside vLLM worker initialization.)*
   - **Fix:** Reject `-tp`, `-tp=*`, `--tensor_parallel_size*`, `--tensor-parallel*`, and prefix matches in the launcher `case` before `EXTRA+=`, and test them in `test_loop_guards_and_compat.py`.

2. **`R2-M2` [Muse `M1` + Verified & Reproduced] (`H2` PARTIAL) — `load_loop_adapters` mutates live weights before `sync_loop_cd_buffers` can raise.**
   - **Evidence & Reproduction:** `modeling_looped_qwen3_5.py:798-809` (`_zero_all_adapters()` + buffer commits -> `sync_loop_cd_buffers()` -> `self.loop_cfg = staged_cfg`) and `modeling_looped_qwen4_exp.py:649-668` invoke `sync_loop_cd_buffers` (`:427-431`) *after* mutating live adapter weights and *before* assigning `self.loop_cfg` (and similarly in `"none"` paths `:683-693` / `:514-524`). When `sync_loop_cd_buffers` raises `RuntimeError` on a simulated device mismatch after `topology_frozen=True`, live adapter weights change to the new checkpoint (`max_weight_diff = 0.154372`) while `self.loop_cfg.loop_cd_omega` stays stuck at `0.11`.
   - **Fix:** Validate `cd_omega_buf` and `cd_thinking_buf` device compatibility in Phase 1 prior to `_zero_all_adapters()` and commit `self.loop_cfg` atomically alongside the buffer updates.

3. **`R2-M3` [Muse `M3` + Verified & Reproduced] (Inbound `M5`/`M7` Residual) — `sililoop_inbound_proto.py:324-327` (`apply_dgs_riccati_bound`) still bypasses zero-norm `prev_delta` (`n_prev <= 1e-12`).**
   - **Evidence & Reproduction:** Outbound `riccati_damp_step` (`loop_guards.py:284-289`) was fixed in R2, but inbound `apply_dgs_riccati_bound` (`sililoop_inbound_proto.py:324-327`) still computes `torch.where((n_prev > 1e-12) & (n_step > max_step), ..., torch.ones_like(n_step))`. Calling `apply_dgs_riccati_bound(torch.zeros(1,2,8), torch.full((1,2,8), 3.0), torch.zeros(1,2,8), rho_guard=0.58)` leaves the step completely undamped (`max_step_out = 3.0`) while reporting `rho_hat = 0.0`.
   - **Fix:** Port the outbound `n_prev > 1e-12` zero-velocity damping branch (`torch.zeros_like(n_step)` when `n_prev <= 1e-12` and `n_step > max_step`) to `sililoop_inbound_proto.py:324` and add a unit test in `test_s199_inbound.py`.

### `LOW` Severity

1. **`R2-L1` [Muse `L1` + Verified & Reproduced] (`M1` polish) — `refresh_loop_cfg_from_ckpt_json` resets omitted `T_max` to `None` instead of `defaults.t_max`.**
   - `modeling_looped_qwen3_5.py:308-309`: unlike all sibling fields, `loop_cfg.t_max` becomes `None` rather than `base.t_max` when `.json` omits `T_max` (reproduced: `cfg_r.t_max -> None` when `defaults.t_max == 4`).
2. **`R2-L2` [Independently Discovered & Verified] — `STAGE1_VERDICT.json:52` contains a 62-char truncated `test_loop_guards_and_compat_sha256`.**
   - Records `2be316d4e2b0140d114f2b5685addfcfe6afdcdf4dafebbae9b1652bd48964` (`62` chars, missing `24` at offset 20 vs actual SHA-256 `2be316d4e2b0140d114f242b5685addfcfe6afdcdf4dafebbae9b1652bd48964`).
3. **`R2-L3` [Muse `M2` / Vibe note + Verified] — `FlashLoopConfig.from_metadata` absent-`version` asymmetry & pre-existing `README.md` `~/` lines.**
   - `looped_qwen38_flash.py:98` (`"version" in meta and int(meta["version"]) < 2`) intentionally requires explicit `"version"` for v1 defaults because Flash started at `"version": 3` (`:1468`), whereas `LoopConfig.from_metadata` (`looped_qwen38.py:326`) defaults absent `version` to `1`; document explicitly in `FlashLoopConfig.from_metadata`. Pre-existing `CYA-GAP-05` (`host_home_tilde_dependency`) remains in upstream `README.md:63,87`.

---

## 4. Deterministic CPU-Only Verification Ledger

1. **`HF_HUB_OFFLINE=1` Upstream `tests/test_vllm_flash_plugin.py`:** **`PASS`** (`RC=0`, `PASS: vLLM PyTorch LoopedQwen4Exp (including Round 2 invariants)`).
2. **`3x -I` Parity (`tests/test_loop_guards_and_compat.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`1,361 B` / `1,360 B` stripped; `aletheia` normalized `sha256: 2629a2ac66bd9f752f693b4c11f2ccadb5c50a7410d2402659d54f3aafee8087`, raw `c9969bb2...`): `fullgraph_compile=true`, `a16_trellis_max_gap=0.0`, `actual_bpw=4.5`, `qwen38_27b_u1_gb=15.72`, `sqnr_contig_db=19.246`, `sqnr_had_db=20.568`, `sqnr_u1_db=27.362`, `q4_guards_and_atomicity=true`.
3. **`3x -I` Parity (`track/test_s199_inbound.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`607 B` / `606 B` stripped; `aletheia` normalized `sha256: 028f2311a313c6de68347b70b2b528c079fd3f8cbffb2f735897007c559b98c4`, raw `f5b4dcbd...`): `exact_grouped_kl=0.957923`, `tau_t2=1.0`, `tau_t5_ext=1.5`, `t5_max_rho_hat=0.58`, `t5_max_leak=5.089209930953472e-17`, `atomic_fail_preserved=true`.
4. **`pytest -q -p no:cacheprovider`:** **`PASS`** (`2 passed in 12.34s` on `tests/test_loop_guards_and_compat.py` + `tests/test_vllm_flash_plugin.py`; `1 passed in 0.95s` on `test_s199_inbound.py`).
5. **`aletheia audit-check` (`--scripts --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - `track-s199-loopedqwen-symbiosis/`: **`PASS`** (`RC=0`, `6/6` files, `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` safety/ancestor findings, `r4_scripts_passed=1`).
   - `snap/pr/` (`15` PR files): `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` ancestor findings, `r4_scripts_passed=1`; `2` pre-existing `CYA-GAP-05` (`host_home_tilde_dependency`) in `README.md:63,87`.
6. **Independent `torch.compile`, AST, Leak, Math, & Verdict Checks:**
   - `torch.compile(fullgraph=True, backend="eager")` on `LoopedQwen3_5Model.forward(ids_2d, pos_2d)` (auto tag mask) and `LoopedQwen4ExpModel.forward(ids, pos)` (auto tag mask): both `0.0` max diff vs eager.
   - AST scan of `loop_guards.py` hot forward functions, `layers.py`, and `modeling_looped_qwen3_5.py:LoopedQwen3_5Model.forward`: `0` `.item()`/`.tolist()` outside `_is_compiling()`/`return_stats` guards.
   - `loopedqwen_p1_form_a.patch` (`02253c19...`) matches `git diff e48b14fc6b..HEAD` (`15 files, +3722/-545`, `PATCH_MATCH=1`); `0` internal IDs / `/home/` leaks in `loopedqwen_p1_form_a.patch` and `PR_DRAFT_LOOPEDQWEN.md`.
   - Exhaustive $A_{16}$ trellis check across `710` blocks (`500` Gaussian + `200` exact half-integer ties + `10` zero) vs all $2^{11}=2048$ valid $[16,11,4]$ parity patterns: `syn_ok=True`, `max_gap=1.998e-15`; `ActGram-EF` `||(L_chol @ L_chol^T) - H_damped^{-1}||_max = 3.553e-15`, Schur complement `||L11^{-T} L21^T - (-H12 H22^{-1})||_max = 4.441e-16`; footprint `bf16_gb=53.7867`, `u1_total_gb=15.7216`, `compression_ratio=3.4212`.
   - Snapshot deleted post-verification (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`, `TRK_PYCACHE=0`, `PR_GIT_STATUS=0`).
