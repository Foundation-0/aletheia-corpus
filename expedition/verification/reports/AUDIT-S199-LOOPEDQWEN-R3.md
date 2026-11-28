# SOP-17 R3 External 2-CLI Adversarial Closure Audit Report — Track S199 (`EXP-Q95b` Outbound Form-A PR + `EXP-Q95` Inbound Prototype)

- **Audit Target:** `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` (`6` files) + `$HOME/.cache/p241-loopedqwen-pr/` branch `fix/checkpoint-compat-and-loop-guards` @ `25094dbc97cb9c98207cf9b8f99828f56593cc31` atop `jasontitus/loopedqwen` @ `e48b14fc6b1c3cde655e3220d226a5ef9baf93b8` (`15` modified files, `+4153/-547` lines; combined R3 snapshot manifest `67943b28134ede5ea8edfaf9e3c2f757eea8a3aec51f835308765a7868f55d0e`).
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`d98a3ee43b2a65a7f1525a386337bdc9359df3c479ff6c2ec4faaf0e762803d1`): `verdict = STAGE1_CPU_PASS_R3_REMEDIATED_PENDING_EXTERNAL_AUDIT_AND_GPU_PARITY`, `external_pr_opened = false`, `r1_audit_closure.closed_count = 16/16`, `r2_audit_closure.closed_count = 7/7`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `0` GPU/CUDA invocations, `0` multi-GB downloads, `0` external pushes, `epistemic_rag.sqlite` untouched), zero Claude models or CLIs, blind prompts (`0` model/vendor/tier/CLI/username strings inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s199_audit/r3` (`PYTHONDONTWRITEBYTECODE=1`, verified `TARGET_PARITY_OK=1`, deleted post-audit: `SNAP_DELETED=1`).
- **Combined Adjudicated R3 Disposition:** **`NEEDS-FIX (HOLD OUTBOUND PR)`** — **`HIGH=1, MED=2, LOW=4`** (`5/7` R2 findings fully **`CLOSED`**, `2/7` R2 items **`PARTIAL`** plus `1` new **`MED`** and `3` new **`LOW`** live-reproduced CPU defects; raw external CLIs: `muse`: **`NEEDS-FIX | HIGH=1 | MED=2 | LOW=4`**, `vibe`: **`PASS | HIGH=0 | MED=0 | LOW=1`**).
  - **Verified R2 Closures (`5/7` CLOSED):** `R2-M2` (Phase-1 `validate_loop_cd_buffers` before `_zero_all_adapters()` across normal and `"none"` paths on both `LoopedQwen3_5` and `LoopedQwen4Exp`), `R2-M3` (inbound `sililoop_inbound_proto.py:324-330` `n_prev <= 1e-12` zero-norm Riccati damping), `R2-L1` (`defaults.t_max` fallback on omitted `T_max`), `R2-L2` (`13/13` full 64-hex SHA-256 digests in `STAGE1_VERDICT.json`), and `R2-L3` (`FlashLoopConfig.from_metadata` absent-`version` note + `README.md` `~/` removal yielding `0` `aletheia` safety/host-hygiene findings across all `21` files).
  - **Hold outbound PR** until **`R3-H1`** (1D packed-batch `compute_thinking_token_mask` cross-request bleed on non-zero equal/increasing `positions` when `cu_seqlens` is omitted by vLLM V1's `ModelRunner`), **`R3-M1`** (`looped-qwen-cuda` `--tensor 2` / `--tensor=2` argparse abbreviation bypass in `EXTRA`), and **`R3-M2`** (missing Phase-1 slice-width validation on first-load `SlicedLoRALinear`, permitting silent width-1 broadcast on `out_proj`/`down_proj`/`o_proj`) are resolved.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`21` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `67943b28134ede5ea8edfaf9e3c2f757eea8a3aec51f835308765a7868f55d0e` (`21` files, `0444`) | `RC=0` (`14` model calls, `0` failed/cancelled, `0` delegation; `29` `tool.read_file` + `7` `tool.search` = `36` tool results; `1,296,255` in / `1,168,088` cached / `15,307` out / `9,581` reasoning tok; `1,301,560 B` JSONL `9e9284bf...` / `8,752 B` text `1f3327e8...`) | **`NEEDS-FIX \| HIGH=1 \| MED=2 \| LOW=4`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_VIBE>` | `67943b28134ede5ea8edfaf9e3c2f757eea8a3aec51f835308765a7868f55d0e` (`21` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `15` lines / `3,103 B` text `f966def7...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=1`** |

### Audited Snapshot File Manifest (`67943b28134ede5ea8edfaf9e3c2f757eea8a3aec51f835308765a7868f55d0e`, `TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `track/PR_DRAFT_LOOPEDQWEN.md` (`1baeb9561ffdff31f6b0682cc0b9db0a6dd14a54ad1bd013043d8ce0b81282be`, `8,244 B`, `42 L`)
- `track/STAGE1_REPORT.md` (`5318691d6d7ffe3ad5474379ebf0e8560316dc700c07021f59b3887e80573115`, `6,599 B`, `32 L`)
- `track/STAGE1_VERDICT.json` (`d98a3ee43b2a65a7f1525a386337bdc9359df3c479ff6c2ec4faaf0e762803d1`, `5,696 B`, `148 L`)
- `track/loopedqwen_p1_form_a.patch` (`79fc77524bddc05aed4708e9ca00c5fd7a83e236f41f66c0de37b8831ee2b6ec`, `261,439 B`, `5,669 L`)
- `track/sililoop_inbound_proto.py` (`c444384f4bc102fb2b6d847087ba3a8b2a50c02149d18984534b1b4919ea0583`, `19,050 B`, `449 L`)
- `track/test_s199_inbound.py` (`72240ab06617e41687bd9be00cbd1d6cb84e33be8dec56bd5d7e4acfb755a7f4`, `12,517 B`, `267 L`)
- `pr/README.md` (`1d9bba96f6473dce90eb82afde5a5cd9705a55b54e690b7f3eb0d17cf767ec9f`, `11,640 B`, `148 L`)
- `pr/install_cuda.sh` (`b32cf0e46f50eafa213bd72c4267b61eb39147c6cdd0196b4aedfc728a27ad05`, `10,802 B`, `289 L`)
- `pr/looped_qwen38.py` (`eb4759fa786a15df93f319808b219c51141f644543b90ea67b3584d2ac067055`, `57,922 B`, `1,494 L`)
- `pr/looped_qwen38_flash.py` (`a14a2d87fd10f92814ac01f42bbf3067a62c2ec5d53e1e35be175c427955dfed`, `59,320 B`, `1,507 L`)
- `pr/scripts/eval_v31_regressions_m2.py` (`3fe823282aa5bbf3b7597bb57f75831d31218143de4054c85e28cc2ddd2a789c`, `3,809 B`, `115 L`)
- `pr/scripts/export_mlx_serve_pack.py` (`9c0ee29e04eb30189cd9be4902d940207f3d8caad6466143ea8bcf066d0e57a7`, `16,933 B`, `467 L`)
- `pr/scripts/run_mlx.py` (`c1f9ce27d199d17845bdf66e9b23e7c9e1a8aaec078b586095369f3f9b0a0f77`, `8,145 B`, `208 L`)
- `pr/tests/test_loop_guards_and_compat.py` (`b32080589b267444e8dbafc8c2e6fc23f5cbeda2851982afe16e1a08b03148a7`, `73,225 B`, `1,423 L`)
- `pr/vllm_looped_qwen38/README.md` (`8731f117f5724ceb21f657269e0c16d707b46043384583badcc3166c79795f7b`, `4,077 B`, `45 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/form_a_u1_quant.py` (`a2dde78c343922f7be1fcf29cae4c1edcfe57d751b87909ec349f08b18eaec1e`, `23,756 B`, `571 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/layers.py` (`3291150ef7165dc1d22b3c8e225732db48a3f099c28c7606f02001298a6abb75`, `26,081 B`, `625 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/loop_guards.py` (`b0196c82285bb2e51dcce8846e4f7417ae4effc70ff6da70a6ea159cf9eb4ac5`, `22,070 B`, `542 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen3_5.py` (`5d5f5ddc54df6520750fa57196cdb6bf2877e24c610a3db230b938c769e29002`, `45,351 B`, `1,143 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen4_exp.py` (`7af626eb3e4b114218749773f2dd805ecfcf4b5289feef8e2dfc7845a1f4eb20`, `42,325 B`, `969 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/worker_ext.py` (`23a861d56ac651b7760ed7496ec05c600086cb4f2705c05ef35f2724be66dc8e`, `1,520 B`, `34 L`)

---

## 2. R2 -> R3 Remediation Closure Matrix (`5/7 CLOSED`, `2/7 PARTIAL`)

| R2 ID | R2 Sev | R3 Closure Adjudication & Verified `file:line` Evidence | R3 Status |
| :--- | :--- | :--- | :--- |
| **`R2-H1`** | `HIGH` | `compute_thinking_token_mask` (`loop_guards.py:69-212`) isolates segments at `positions == 0`, `positions[t] < positions[t-1]`, `cu_seqlens[:-1]`, and `seq_start_mask`, gates tagless `positions > 0` continuations to `False`, forwards `thinking_mask`/`cu_seqlens` through `LoopedQwen3_5ForCausalLM.forward` (`:1054-1074`) and `LoopedQwen4ExpForCausalLM.forward` (`:878-902`) with explicit `thinking_mask` overriding `cd_thinking_buf=0`, and runs `torch.compile(fullgraph=True)` across both models (`0.0` diff); **however**, `ForwardContext` `query_start_loc` is never read and `positions` boundary detection ignores forward jumps (`positions[t] > positions[t-1] + 1`) and equal positions (`positions[t] == positions[t-1]`), so vLLM V1 continuous-batching 1D packs still bleed `<think>` across packed decode/mixed requests (`R3-H1`). | **PARTIAL** |
| **`R2-M1`** | `MED` | `install_cuda.sh:215-241` now rejects `-tp`, `-tp=*`, `-tp?*`, `--tp`, `--tp=*`, `--tensor-p*`, and `--tensor_p*` whenever `!= 1` (`16` bad spellings verified in `test_loop_guards_and_compat.py:555-586`); **however**, shorter unique argparse prefixes `--tensor 2` / `--tensor=2` still fall into `EXTRA` (`:245`) after `--tensor-parallel-size 1` (`R3-M1`), and `shift` runs before `via $1` on `--tp=2` (`R3-L3`). | **PARTIAL** |
| **`R2-M2`** | `MED` | `validate_loop_cd_buffers` (`modeling_looped_qwen3_5.py:412-429`) now executes in Phase 1 prior to `_zero_all_adapters()` across normal (`:822`, `:656`) and `"none"` (`:711`, `:525`) paths on both `LoopedQwen3_5Model` and `LoopedQwen4ExpModel`, preserving `0.0` diff on simulated device mismatch after `topology_frozen=True`. *(A newly discovered sibling Phase-1 gap on first-load `SlicedLoRALinear` width checks is logged separately as `R3-M2`.)* | **CLOSED** |
| **`R2-M3`** | `MED` | `apply_dgs_riccati_bound` (`sililoop_inbound_proto.py:324-330`) matches outbound `riccati_damp_step` (`need_damp = n_step > max_step`, `torch.zeros_like(n_step)` when `n_prev <= 1e-12`), damping `step=3.0` with `prev_delta=0` to `0.0` (`rho_hat=0.0`, `damped=True`). | **CLOSED** |
| **`R2-L1`** | `LOW` | `refresh_loop_cfg_from_ckpt_json` (`modeling_looped_qwen3_5.py:309-310`) preserves `base.t_max` when `T_max`/`t_max` is omitted and handles `t_max=None` cleanly (`test_loop_guards_and_compat.py:805-820`). | **CLOSED** |
| **`R2-L2`** | `LOW` | All `13/13` SHA-256 digests in `STAGE1_VERDICT.json:38-71` (including `test_loop_guards_and_compat_sha256` `b3208058...`) verified exact 64-hex matches against disk (`VERDICT_DIGESTS_OK=1`). | **CLOSED** |
| **`R2-L3`** | `LOW` | `FlashLoopConfig.from_metadata` (`looped_qwen38_flash.py:95-102`) documents explicit `"version" < 2` v1 compatibility semantics, `README.md:63,87` replaces `~/` with `"$HOME/..."`, and `aletheia audit-check --safety-scan --include-host-hygiene` reports `0` findings (`finding_count: 0`) across both `track/` and `pr/`. | **CLOSED** |

---

## 3. Adjudicated Residual & Newly Discovered Findings (`HIGH=1, MED=2, LOW=4`)

### `HIGH` Severity (Blocking External PR Push)

1. **`R3-H1` [`muse` HIGH + Independently Reproduced] (`R2-H1` PARTIAL) — 1D packed-decode and mixed prefill+decode batches bleed `<think>` across non-zero equal/increasing `positions` when `cu_seqlens` is absent.**
   - **Evidence:**
     - Real vLLM V1 `ModelRunner` invokes `ForCausalLM.forward(input_ids, positions, intermediate_tensors, inputs_embeds)` without passing `cu_seqlens` or `seq_start_mask` as kwargs (`ForwardContext` `query_start_loc` is never consulted).
     - `compute_thinking_token_mask` (`loop_guards.py:135-141`) marks boundaries *only* at `pos_2d == 0` or `pos_2d[:, 1:] < pos_2d[:, :-1]`. Whenever two packed decode requests share equal positions (`[45, 45]`) or increasing positions (`[45, 120]`), or a decode token follows a prefill span with a position jump (`[0, 1, 2, 12]`), no boundary is detected, so an open `<think>` token in request A propagates to request B.
     - This contradicts the unqualified 1D packed-batch isolation claim in `STAGE1_REPORT.md:14` (`CLOSED`) and `PR_DRAFT_LOOPEDQWEN.md:17`.
   - **CPU Reproduction:**
     - `compute_thinking_token_mask(torch.tensor([2, 7]), 2, 3, positions=torch.tensor([45, 120]), default_thinking=False, include_end_token=False)` returns `[True, True]` (same `[True, True]` for `positions=[45, 45]`, and `[True, True, True, True]` for `[2, 5, 6, 7]` at `positions=[0, 1, 2, 12]`).
     - Calling `LoopedQwen3_5ForCausalLM(torch.tensor([2, 7]), torch.tensor([45, 120]))` (`omega=0.25` vs `0.0`) mutates non-thinking request B (`pos=120`) by **`0.009532`**.
   - **Fix:** Read real vLLM batch boundaries from `vllm.forward_context.get_forward_context()` (`query_start_loc`, or require explicit `cu_seqlens`/`seq_start_mask`/2D inputs when `VLLM_LOOPED_THINK_START_ID` is set instead of relying on `positions` heuristics that cannot separate `[45, 46]`, `[45, 45]`, or `[45, 120]`).

### `MED` Severity (Blocking)

1. **`R3-M1` [`muse` MED + `vibe` LOW + Reproduced] (`R2-M1` PARTIAL) — Generated `looped-qwen-cuda` launcher forwards shorter argparse prefix `--tensor 2` / `--tensor=2` into `EXTRA` after `--tensor-parallel-size 1`.**
   - **Evidence & Reproduction:** `install_cuda.sh:215` matches `-tp|-tp=*|--tp|--tp=*|--tensor-p*|--tensor_p*` and forwards unmatched flags via `EXTRA+=("$1")` (`:245`) *after* `--tensor-parallel-size "$TP"` (`:263, :272`). Running the rendered launcher with `--tensor 2` exits `RC=0` with `--tensor-parallel-size 1 ... --tensor 2` in `CMD`. *(Mitigated at worker init by `LoopedQwen3_5Model.__init__:624` and `LoopedQwen4ExpModel.__init__:393` raising `ValueError` if `TP != 1`, but still fails to reject in the launcher as claimed by `STAGE1_REPORT.md:15`.)*
   - **Fix:** Match `--tensor*` in the launcher `case` (or scan `EXTRA` before `exec`).

2. **`R3-M2` [`muse` MED + Independently Reproduced] (NEW) — First-load `_stage` / `SlicedLoRALinear.__init__` omits slice-dimension validation, allowing silent width-1 broadcast.**
   - **Evidence & Reproduction:** `_stage` (`modeling_looped_qwen3_5.py:489-504`, `modeling_looped_qwen4_exp.py:152-167`) calls `validate_slices` only when `isinstance(mod, SlicedLoRALinear)` is already `True`. On first load (`allow_new_wrappers=True`), `SlicedLoRALinear.__init__` (`layers.py:405-426`) never checks `a_t.shape[0]` vs input features, `b_eff_t.shape[1]` vs `end - start`, or `start < end` (same gap in `sililoop_inbound_proto.py:217-229`). Loading a first-load mock checkpoint with `core_steps.0.layer.linear_attn.out_proj.lora_b` shape `(1, 4)` instead of `(32, 4)` commits cleanly (`_loop_adapters_loaded=True`) and `layers.py:533-540` silently broadcasts the width-1 delta across all `32` channels (`out_shape=(3, 32)`, `finite=True`).
   - **Fix:** Validate `a_t.shape` / `b_eff_t.shape` / `(start, end)` bounds against `base` dimensions in `_stage` / `SlicedLoRALinear.__init__` during Phase 1 before committing any wrappers.

### `LOW` Severity (Non-Blocking)

1. **`R3-L1` [`muse` LOW + Reproduced]:** `set_loop_cd_omega` (`modeling_looped_qwen3_5.py:858`, `modeling_looped_qwen4_exp.py:693`, `worker_ext.py:27`) lacks the `math.isfinite` check enforced by `validate_loop_cd_buffers:422`, and `outlier_guarded_loopcd_hidden` (`loop_guards.py:234`) does not check finiteness on `Tensor` omega (`set_loop_cd_omega(float("nan"))` propagates `NaN` into hidden states).
2. **`R3-L2` [`muse` LOW]:** `compute_thinking_token_mask` (`loop_guards.py:148-157`) clamps/ignores out-of-range or unsorted `cu_seqlens` (e.g. `[0, 3, 2]`) rather than raising `ValueError` *(note: value-level tensor `.item()` validation is incompatible with `torch.compile(fullgraph=True)`)*; document explicitly or validate length/dtype invariants.
3. **`R3-L3` [`muse` LOW + Reproduced]:** `install_cuda.sh:218, 228` invokes `shift` on `--tp=2` before expanding `via $1` in the error message, causing `looped-qwen-cuda --tp=2` (when sole arg) to fail with `line 51: $1: unbound variable` under `set -u` (or print `via --passes` when followed by `--passes 4`); `--passes`/`--omega`/etc. (`:205-212, 242-244, 56-63`) also lack `$# -lt 2` checks before reading `"$2"`.
4. **`R3-L4` [`muse` LOW]:** `refresh_loop_cfg_from_ckpt_json` (`modeling_looped_qwen3_5.py:306-314`) mutates `loop_cfg` fields sequentially before subsequent `int(...)`/`float(...)` conversions (non-issue inside `load_loop_adapters`, which refreshes a `staged_cfg` copy; affects direct API callers on malformed JSON).

---

## 4. Deterministic CPU-Only Verification Ledger

1. **`HF_HUB_OFFLINE=1` Upstream `tests/test_vllm_flash_plugin.py`:** **`PASS`** (`RC=0`, `PASS: vLLM PyTorch LoopedQwen4Exp (including Round 2 invariants)`).
2. **`3x -I` Parity (`tests/test_loop_guards_and_compat.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`1,711 B`, `sha256: eda53ef8ab321205521ccd2d8fe843b41dcfbc24d636bb6f6c816f687f8e7c08`): `fullgraph_compile=true`, `a16_trellis_max_gap=0.0`, `actual_bpw=4.5`, `qwen38_27b_u1_gb=15.72`, `sqnr_contig_db=19.246`, `sqnr_had_db=20.568`, `sqnr_u1_db=27.362`, `q4_guards_and_atomicity=true`.
3. **`3x -I` Parity (`track/test_s199_inbound.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`643 B`, `sha256: d88dbdf1c0e3dfa0a8374ce4af38f3bd0856fb62390e32f4bd17adb5d72c754a`): `exact_grouped_kl=0.957923`, `tau_t2=1.0`, `tau_t5_ext=1.5`, `t5_max_rho_hat=0.58`, `t5_max_leak=5.089209930953472e-17`, `atomic_fail_preserved=true`, `zero_prev_delta_damped=true`.
4. **`pytest -q -p no:cacheprovider`:** **`PASS`** (`2 passed in 20.24s` on `tests/test_loop_guards_and_compat.py` + `tests/test_vllm_flash_plugin.py`; `1 passed in 0.93s` on `test_s199_inbound.py`).
5. **`aletheia 2.1.0 audit-check` (`--scripts --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - `track-s199-loopedqwen-symbiosis/`: **`PASS`** (`RC=0`, `6/6` files, `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` safety/host-hygiene/ancestor findings, `r4_scripts_passed=1`).
   - `snap/pr/` (`15` PR files): **`PASS`** (`RC=0`, `15/15` files, `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` safety/host-hygiene/ancestor findings, `r4_scripts_passed=1`).
6. **Independent `torch.compile`, AST, Digest, Leak, & Math Checks:**
   - `torch.compile(fullgraph=True, backend="eager")` on `LoopedQwen4ExpModel.forward` and `LoopedQwen4ExpForCausalLM.forward` with 1D packed `[2, 5, 10, 11]`, `positions=[0, 1, 0, 1]`: `0.0` non-thinking diff, `< 1e-5` compiled vs eager; M-RoPE `[3, S]` and `seqlen=0/1` `compute_thinking_token_mask` edge cases verified (`THINK_EDGE_CASES_OK=1`).
   - AST scan of `loop_guards.py` hot forward functions, `layers.py:forward`, `modeling_looped_qwen3_5.py:forward`, and `modeling_looped_qwen4_exp.py:forward`: `0` `.item()`/`.tolist()` outside `return_stats and not _is_compiling()`.
   - `STAGE1_VERDICT.json`: `13/13` 64-hex SHA-256 digests match disk (`VERDICT_DIGESTS_OK=1`).
   - `loopedqwen_p1_form_a.patch` (`79fc7752...`) matches `git diff e48b14fc6b..HEAD` (`15 files, +4153/-547`, `PATCH_MATCH=1`); `0` internal IDs / `/home/` leaks in `loopedqwen_p1_form_a.patch` and `PR_DRAFT_LOOPEDQWEN.md`.
   - Exhaustive $A_{16}$ trellis across `710` blocks (`500` Gaussian + `200` half-integer ties + `10` zero) vs all $2^{11}=2048$ valid $[16,11,4]$ parity patterns: `max_gap=1.776e-15`; `ActGram-EF` `||L_chol @ L_chol^T - H_damped^{-1}||_max = 5.482e-15`, Schur `||L11^{-T} L21^T - (-H12 H22^{-1})||_max = 3.053e-16`; footprint `bf16_gb=53.7867`, `u1_total_gb=15.7216`.
   - Snapshot deleted post-verification (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`, `PYCACHE_TOTAL=0`, `PR_GIT_STATUS=0`).
