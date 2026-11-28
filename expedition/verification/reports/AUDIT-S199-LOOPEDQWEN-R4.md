# SOP-17 R4 Final External 2-CLI Adversarial Closure Audit Report — Track S199 (`EXP-Q95b` Outbound Form-A PR + `EXP-Q95` Inbound Prototype)

- **Audit Target:** `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` (`6` files) + `$HOME/.cache/p241-loopedqwen-pr/` branch `fix/checkpoint-compat-and-loop-guards` @ `876382b81a7a60d4eff5259882cf884f89472911` atop `jasontitus/loopedqwen` @ `e48b14fc6b1c3cde655e3220d226a5ef9baf93b8` (`15` modified files, `+4648/-570` lines; combined R4 snapshot manifest `96452ed257709a62e834e79990f41d13a773e7d7508152df7af7f3957383a6de`).
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`9ae6950629db64f24c1cccf5504e2707b7ffc57f79535d329084777b2613678a`): `verdict = STAGE1_CPU_PASS_R4_REMEDIATED_PENDING_EXTERNAL_AUDIT_AND_GPU_PARITY`, `external_pr_opened = false`, `r1_audit_closure = 16/16`, `r2_audit_closure = 7/7`, `r3_audit_closure = 7/7`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `0` GPU/CUDA invocations, `0` multi-GB downloads, `0` external pushes, `epistemic_rag.sqlite` untouched), zero Claude models or CLIs, blind prompts (`0` model/vendor/tier/CLI/username strings inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s199_audit/r4` (`PYTHONDONTWRITEBYTECODE=1`, verified `TARGET_PARITY_OK=1`, deleted post-audit: **`SNAP_DELETED=1`**).
- **Combined Adjudicated R4 Disposition:** **`PASS (CPU STAGE-1 CLOSED; READY FOR POST-LOCK GPU PARITY BEFORE EXTERNAL PR PUSH)`** — **`HIGH=0, MED=0, LOW=6`** (**ALL `7/7` R3 findings `CLOSED`**, zero regressions across `16/16` R1 and `7/7` R2 closures).
  - **Raw External Verdicts:** `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=0 | LOW=0`** (`7/7` R3 `CLOSED`); `muse` (`1.4.25-R9361.1`, `muse-wonder-full-1.0`): **`NEEDS-FIX | HIGH=0 | MED=2 | LOW=4`** (`4/7` `CLOSED`, `3/7` `PARTIAL` raw).
  - **Adjudication Summary:** Live CPU reproduction refutes `muse`'s `MED-1` compile-break/stale-capture claim (`torch._dynamo.explain` on `LoopedQwen3_5Model.forward` with `vllm.forward_context` active yields `graph_count=1, break_count=0` and `0.0` diff vs eager across in-place `.copy_()` mutations and rebound `query_start_loc` tensors) and downgrades both `MED-1` (untrimmed out-of-range `query_start_loc` / untested compiled `ForwardContext` coverage) and `MED-2` (`--ten 2`/`--tens 2`/`--tenso=2` abbreviations, ambiguous against `--tensorizer-*` in vLLM API server and still blocked at worker `__init__`) to non-blocking `LOW` alongside `LOW-1..4` (`R4-L1`..`R4-L6`).
  - **External PR Push Gate:** Keep `external_pr_opened = false` until post-lock live GPU parity check completes (hardware gate, not a CPU defect).

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`21` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `96452ed257709a62e834e79990f41d13a773e7d7508152df7af7f3957383a6de` (`21` files, `0444`) | `RC=0` (`13` model calls, `0` failed/cancelled, `0` delegation; `17` `tool.read_file` + `13` `tool.search` + `1` `tool.read_skill` = `31` tools; `1,042,673` in / `954,596` cached / `10,371` out / `5,092` reasoning tok; `1,003,143 B` JSONL `e0c7140c...` / `8,463 B` text `c910ec96...`) | **`NEEDS-FIX \| HIGH=0 \| MED=2 \| LOW=4`** *(downgraded to `0H/0M/6L` after live CPU disproof of compile-break claim)* |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_VIBE>` | `96452ed257709a62e834e79990f41d13a773e7d7508152df7af7f3957383a6de` (`21` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `21` lines / `3,881 B` text `1fd08ffd...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=0`** |

### Audited Snapshot File Manifest (`96452ed257709a62e834e79990f41d13a773e7d7508152df7af7f3957383a6de`, `TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `track/PR_DRAFT_LOOPEDQWEN.md` (`0b1a9494840642c7fa27a887594f6c216d0700ad6e3038b5d9d2df8c2dd4329b`, `8,941 B`, `42 L`)
- `track/STAGE1_REPORT.md` (`cba2350c54c7f3d4985e47e399585bb4d0330716aca8cfa6aa2767de3f84d71d`, `7,559 B`, `33 L`)
- `track/STAGE1_VERDICT.json` (`9ae6950629db64f24c1cccf5504e2707b7ffc57f79535d329084777b2613678a`, `6,309 B`, `162 L`)
- `track/loopedqwen_p1_form_a.patch` (`fd5bdf2f01ce4c4c758d8a74d2d3e098c4ad9ef25589909990c445e77f5b4cb7`, `287,649 B`, `6,232 L`)
- `track/sililoop_inbound_proto.py` (`9cdbda662f7c9391b584c3160ca28cdeff56e8003da8782c0d64b0fe4ce6678b`, `21,007 B`, `486 L`)
- `track/test_s199_inbound.py` (`a991783763a686b1fcf5e75bd27d4bcee74fb3652dda6c98f91b846b8476a596`, `13,081 B`, `280 L`)
- `pr/README.md` (`1d9bba96f6473dce90eb82afde5a5cd9705a55b54e690b7f3eb0d17cf767ec9f`, `11,640 B`, `148 L`)
- `pr/install_cuda.sh` (`b8fbb4de93c95627e1801cc39c171347fec7a2a366ba14db1e025b0eec64d99b`, `11,386 B`, `305 L`)
- `pr/looped_qwen38.py` (`eb4759fa786a15df93f319808b219c51141f644543b90ea67b3584d2ac067055`, `57,922 B`, `1,494 L`)
- `pr/looped_qwen38_flash.py` (`a14a2d87fd10f92814ac01f42bbf3067a62c2ec5d53e1e35be175c427955dfed`, `59,320 B`, `1,507 L`)
- `pr/scripts/eval_v31_regressions_m2.py` (`3fe823282aa5bbf3b7597bb57f75831d31218143de4054c85e28cc2ddd2a789c`, `3,809 B`, `115 L`)
- `pr/scripts/export_mlx_serve_pack.py` (`9c0ee29e04eb30189cd9be4902d940207f3d8caad6466143ea8bcf066d0e57a7`, `16,933 B`, `467 L`)
- `pr/scripts/run_mlx.py` (`c1f9ce27d199d17845bdf66e9b23e7c9e1a8aaec078b586095369f3f9b0a0f77`, `8,145 B`, `208 L`)
- `pr/tests/test_loop_guards_and_compat.py` (`d85712d4bf3e2ce2a8de46a91507862589a5761fac47f29179d332dc5b675586`, `86,411 B`, `1,676 L`)
- `pr/vllm_looped_qwen38/README.md` (`8731f117f5724ceb21f657269e0c16d707b46043384583badcc3166c79795f7b`, `4,077 B`, `45 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/form_a_u1_quant.py` (`a2dde78c343922f7be1fcf29cae4c1edcfe57d751b87909ec349f08b18eaec1e`, `23,756 B`, `571 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/layers.py` (`d861cbb513da48c9017335965c8a3d82378c0a973d724c01442e0fa7a16044b7`, `29,479 B`, `701 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/loop_guards.py` (`8b666d5197c42b043b5245a60ac2d00cd6327cb2c77cc769e2a1756ca9e4be6c`, `23,694 B`, `577 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen3_5.py` (`ebd64f2ced2c218abd7433b164f1397ba3de7e3cb496941e60e218513fe28b6e`, `47,883 B`, `1,212 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen4_exp.py` (`e8f900558a8c7bd36b35a3defe49d595d6256f0af5671e0323e2670f3f84f9fc`, `43,134 B`, `987 L`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/worker_ext.py` (`9b16c8ec2da05f3c0b55c5057d32759fb661ca833c2abcf9a9224432a69e6d94`, `1,655 B`, `39 L`)

---

## 2. R3 -> R4 Remediation Closure Matrix (`7/7 CLOSED`)

| R3 ID | R3 Sev | R4 Closure Adjudication & Verified `file:line` Evidence | R4 Status |
| :--- | :--- | :--- | :--- |
| **`R3-H1`** | `HIGH` | `compute_thinking_token_mask` (`loop_guards.py:178-190`) resets segments on any non-contiguous position step `pos_2d[:, 1:] != (pos_2d[:, :-1] + 1)`, `pos_2d == 0`, `cu_seqlens`, `query_start_loc`, and `seq_start_mask`. `_resolve_forward_context_query_start_loc()` (`modeling_looped_qwen3_5.py:77-102`) resolves `query_start_loc` automatically on 1D/`bsz==1` batches in both `LoopedQwen3_5Model.forward` (`:1015-1033`) and `LoopedQwen4ExpModel.forward` (`modeling_looped_qwen4_exp.py:802-820`), with explicit `thinking_mask`/`cu_seqlens`/`query_start_loc` forwarded through both `ForCausalLM.forward` classes (`:1123-1145`, `:893-920`). Independent CPU check confirmed `0.0` req-B bleed on `[45,120]`, `[45,45]`, `[0,1,2,12]`, `[45,46]`, and `torch._dynamo.explain` with `vllm.forward_context` active yielded `graph_count=1, break_count=0` with `0.0` diff across in-place `.copy_()` and rebound `query_start_loc` tensors. | **CLOSED** |
| **`R3-M1`** | `MED` | `install_cuda.sh:229` expands the generated `looped-qwen-cuda` launcher case to `-tp\|-tp=*\|--tp\|--tp=*\|--tensor*`, catching `--tensor 2`, `--tensor=2`, `--tensor`, and `--tp 1 --tensor 2` cleanly while accepting `--tensor 1` and `--tensor=1` (`test_loop_guards_and_compat.py:555-597`). *(Shorter `--ten`/`--tens`/`--tenso` prefixes remain a non-blocking `LOW` polish item `R4-L2`.)* | **CLOSED** |
| **`R3-M2`** | `MED` | `_infer_linear_dims` + `SlicedLoRALinear.validate_base_slices` (`layers.py:396-488`) execute in both `SlicedLoRALinear.__init__` (`:488`) and Phase-1 `_plan_layer_loras`/`_plan_qwen4_layer_loras` (`modeling_looped_qwen3_5.py:553`, `modeling_looped_qwen4_exp.py:165`), and `PreFoldedHotSwapLinear._validate_base_slices` (`sililoop_inbound_proto.py:217-259`) enforces matching input/output/rank/range/non-overlap checks, atomically rejecting `(1, 4)` broadcasts prior to wrapper commit. | **CLOSED** |
| **`R3-L1`** | `LOW` | `math.isfinite` guards enforced in `LoopedQwen3_5Model.set_loop_cd_omega` (`:911-923`), `LoopedQwen4ExpModel.set_loop_cd_omega` (`:695-702`), `LoopedWorkerExtension.set_loop_cd_omega` (`worker_ext.py:29-34`), `resolve_loop_config` (`:296-302`), `refresh_loop_cfg_from_ckpt_json` (`:419-425`), and `validate_loop_cd_buffers` (`:473-476`); `outlier_guarded_loopcd_hidden` (`loop_guards.py:267-273`) checks Tensor `omega` finiteness under eager `return_stats=True`. | **CLOSED** |
| **`R3-L2`** | `LOW` | `_boundary_mask_from_offsets` (`loop_guards.py:69-99`) unconditionally validates integer non-bool 1D offsets and checks monotonic `[0, seqlen]` bounds in eager mode (`not _is_compiling()`), rejecting `[0, 3, 2]`, `[-1, 2]`, `[0, 99]`, and float tensors while keeping `torch.compile(fullgraph=True)` sync-free. | **CLOSED** |
| **`R3-L3`** | `LOW` | `install_cuda.sh:52-70` (`need_arg`) and `:210-263` (`_need_arg` + `TP_FLAG="$1"` saved before `shift`) fix the `set -u` unbound `$1` bug on sole-arg `--tp=2` (now printing `via --tp=2`) and enforce `$# -lt 2` across every two-argument installer/launcher flag. | **CLOSED** |
| **`R3-L4`** | `LOW` | `refresh_loop_cfg_from_ckpt_json` (`modeling_looped_qwen3_5.py:347-428`) stages all parsed metadata on a `replace(loop_cfg)` copy, validates finiteness (`:419-425`), and commits atomically via `dataclasses.fields` (`:427-428`), leaving `loop_cfg` unmodified on malformed JSON. | **CLOSED** |

---

## 3. Adjudicated Residual & Non-Blocking `LOW` Polish Items (`HIGH=0, MED=0, LOW=6`)

1. **`R4-L1` [Adjudicated from `muse` `MED-1` — Non-Blocking `LOW`]:** Untested compiled `ForwardContext` path & out-of-range `query_start_loc` behavior (`modeling_looped_qwen3_5.py:77-102,1015-1033`, `loop_guards.py:69-99`). Live CPU testing disproved `muse`'s compile-break/specialization claim (`graph_count=1, break_count=0`, `0.0` diff vs eager across in-place `.copy_()` and rebound `query_start_loc` tensors, and `0.0` diff when `get_forward_context()` raises). Remaining `LOW` notes: (a) `test_loop_guards_and_compat.py:1029-1064` restored `vllm.forward_context` before calling `torch.compile` (verified here independently), and (b) passing an untrimmed `query_start_loc` with entries `> seqlen` (e.g. `[0, 1, 2, 5]` for `S=4`) intentionally raises `ValueError` eagerly (`[0, 1, 2, 2, 2]` valid CUDA-Graph padding succeeds).
2. **`R4-L2` [Adjudicated from `muse` `MED-2` — Non-Blocking `LOW`]:** Generated `looped-qwen-cuda` launcher (`install_cuda.sh:229`) catches `--tensor*` (closing `R3-M1`), while shorter prefixes `--ten 2`, `--tens 2`, `--tenso=2` pass into `EXTRA` (`rc=0`). In vLLM OpenAI API server (`--tensor-parallel-size` + `--tensorizer-config`), these short prefixes are ambiguous (`argparse` error), and even without `--tensorizer-*`, `LoopedQwen3_5Model.__init__` / `LoopedQwen4ExpModel.__init__` still fail closed on `TP != 1`. Future cleanup can match `--ten*`.
3. **`R4-L3` [`muse` `LOW-1` — Intentional CUDA-Graph Design]:** `outlier_guarded_loopcd_hidden` (`loop_guards.py:269`) gates Tensor-`omega` `torch.isfinite` checks on `return_stats and not _is_compiling()` to avoid `.item()` host syncs inside CUDA-Graph capture (`return_stats=False` in model `forward`), where `cd_omega_buf` is already finiteness-validated at all setters; direct misuse with `omega=torch.tensor(nan), return_stats=False` propagates `NaN`.
4. **`R4-L4` [`muse` `LOW-2` — Reproduced `LOW`]:** `resolve_loop_config` (`modeling_looped_qwen3_5.py:313`) and `refresh_loop_cfg_from_ckpt_json` (`:348,419-425`) do not check `math.isfinite(lora_alpha)` (JSON `lora_alpha: NaN` was accepted in live test). Adding `"lora_alpha"` to both finiteness checks is a 2-line polish.
5. **`R4-L5` [`muse` `LOW-3` — Reproduced `LOW`]:** For 1D M-RoPE `positions` `[3, S]`, `compute_thinking_token_mask` (`loop_guards.py:168-171`) inspects row `0` only; constant temporal row-0 positions across vision tokens (`[[5,5,5,5],[0,0,1,1],[0,1,0,1]]`) reset thinking state to `[True, False, False, False]` (fails safe with LoopCD off rather than bleeding `<think>`).
6. **`R4-L6` [`muse` `LOW-4` — Verified `LOW`]:** `STAGE1_VERDICT.json:73-85` lists `11` `outbound_modules` SHA-256 digests out of `15` patched files (omitting `looped_qwen38.py` and the `3` `scripts/*.py` files); all `15/15` listed digests (`11` outbound + `4` track) match disk 100%.

---

## 4. Deterministic CPU-Only Verification Ledger

1. **`HF_HUB_OFFLINE=1` Upstream `tests/test_vllm_flash_plugin.py`:** **`PASS`** (`RC=0`, `PASS: vLLM PyTorch LoopedQwen4Exp (including Round 2 invariants)`).
2. **`3x -I` Parity (`tests/test_loop_guards_and_compat.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`2,071 B`, `sha256: 58820f70693b8851c3d2bad870c0fe4a14997f9edc08d8b3542aafb10aa8be3c`): `fullgraph_compile=true`, `a16_trellis_max_gap=0.0`, `actual_bpw=4.5`, `qwen38_27b_u1_gb=15.72`, `sqnr_contig_db=19.246`, `sqnr_had_db=20.568`, `sqnr_u1_db=27.362`, `q4_guards_and_atomicity=true`.
3. **`3x -I` Parity (`track/test_s199_inbound.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout across all 3 modes (`643 B`, `sha256: d88dbdf1c0e3dfa0a8374ce4af38f3bd0856fb62390e32f4bd17adb5d72c754a`): `exact_grouped_kl=0.957923`, `tau_t2=1.0`, `tau_t5_ext=1.5`, `t5_max_rho_hat=0.58`, `t5_max_leak=5.089209930953472e-17`, `atomic_fail_preserved=true`, `zero_prev_delta_damped=true`.
4. **`pytest -q -p no:cacheprovider`:** **`PASS`** (`3 passed in 22.76s` across `test_loop_guards_and_compat.py`, `test_vllm_flash_plugin.py`, and `test_s199_inbound.py`).
5. **`aletheia 2.1.0 audit-check` (`--scripts --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - `track-s199-loopedqwen-symbiosis/`: **`PASS`** (`RC=0`, `6/6` files, `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` safety/host-hygiene/ancestor findings).
   - `snap/pr/` (`15` PR files): **`PASS`** (`RC=0`, `15/15` files, `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` safety/host-hygiene/ancestor findings).
6. **Independent `torch.compile`, AST, Digest, Leak, & Math Checks:**
   - `torch._dynamo.explain(lm.forward)(ids, pos)` with `vllm.forward_context` active: `graph_count=1, break_count=0`, `0.0` diff vs eager across `[0,2,3]` -> `[0,1,3]` (in-place `.copy_()`) -> `[0,3,3]` (rebound tensor), `0.0` req-B bleed, and `0.0` diff when `get_forward_context()` raises; `[45,120]`, `[45,45]`, `[0,1,2,12]`, `[45,46]`, `seqlen=0`, and M-RoPE `[3,S]` verified (`R3_H1_FULLGRAPH_MASK_OK=1`, `FULLGRAPH_WITH_FORWARD_CONTEXT_OK=1`).
   - AST scan across all `12` modified Python PR files: `0` bare `assert` statements (`AST_NO_BARE_ASSERTS_OK=1`).
   - `STAGE1_VERDICT.json`: `15/15` 64-hex SHA-256 digests (`11` `outbound_modules` + `4` `track` artifacts) match disk (`VERDICT_DIGESTS_OK=15/15`).
   - `loopedqwen_p1_form_a.patch` (`fd5bdf2f...`, `287,649 B`) matches `git diff e48b14fc6b..HEAD` (`15 files, +4648/-570`, `PATCH_MATCH=1`); `0` internal IDs / `/home/` leaks in `loopedqwen_p1_form_a.patch` added lines and `PR_DRAFT_LOOPEDQWEN.md` (`OUTBOUND_INTERNAL_ID_HOME_LEAKS=0`).
   - Exhaustive $A_{16}$ trellis across `710` blocks (`500` Gaussian + `200` half-integer ties + `10` zero) vs all $2^{11}=2048$ valid $[16,11,4]$ parity patterns: `max_gap=0.000e+00`; `ActGram-EF` `||L_chol @ L_chol^T - H_damped^{-1}||_max = 1.055e-15`, Schur `||L11^{-T} L21^T - (-H12 H22^{-1})||_max = 6.106e-16`; footprint `bf16_gb=53.7867`, `u1_total_gb=15.7216`.
   - Snapshot deleted post-verification (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`, `PYCACHE_TOTAL=0`, `PR_GIT_STATUS=0`).
