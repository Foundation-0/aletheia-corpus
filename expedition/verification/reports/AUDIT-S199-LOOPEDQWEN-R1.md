# SOP-17 R1 External 2-CLI Adversarial Audit Report — Track S199 (`EXP-Q95b` Outbound Form-A PR + `EXP-Q95` Inbound Prototype)

- **Audit Target:** `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` (`6` files) + `$HOME/.cache/p241-loopedqwen-pr/` branch `fix/checkpoint-compat-and-loop-guards` @ `7619b8e4e8a26ead68ded64717f77b2c3e1a3a58` atop `jasontitus/loopedqwen` @ `e48b14fc6b1c3cde655e3220d226a5ef9baf93b8` (`15` modified files, `+2211/-161` lines; combined snapshot manifest `3ad456584e121ce4641de690c152d2e5c2653bbd7ac1acf1bdc4ca6331e76d6c`).
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`fb3af6abec4f7985cbcadf4523d884668baa195da0ae07e2e7bb6b2b26a87302`): `verdict = STAGE1_CPU_PASS_PENDING_EXTERNAL_AUDIT_AND_GPU_PARITY`, `external_pr_opened = false`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `0` GPU/CUDA invocations, `0` multi-GB downloads, `0` external pushes, `track-s193*`/`track-s194*`/`epistemic_rag.sqlite` untouched), zero Claude models or CLIs, blind prompts (zero model/vendor/tier/CLI names inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s199_audit/r1` (`PYTHONDONTWRITEBYTECODE=1`, verified `TARGET_PARITY_OK=1`, deleted post-verification: `SNAP_DELETED=1`).
- **Combined External Audit Disposition:** **`NEEDS-FIX (HOLD OUTBOUND PR)`** (`HIGH=5, MED=7, LOW=4`; `muse`: **`NEEDS-FIX | HIGH=5 | MED=7 | LOW=3`**, `vibe`: **`NEEDS-FIX | HIGH=0 | MED=1 | LOW=4`**). While `form_a_u1_quant.py` (`Had.16.3` `H^T H = 16 I`, `4.500 bpw` zero-syndrome packing, exact Zero-Perm `ActGram-EF` Schur math to `4.44e-16`), `sililoop_inbound_proto.py` gradient direction, default-OFF guard backward-compatibility (`T=1` bit-identical), zero new dependencies, and `0` internal-ID leaks in the outbound patch/draft are verified sound, **five `HIGH` defects** and **seven `MED` gaps** must be resolved before pushing any PR to `jasontitus/loopedqwen` or advancing `EXP-Q95` to GPU benchmarks.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_A> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `3ad456584e121ce4641de690c152d2e5c2653bbd7ac1acf1bdc4ca6331e76d6c` (`21` files, `0444`) | `RC=0` (`16` model calls, `28` `read_file` + `9` `search` + `2` `write_todos`, `0` deleg; `1,439,117` in / `1,306,688` cached / `15,693` out / `7,840` reasoning tok; `1,515,082 B` JSONL `aef21f3a...` / `14,062 B` text) | **`NEEDS-FIX \| HIGH=5 \| MED=7 \| LOW=3`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_B>` | `3ad456584e121ce4641de690c152d2e5c2653bbd7ac1acf1bdc4ca6331e76d6c` (`21` files, `0444`) | `RC=0` (`read_file`-only, `0` shell/write/deleg; `28` lines, `d7a6b49f...`) | **`NEEDS-FIX \| HIGH=0 \| MED=1 \| LOW=4`** |

### Audited Snapshot File Manifest (`3ad456584e121ce4641de690c152d2e5c2653bbd7ac1acf1bdc4ca6331e76d6c`, `TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `track/PR_DRAFT_LOOPEDQWEN.md` (`fb3a36cfff94368e549bb4da506271a230f045f747149e1c7f86dd459759bbfa`)
- `track/STAGE1_REPORT.md` (`fddcaaba68ee6b7e50b91b5695eed06831e9b84419c792517bff6191f77db272`)
- `track/STAGE1_VERDICT.json` (`fb3af6abec4f7985cbcadf4523d884668baa195da0ae07e2e7bb6b2b26a87302`)
- `track/loopedqwen_p1_form_a.patch` (`8820e1b7251d8b8dfe2075e66a2469612a6434542d499633954fe431888d4af8`)
- `track/sililoop_inbound_proto.py` (`be5de2ad20160cf6eba207ef7b26563ad831eab3fc917f5be96456e7f44e7833`)
- `track/test_s199_inbound.py` (`485133c6ce38e038d7734cdfcb1f2a9f96b311fa5e2d8b30bd7928e7c8e54bb4`)
- `pr/README.md` (`f24276844d312410b93b38549dc45ac64c250e579222ea2e28b677bb0e60ef23`)
- `pr/install_cuda.sh` (`c1ecb21df9497b92a6e788d362813f48909bb9aec00e933f39ef81e7df5f74ab`)
- `pr/looped_qwen38.py` (`80bee177acbedbac0d6357846b7ae0251a13213d0f6ffb5200b76d769684fa55`)
- `pr/looped_qwen38_flash.py` (`421f16b609bf2b93c3b2221f963bc446f2f1406f7a3d29b49922ef061ee57d99`)
- `pr/scripts/eval_v31_regressions_m2.py` (`1f59514feb13559e1669262581305d993fd2bb44875b19f6decc5d207463e637`)
- `pr/scripts/export_mlx_serve_pack.py` (`b66527f1b7658d00ef13689f53f46ef0fe76905d77ea5be92d49dc402232bf8a`)
- `pr/scripts/run_mlx.py` (`190f9bd225b847a453b7ea996d199dee226ade8fb20392ac22f495b87898e08`)
- `pr/tests/test_loop_guards_and_compat.py` (`5c7e8463c92c8c1b923950fb48c38e6b9662cc655760e5502febca46ada7acaf`)
- `pr/vllm_looped_qwen38/README.md` (`70b059bedfb659046647279174095961c8dcb66bce06b207e517d7c36da312fa`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/form_a_u1_quant.py` (`05c7d4cdde3ba5aab1e1a3fdbc947c303527b01019a2924d2f3060f7ab1c1d8e`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/layers.py` (`47139574a3d134069fac14a0d2494cc16d46c72f281708597653228186b21fd7`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/loop_guards.py` (`be7b3786e91cdcfe44a76fe8fa2d79d80aa480a06f9f26a6882da0e93fec1dd8`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen3_5.py` (`4d602c8643bd7fba899374cc1b37c0a8d91b3700d60761671c51944c4bfc7a60`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/modeling_looped_qwen4_exp.py` (`ffd99a61b88beb57e734a1ec0215c4f7af96117057b1c9477e838de98942030b`)
- `pr/vllm_looped_qwen38/vllm_looped_qwen38/worker_ext.py` (`7c179bde632dc2a91f1b42c1c22f99e1b1b748c1cd9d6febf6e5d74380eafd07`)

---

## 2. Reconciled Findings & Defect Registry

Every finding below was flagged by one or both external non-Claude CLIs and directly verified (and where applicable reproduced on CPU) against the staged files.

### `HIGH` Severity Findings (Blocking External PR)

1. **`H1` [Both (`Muse H1` / `Vibe M1`) + Verified] `B2` incomplete: generated `looped-qwen-cuda` launcher accepts `--tp != 1` and passes `--tensor-parallel-size` through unchecked.**
   - **Evidence:** `install_cuda.sh:85-90` enforces `TP_SIZE == "1"` during install, yet the generated `$HOME/.local/bin/looped-qwen-cuda` launcher heredoc (`install_cuda.sh:182-233`) accepts `--tp) TP="$2"` (`:206`) and forwards `--tensor-parallel-size "$TP"` (`:218`) with zero validation, while unknown arguments such as `--tensor-parallel-size 2` append into `EXTRA+=` (`:210, 228`). `install_cuda.sh:6, 36, 41` docstrings/help also still advertise `multi-24 GB GPUs` / `2x24 GB` / `auto-detected from GPU count/VRAM`. `tests/test_loop_guards_and_compat.py:470-486` tests only `install_cuda.sh --dry-run`, never the generated launcher.
   - **Fix:** Validate `TP == "1"` and reject `--tensor-parallel-size* != 1` inside the generated launcher, align `install_cuda.sh:6, 36, 41` help text with `TP=1`, and add launcher validation coverage.

2. **`H2` [Muse `H2` + Verified & Reproduced] `B4` hot-swap `reload_loop_adapters` and `SlicedLoRALinear.update_slices_` are non-atomic: failed reload wipes live adapters to `T=1` zero-init.**
   - **Evidence:**
     - `modeling_looped_qwen3_5.py:513-542` and `modeling_looped_qwen4_exp.py:457-486` overwrite `self.loop_cfg.ckpt_path` (`:514`), zero every live adapter via `self._zero_all_adapters()` (`:516`), and mutate `self.loop_cfg` via `refresh_loop_cfg_from_ckpt_json` (`:531`) *before* `st_torch.load_file(ckpt_path)` (`:542`) or checking topology/shapes in `_attach_layer_loras` (`:578-613`). `resolve_adapter_checkpoint` (`modeling_looped_qwen3_5.py:144`) also returns nonexistent local path strings raw instead of failing closed upfront.
     - `layers.py:353-372` (`SlicedLoRALinear.update_slices_(..., allow_partial=True)`) calls `self.zero_slices_()` (`:353`) *before* verifying `(start, end) in range_to_idx` (`:357`) and tensor shapes (`:365`).
     - **CPU Reproduction:** After loading `sparse_p`, invoking `causal.reload_loop_adapters(str(dense_p))` raises `RuntimeError`, yet post-failure forward output diverges from the prior sparse output (`max |diff| = 0.292061`) and collapses bit-exact (`0.0`) to `T=1` identity (`tests/test_loop_guards_and_compat.py:626-634` asserts only the `RuntimeError`, never post-failure state preservation).
   - **Fix:** Implement two-phase hot-swap: resolve/load JSON + safetensors and validate all keys, slice topologies, and tensor shapes first; commit `zero_slices_()`, `.copy_()`, and `loop_cfg` updates only after all checks succeed. Add a post-failure output/weight invariance assertion.

3. **`H3` [Muse `H3` + Verified & Reproduced] `B1` regression: `LoopConfig.from_metadata` and `FlashLoopConfig.from_metadata` crash (`TypeError`) on flat JSON or `T_max` inside `loop_config`.**
   - **Evidence:**
     - `looped_qwen38.py:324-333` (`LoopConfig.from_metadata`) constructs `lc = dict(meta.get("loop_config", meta))`, translates `"T_max"` only from top-level `meta` (`:330-331`), and unpacks `cls(**lc)` (`:333`) without filtering to `dataclasses.fields(cls)`. `looped_qwen38_flash.py:95-100` (`FlashLoopConfig.from_metadata`) has the same `cls(**lc)` defect and lacks v1 defaults.
     - **CPU Reproduction:** Calling `LoopConfig.from_metadata` on flat metadata (`{"version": 2, "core_start": 24, "core_end": 40, "T_max": 4}`) or nested metadata containing `"T_max"` inside `"loop_config"` raises `TypeError: LoopConfig.__init__() got an unexpected keyword argument 'version'` / `'T_max'`.
   - **Fix:** Translate `"T_max"` -> `"t_max"` (removing `"T_max"`) from both `meta` and `lc`, filter `lc` to `{f.name for f in dataclasses.fields(cls)}` prior to `cls(**lc)` in both `LoopConfig` and `FlashLoopConfig`, and test flat/nested/v1/v3 schemas.

4. **`H4` [Muse `H4` + Verified] `B3` vLLM `thinking=False` gating is model-global rather than per-request or per-token; mixed batches remain ungated.**
   - **Evidence:** `modeling_looped_qwen3_5.py:455-459, 662-667, 739-747` and `modeling_looped_qwen4_exp.py:365-369, 592-596, 674-682` hold one model-global scalar buffer `cd_thinking_buf` (toggled via `worker_ext.py:31-33`) and unconditionally pass `thinking=True` to `outlier_guarded_loopcd_hidden` (`:746` / `:681`). `compute_thinking_token_mask` (`loop_guards.py:63-96`) is unreferenced outside tests. In mixed continuous-batching `vLLM` serving (thinking + direct requests in one batch), toggling `set_loop_cd_thinking` affects all concurrent requests — yet `PR_DRAFT_LOOPEDQWEN.md:16` claims *"so non-thinking requests preserve `omega = 0.0`"*.
   - **Fix:** Wire per-request / per-token `<think>...</think>` span tracking into the vLLM forward path (respecting next-token alignment) or re-scope `set_loop_cd_thinking` in code, `README.md`, and `PR_DRAFT_LOOPEDQWEN.md` explicitly as an engine-wide global toggle.

5. **`H5` [Muse `H5` / Vibe `L3` + Verified & Reproduced] Opt-in `loop_guards.py` paths (`outlier_rms_thresh > 0`, `riccati_rho_guard > 0`) fail `torch.compile(..., fullgraph=True)` and CUDA-Graph capture via `.item()` host syncs.**
   - **Evidence:** Both `LoopedQwen3_5Model` (`modeling_looped_qwen3_5.py:430`) and `LoopedQwen4ExpModel` (`modeling_looped_qwen4_exp.py:329`) are decorated with `@support_torch_compile(...)` and serve under CUDA Graphs by default. While default OFF settings (`outlier_rms_thresh=0.0`, `riccati_rho_guard=0.0`, `thinking=True`) compile cleanly, `outlier_guarded_loopcd_hidden` invokes `.item()` + data-dependent Python branching (`loop_guards.py:132, 139, 148`), `riccati_damp_step` invokes `.item()` + `_require` (`loop_guards.py:241, 256, 263`), and `compute_thinking_token_mask` loops on `.item()`/`.tolist()` (`loop_guards.py:83-84`).
   - **CPU Reproduction:** `torch.compile(..., fullgraph=True, backend="eager")` succeeds for `outlier_rms_thresh=0.0` (`OK`), but fails for `outlier_rms_thresh=8.0` (`Unsupported: torch.* op returned non-Tensor`) and fails on `riccati_damp_step` (`UserError: Could not guard on data-dependent expression`). Furthermore, `if self.loop_cfg.riccati_rho_guard > 0.0` (`modeling_looped_qwen3_5.py:727`, `modeling_looped_qwen4_exp.py:662`) is baked at trace time.
   - **Fix:** Replace `.item()` and data-dependent `if` branches in `outlier_guarded_loopcd_hidden` and `riccati_damp_step` with pure-tensor `torch.where` ops (gating scalar diagnostic reporting behind `not torch.compiler.is_compiling()` or an eager-only flag) and document graph/compile requirements accurately.

---

### `MED` Severity Findings

1. **`M1` [Muse `M1` + Verified & Reproduced] Hot-swap `refresh_loop_cfg_from_ckpt_json` leaves stale `cd_omega_buf` and omits `cd_thinking_buf` / guard refreshes.**
   - `modeling_looped_qwen3_5.py:248-277, 626-630` and `modeling_looped_qwen4_exp.py:568-572`: hot-swapping from `dense_p` (`loop_cd_omega=0.22`) to `sparse_nojson` (no `.json` or omitted `loop_cd_omega`) leaves `new_omega is None`, so `cd_omega_buf` stays stuck at `0.22` (reproduced!). `loop_cd_thinking`, `loop_cd_outlier_thresh`, and `riccati_rho_guard` are never refreshed on reload, and lines `:617-624` rebind buffer attributes on device mismatch instead of copying in-place.
   - **Fix:** Re-resolve and refill `cd_omega_buf` and `cd_thinking_buf` in-place on every successful reload.

2. **`M2` [Muse `M2` + Verified & Reproduced] `"none"` startup leaves `_loras_topology_frozen == False`, allowing post-capture wrapper creation on first `reload_loop_adapters`.**
   - `modeling_looped_qwen3_5.py:517-528` and `modeling_looped_qwen4_exp.py:461-472` return early when initial `ckpt_path is None` before setting `_loras_topology_frozen = True` (reproduced: `_loras_topology_frozen: False` at startup, then `reload_loop_adapters(dense_p)` succeeds and wraps bare linears post-init).
   - **Fix:** Set `_loras_topology_frozen = True` after initial `load_loop_adapters()` completes (or enforce `_loop_adapters_loaded` when freezing topology).

3. **`M3` [Muse `M3` + Verified & Reproduced] `B5` misses `residual_refine` `residual_gates`, `LoRALinear.__init__` omits `_max_slot`, and MLX `set_pass_context` retains stale `_max_slot`.**
   - `looped_qwen38.py:1125`, `looped_qwen38_flash.py:1016`, and `modeling_looped_qwen4_exp.py:506-511, 659` index `residual_gates[p - 1]` / `residual_gates.{p - 1}` without clamping via `max_slot = T_max - 2`.
   - `looped_qwen38.py:379` reads `self._max_slot` without initializing `self._max_slot = None` in `LoRALinear.__init__` (reproduced: `hasattr(ll, "_max_slot") == False`), and `set_pass_context(..., max_slot=None)` (`:388`; `LoRAPair` in `looped_qwen38_flash.py:156`) retains prior `_max_slot`. `layers.py:27-29` also re-parses `VLLM_LOOPED_CLAMP_PASS_IDX` on every call.
   - **Fix:** Initialize `self._max_slot = None` in `__init__`, reset on explicit `max_slot=None`, clamp `residual_gates` via `max_slot`, and parse `VLLM_LOOPED_CLAMP_PASS_IDX` once at config resolution.

4. **`M4` [Muse `M4` + Verified & Reproduced] `SlicedLoRALinear.update_slices_(allow_partial=False)` omits the `-O`-safe shape validation claimed by `B6`.**
   - `layers.py:341-351` validates slice count and `(start, end)` ranges, then calls `.copy_()` directly without checking shapes; passing `(2, 1)` into a `(2, 8)` buffer silently broadcasts (`sum = 16.0`, reproduced) instead of raising `ValueError` (only `allow_partial=True` at `:365-370` validates shapes).
   - **Fix:** Validate `(a_t.shape, b_eff_t.shape)` against buffer shapes identically in both `allow_partial=False` and `allow_partial=True`.

5. **`M5` [Muse `M5` + Verified] Riccati `||prev_delta|| <= 1e-12` bypass, `rms_match_fp32` outlier distortion, and unwired `EchoLock`.**
   - `loop_guards.py:250`: when `n_prev <= 1e-12`, damping is bypassed and `rho_hat` reports `0.0` regardless of `||step||`.
   - `loop_guards.py:144-148`: `rms_match_fp32(h_cd, mf)` computes token RMS including massive outlier coordinates (`141.0`) before restoring `mf` on outliers, skewing normal-channel scaling when non-outlier variance shifts.
   - `norm_gated_echolock_halt` (`loop_guards.py:309-389`) has no vLLM/MLX caller, and `tests/test_loop_guards_and_compat.py:686-702` never asserts `should_halt == True` prior to `t_max`.
   - **Fix:** Handle zero-`prev_delta` explicitly, compute `rms_match_fp32` on active channels (or document norm preservation), label `EchoLock` standalone in `PR_DRAFT_LOOPEDQWEN.md`, and add an early-halt (`T < t_max`) positive test.

6. **`M6` [Muse `M6` + Vibe `L1` + Verified] Footprint parity (`53.55` vs `53.79 GB`), estimator assumptions, and missing guard-enabled vLLM integration tests.**
   - `PR_DRAFT_LOOPEDQWEN.md:34` writes `~53.55 GB -> ~15.72 GB`, whereas `form_a_u1_quant.py:469-470`, `STAGE1_REPORT.md:22`, and `STAGE1_VERDICT.json:77-78` report **`53.79 GB -> 15.72 GB`** (`26,893,352,960` params, decimal GB `1e9`).
   - `estimate_qwen38_27b_u1_footprint` counts untied `2 * vocab_size * hidden_size` at `4.5 bpw` and `L0/L63` at `MXFP8 8.25 bpw`, though `form_a_u1_quant.py` implements no `MXFP8` quantizer and no vLLM model loader wiring.
   - `tests/test_loop_guards_and_compat.py` instantiates `LoopedQwen3_5ForCausalLM` only with `loop_cd_outlier_thresh=0.0` and `riccati_rho_guard=0.0`, leaving both vLLM guard hooks and `LoopedQwen4Exp` guard paths unexercised by integration tests.
   - **Fix:** Align `PR_DRAFT_LOOPEDQWEN.md:34` to `53.79 GB -> 15.72 GB` (noting decimal GB + estimator scope) and add vLLM mock integration tests with non-zero guard thresholds on both `Qwen3_5` and `Qwen4Exp`.

7. **`M7` [Muse `M7` + Verified & Reproduced] Inbound `EXP-Q95` (`sililoop_inbound_proto.py`): `kl_tail` clamp biases sparse KL (`+0.288`), `tau` behavior on `T=2` / `T>T_train`, and non-atomic `PreFoldedHotSwapLinear`.**
   - `sililoop_inbound_proto.py:342` clamps `kl_tail` individually at `min=0.0`; when `q_tail > p_tail`, the exact 2-bin grouped tail term `p_tail * log(p_tail / q_tail)` is negative, so clamping it individually inflates `kl_loss` (`2.6413` vs exact `2.3531` in CPU reproduction, `+0.2882` bias) and drops tail-shrinkage gradient.
   - `sililoop_inbound_proto.py:130`: `tau = p_idx / max(1, total_passes - 2)` yields `0.0` for commit pass `p=1` at `T=2` vs `1.0` at `T=3`, and remains in `[0, 1]` for `T > T_train` (interpolation, not extrapolation `> 1`).
   - `PreFoldedHotSwapLinear.update_slices_` (`:227`) zeroes slices prior to checking ranges/shapes.
   - **Fix:** Remove the per-term `min=0.0` clamp on `kl_tail` (clamp `kl_top + kl_tail` jointly if needed), verify `tau` convention on `T=2`/`T>T_train` prior to GPU runs, and validate ranges/shapes before `zero_slices_()`.

---

### `LOW` Severity Observations

1. **`L1` [`Muse L1` + Verified & Reproduced] `form_a_u1_quant.py` Wagner `A_16` pair-flip decoder is non-optimal (`51/200` vs brute-force) and `scales_f16` overflows on extreme `amax`.**
   - `quantize_a16_fast_torch` (`form_a_u1_quant.py:145-156`) always returns a valid `0`-syndrome `A_16` point, but restricts even-weight odd-syndrome corrections to weight-2 pairs `(j, j ^ syn)`; brute-force over all $2^{16}$ floor/ceil lattice points found `51/200` random Gaussian samples had a closer valid `A_16` point via weight-4 flips (`max_gap = 0.887827`). Also `pack_u1_group32_45bpw` (`:176`) overflows `scales_f16` to `inf` when `amax > 406124.8` (`NaN` in `z_q`, reproduced). Add a finiteness guard on `scales_f16`.
2. **`L2` [`Both` (`Muse L2` / `Vibe L2`) + Verified] `vllm_looped_qwen38/README.md` omits new env vars & `run_mlx.py` overrides metadata `loop_cd_omega`.**
   - `vllm_looped_qwen38/README.md:29-37` omits `VLLM_LOOPED_THINKING`, `VLLM_LOOPED_CD_OUTLIER_THRESH`, and `VLLM_LOOPED_RICCATI_RHO_GUARD`.
   - `scripts/run_mlx.py:86-98` forces `omega = 0.15` (`T >= 3`) when `--omega` is unset even if `ckpt.json` sets another `loop_cd_omega`, prints `omega={omega}` (`:146`) even when `--no-thinking` gates it off, and leaves `--passes` range-unchecked (`install_cuda.sh` `--passes` likewise unchecked).
3. **`L3` [`Muse L2, L3` + Verified] Test & CLI polish details.**
   - `track/test_s199_inbound.py:159` asserts always-true `abs(ref_lp) >= 0.0`.
   - `scripts/eval_v31_regressions_m2.py:45` `.split("\n")` leaves trailing `\r` on CRLF inputs (`.rstrip("\r")` is safer).
   - `scripts/export_mlx_serve_pack.py:329-337` checks `--num-passes 1..8` only after `--probe-local` early exit.
   - `aletheia 2.1.0 audit-check --safety-scan --include-host-hygiene` flagged `2` pre-existing `CYA-GAP-05` (`host_home_tilde_dependency`) hits in upstream `README.md:63,87`.
4. **`L4` [`Vibe L4` + Verified] Clean outbound vs internal leak boundary.**
   - `loopedqwen_p1_form_a.patch` (`8820e1b7...`) and `PR_DRAFT_LOOPEDQWEN.md` (`fb3a36cf...`) contain **`0`** internal expedition/swarm IDs and **`0`** home-directory leaks (`track/` prototype/verdict files carry internal IDs strictly for internal use and must never be pushed externally).

---

## 3. Deterministic CPU-Only Verification Ledger

1. **`3x -I` Parity (`tests/test_loop_guards_and_compat.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0` across all 3 modes with bit-identical stdout (`882 B`, `sha256: 1259f79caf155e1e31904ddfc7275c93e40d15df231f0317c8dfff9d189f8e01`): `max_passes=8`, `strict_shape_raise=true`, `tp1_guard=true`, `b3_thinking_gate=true`, `b4_zero_and_ptr_safe=true`, `b5_tmax_clamp=true`, `echolock_t_min2=true`, `riccati_rho_p3=0.58`, `actual_bpw=4.5`, `sqnr_u1_db=27.775` vs `had=20.589` vs `contig=19.235`, `qwen38_27b_u1_gb=15.72`.
2. **`3x -I` Parity (`track/test_s199_inbound.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0` across all 3 modes with bit-identical stdout (`496 B`, `sha256: bc923922a1cdb315346a960233c1f94c80ad9df9b0ac8547df4aa4b89e65f86b`): `zero_init_t1_t3_diff=0.0`, `commit_vs_scratch_diff=2.23115`, `t5_max_rho_hat=0.58`, `t5_max_leak=4.292760481428466e-17`, `data_ptr_preserved=true`, `stale_slice_zeroed=true`, `lam_stop=0.5`, `below_stop_penalty=0.0`, `above_stop_penalty=2.6286`.
3. **Upstream `HF_HUB_OFFLINE=1 tests/test_vllm_flash_plugin.py` & `pytest`:**
   - **`PASS`** — `test_vllm_flash_plugin.py` exited `0` (`PASS: vLLM PyTorch LoopedQwen4Exp (including Round 2 invariants)`); `pytest -q -p no:cacheprovider` passed `2 passed in 1.25s`.
4. **`aletheia 2.1.0 audit-check` (`--scripts --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`track-s199-loopedqwen-symbiosis/`:** **`PASS`** (`RC=0`, `6/6` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` unseeded RNG, `0` safety findings, `0` ancestor permission findings, `r4_scripts_passed=1`).
   - **`snap/pr/` (`15` modified PR files):** `0` leaks, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `0` ancestor findings, `r4_scripts_passed=1`; `2` pre-existing `CYA-GAP-05` (`host_home_tilde_dependency`) findings in upstream `README.md:63,87`.
5. **Patch Parity, Internal Leak Scan & Independent Mathematical/Code Checks:**
   - `git diff e48b14fc6b..7619b8e4` SHA-256 matches `loopedqwen_p1_form_a.patch` (`8820e1b7251d8b8dfe2075e66a2469612a6434542d499633954fe431888d4af8`), `0` internal IDs / `/home/` leaks in `loopedqwen_p1_form_a.patch` and `PR_DRAFT_LOOPEDQWEN.md`, and all `7` artifact SHA-256s in `STAGE1_VERDICT.json` match actual files (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`).
   - Independent `ActGram-EF` check verified `||(L_chol @ L_chol^T) - H_damped^{-1}||_max = 6.217e-15` and `||L11^{-T} L21^T - (-H12 H22^{-1})||_max = 4.441e-16` with strict quadratic error reduction (`10.145 -> 7.901`, flipped sign `16.876`).
   - Independent finite-difference check verified `one_sided_stop_token_kl_guard` gradient parity (`0.653292` vs FD `0.653386`, diff `9.41e-05`).
   - Independent CPU reproductions confirmed `H2`, `H3`, `H5`, `M1`, `M2`, `M3`, `M4`, `M7`, and `L1` defects deterministically.
