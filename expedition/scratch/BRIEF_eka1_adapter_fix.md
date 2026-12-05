# Brief: `eka1-adapter-fix` — Close All R1 Audit Defects (`1 P0 + 6 P1 + P2s`) on `scratch/eka1_adapter/` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO edits to `sili-vertical` or `scratch/track2b_v2/`, ZERO local GPU/weight downloads).

## Audit Report to Close
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_EKA1_ADAPTER_R1_DEC05.md` (`sha256:2fafaf29f755256d5c115673fb2e1097054e6c3a5090a5f42b2610434a357bf5`) in `<=120L` slices.
- Close EVERY blocking defect cleanly in `$HOME/Projects/expedition/scratch/eka1_adapter/`:
  1. **`P0-1`:** Fix `build_v5_routing_fields` + `DRY_RUN_EKA1_MANIFEST.json` so `global_head_dim` and `attn_mask` (MLA compressed/absorbed KV stride + `K_EQ_V` bit `0x25` / exact dim `320` or whatever exact upstream `kv_lora_rank + qk_rope_head_dim` dictates — verify exact formula against `config.json` AND Track 2B `sili_vertical.h` read-only!) are 100% consistent across code, manifest, and receipt, with zero KV under-allocation or stride mismatch!
  2. **`P1-1`:** Fix `apply_megatron_mla_rope` so `rotary_interleaved` (`False` vs `True`, matching `config.json`) actually switches the exact half-split vs interleaved RoPE path (no dead branch!), with exact numerical test covering BOTH `rotary_interleaved=False` and `True`.
  3. **`P1-2`:** Harden `read_and_verify_slqw5` to fail closed on missing/malformed/type-mismatched/corrupted `manifest["tensors"]` and `v5_ext` fields (strict `type(x) is int`, bounds, required keys, schema check).
  4. **`P1-3`:** Read `$HOME/Projects/sili-vertical/include/sili_vertical.h` (or wherever `family_id` / `attn_mask` enums live — READ-ONLY!) and resolve `family_id=10` / `0x21` vs `sili_vertical.h` (`9`/`0x1F`) honestly: document the exact required header bump patch in `EKA1_ADAPTER_RECEIPT.md` + emit explicit header-contract constants (`REQUIRES_HEADER_ENUM_BUMP=True` / exact C patch diff preview in receipt) so there is zero silent out-of-range enum emission!
  5. **`P1-4`:** Fix `EKA1_ADAPTER_RECEIPT.md` & code assertions to accurately distinguish upstream `router.weight` BF16 dtype vs packed `.slqw v5` `FP32_RAW` promotion (zero false claim that upstream `moe_router_dtype=fp32`!).
  6. **`P1-5`:** Bound `read_safetensors_subset_raw` with strict max-bytes / max-elements / strided-slice limits + `O_RDONLY|O_NOFOLLOW` / `fstat` / overflow checks (`b > limit or a > limit - b`) matching Track 2B v5 fail-closed hygiene.
  7. **`P1-6`:** Fix `evaluate_stage2_sqnr_gate` to verify full per-tensor / full `codec_histogram` coverage & calibrated per-codec SQNR floors (catching missing/dropped tensors, not just checking codec-name set!).
  8. **`P2` Hardening:** Address the `P2` items in `AUDIT_EKA1_ADAPTER_R1_DEC05.md` where clean & honest (specifically realistic CUDA runtime + allocator reserve accounting in VRAM headroom budget, clearly showing NVFP4 vs BF16 64K-ctx headroom with explicit CUDA-context reserve).
- Add explicit domain-valid **R5 negative-control tests** in `test_eka1_adapter.py` reproducing EVERY single `P0-1` and `P1-1..P1-6` failure mode and verifying fail-closed rejection!
- Run `5x -I` (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) confirming bit-exact SHA-256 across all runs + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/eka1_adapter --safety-scan`.
- Update `$HOME/Projects/expedition/scratch/eka1_adapter/EKA1_ADAPTER_RECEIPT.md` with R1 Closure Table (`P0-1`, `P1-1..P1-6`, `P2`s) and new SHA-256s.
- **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
