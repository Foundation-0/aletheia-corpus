# Worker Brief: `b2pro-hotfix-r2` — Close P1-1, P1-2 & P2s on `siliqwen#5` + HF `SiliQwen-4-35B-A3B-8GB-B2-Pro`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-13`, `SOP-20`, `H4` zero Claude, `$0.00` — NO re-quantization of `siliqwen4_b2.slqw`, NO GPU model load unless lightweight `<200 MiB` unit check).

## 1. Read Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILIQWEN4_B2PRO_LIVE_DEC04.md` (and `scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_LIVE_CRITIQUES.md` for exact line refs).
- Locate the live `siliqwen` repo checkout on `feat/siliqwen4-bankai-8gb` (at `793506b`, PR `Moissanite-Labs/siliqwen#5`) and local HF staging dirs under `$HOME/hf-releases/` for:
  1. `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` (NEVER add `"v1"` anywhere!)
  2. `ahrazzle/qwen4-linguistic-tokenpage-ple` (if `qwen4_slqw4ple_layout.json` is staged/published there too).

## 2. Mandatory Fixes (Close BOTH P1s + Clean P2s)
1. **Close `P1-1` (Stale R1 `159.99 MiB / 139030` vs `39.31 MiB / 5.04 MiB`):**
   - Update `scripts/build_qwen4_clusters.py` (`597-601, 677-680`) and regenerate `qwen4_slqw4ple_layout.json` (`3-4, 11-12, 73-75`) so they match `siliqwen4_ple_tokgroup.py:86-97` (`39.31 MiB` / exact `5.04 MiB` — also reconcile the `5.04` vs `5.05 MiB` `P2` nit everywhere!).
   - Sync updated `qwen4_slqw4ple_layout.json` to `ahrazzle/qwen4-linguistic-tokenpage-ple` (and `tokenpage#14` only if that file exists there — check!).
2. **Close `P1-2` (BF16 KV `23,040 B/tok` vs `32K/64K/128K` `8 GiB` Budget):**
   - In `siliqwen4_packed_engine.py` (`881-887, 905-918`), implement a real **`kv_cache_mode` (`"packed_q5"` / `"bf16"`)**:
     - `"packed_q5"` (default for `>=16K` or explicit): real quantized packed KV + `idx_k` storage (e.g., `Q5` / `int4` group-quantized K/V with exact per-group scales so `32K/64K/128K` strictly fits `< 7.8 GiB` total VRAM alongside `6.872 GiB` GPU resident weights!), WITH exact deterministic CPU unit tests verifying (a) `KV` byte count at `32K`, `64K`, `128K` satisfies `6.872 GiB + kv_bytes + scratch <= 7.80 GiB`, and (b) packed KV decode matches BF16 KV within tight numerical tolerance on mock tensors!
     - `"bf16"`: exact full-precision reference path used in the live `RTX 3080 8 GiB` prompt smoke (`max_ctx` honestly documented as `<= 16K–24K` under `bf16` KV vs `32K–128K` under `packed_q5`).
   - Update `hf_model/README.md` (`:110` and throughout) with crystal-clear, honest scope disclosure: exact distinction between the live `RTX 3080` short-prompt BF16-KV smoke (`7.156 GiB` peak VRAM) and the `packed_q5` KV mode for `32K/64K/128K`, PLUS honest framing of `overall_pass=false` (pure-Python ref `0.15 tok/s` vs C++/CUDA native speed target), `0x400`/`0x448` NVML mask, and `55.5B`/total param count accounting (`P2` framing fixes!).
3. **Close Easy `P2`s (`13` total listed in audit report):**
   - Fix every clean `P2` from the report (`5.04/5.05 MiB`, docstring `:11`, KN `:364`, untiled `E8` helper guard, `return_dq`, `mmap`/LoRA bounds checks, `UE8M0 0xFF` guard, gates, `VERDICT` nit, `build.sh:15,25`). Document any deferred `P2` honestly if truly out of scope for `$0` hotfix.

## 3. Verification & Live Push (`SOP-11b` + `SOP-13`)
1. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL Python tests in `siliqwen` (verify bit-exact SHA-256).
2. Run CPU PyTorch mock/parity tests via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), including the NEW `packed_q5` vs `bf16` KV memory-budget & parity test!
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene` on modified files (`0` leaks, `0` host paths, `0` internal IDs in HF cards, `WEIGHTS=0` in git).
4. Commit & push to `Moissanite-Labs/siliqwen` branch `feat/siliqwen4-bankai-8gb` (PR `#5`, standalone `git -C <dir> push` command).
5. Re-sync updated `README.md`, code/metadata files, and recomputed `SHA256SUMS` to `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` (do NOT re-upload the unchanged `14.67 GiB` `.slqw` blob — update only changed text/json/manifest files + `SHA256SUMS` via `publish_hf_artifact.sh` or `hf upload` after `publish_hf_artifact.sh --dry-run` PASS!) and `ahrazzle/qwen4-linguistic-tokenpage-ple` if `qwen4_slqw4ple_layout.json` changed there. Keep `[PRE-AUDIT / LIVE-PREVIEW]` tag until R2 delta audit passes!
6. Write concise receipt `$HOME/Projects/expedition/scratch/B2PRO_HOTFIX_R2_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
7. Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new git SHA, HF rev SHAs, P1/P2 closure tally, test verdicts) + `swarm_wait`.
