# 2-Line Surgical Fix for Modal FUSE `AF_UNIX` `Errno 95` (`TMPDIR=/tmp`) in `wc-opti`

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V4_RECEIPT.md` (bounded slice) — live H200 `smoke-1h` (`86s`, `+$0.25`) loaded all `1188/1188` shards of **`Gemma-4-31B-it @ 842da379` in `22s`** (`bf16`, `sdpa_flex_sliding`, `LoRA(r=32)`, live WC P441 `msg: 2->3`!) and failed right at `Applying chat templates` ONLY because `build_container_env()` (`modal_halo_orthtriad_h200.py:352`) set `TMPDIR=/opti_vol/tmp` (Modal FUSE volume, which rejects `AF_UNIX` `socket.bind()` `Errno 95: Operation not supported` inside `datasets.map(num_proc=12)` `SyncManager`)!

## Exact Surgical Fix (`wc-opti` ONLY — Do NOT touch `wc-spec` or `wc-showcase#1`!)
1. **Fix `build_container_env()` (`modal_halo_orthtriad_h200.py:352` and any related env helper):**
   - Set `TMPDIR="/tmp"` (and `TEMP="/tmp"`, `TMP="/tmp"` if set) in `build_container_env()` so Python `tempfile` / `multiprocessing` `SyncManager` creates `AF_UNIX` sockets on local POSIX `/tmp` (NOT FUSE `/opti_vol/tmp`!).
   - Keep large caches (`HF_DATASETS_CACHE`, `TRITON_CACHE_DIR`, `TORCHINDUCTOR_CACHE_DIR`, etc.) on `/opti_vol/...` if safe on FUSE, OR double-check whether `torch.compile`/`triton`/`vllm`/`datasets` creates Unix domain sockets or `flock` locks inside any other `/opti_vol/*` dir (note: `XDG_RUNTIME_DIR` or `TMPDIR` must NEVER point to FUSE `/opti_vol`!).
   - Also check `HALO_DATASET_NUM_PROC` / `dataset_num_proc` in HALO `v1.3.0`'s source (installed locally!) so `datasets.map` works cleanly on Modal (set `HALO_DATASET_NUM_PROC=1` or verify `dataset_num_proc: 1` in YAML ONLY if valid under `HaloArgumentParser(allow_extra_keys=False)`! Remember: test EVERY YAML against real `HaloArgumentParser(allow_extra_keys=False)`!).
2. **Add R5 Regression Test:**
   - Update/add an R5 test in `test_orthtriad_qsi_gate.py` verifying `build_container_env()["TMPDIR"] == "/tmp"` (strictly local POSIX path, NEVER `/opti_vol*`), AND testing `socket.socket(socket.AF_UNIX).bind(...)` inside `TMPDIR` + real `HaloArgumentParser(allow_extra_keys=False)` on all 3 stage YAMLs!
3. **Verify & Push (`$0` spend, ZERO secrets):**
   - Run `3x -I -B` on `wc-opti` `unittest` + `pytest` + `3/3` Modal dry-runs + `aletheia audit-check --safety-scan --strict-ancestors PASS` (`PYCACHE/LAKE/WEIGHTS=0`).
   - Confirm `modal --profile ahraz-arifuddin app list` = `0` running, `wc-spec` & `wc-showcase#1` untouched.
   - Commit & push cleanly to `wc-opti` (standalone `git -C ... push`).
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_TMPDIR_FIX_RECEIPT.md` with exact commit SHA + SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
