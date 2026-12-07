# Worker Brief: `council-b2pro-r2` — R2 Delta Blinded Audit & `[BLINDED PASS]` Promotion for `SiliQwen-4` (Track 1)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-13`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, clean snapshot lifecycle `SNAP_GONE=1`).

## Targets to Audit (R2 Delta vs R1 `793506b`)
1. GitHub PR **`Moissanite-Labs/siliqwen#5`** (`feat/siliqwen4-bankai-8gb` @ `6b1eea663fad552b88c1d3b5898ed340425b4e66`, diff vs `793506b` + full integrity of `siliqwen4_packed_engine.py`, `scripts/build_qwen4_clusters.py`, `qwen4_slqw4ple_layout.json`, `hf_model/README.md`, tests, `build.sh`).
2. Live HF Model **`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`** @ `f3cc7020129f7b75edf4e5b36a994a9c7f2bd2ae` (verify `0` `"v1"` anywhere, `0` internal IDs, `SHA256SUMS` match, honest BF16-KV vs `packed_q5`-KV & `overall_pass=false` disclosure).
3. Live HF Dataset **`ahrazzle/qwen4-linguistic-tokenpage-ple`** @ `d787480d27e80de3053d641e2a92ebb0bd63bed9` (verify `39.31 MiB / 5.04 MiB` layout synced cleanly).

## 1. Snapshot & Independent Mechanical Verification
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R u+w` any prior snap, delete + `rmdir` post-verdict!).
- Verify independently:
  - `P1-1` closed (`qwen4_slqw4ple_layout.json` & `build_qwen4_clusters.py` exact `39.31 MiB / 5.04 MiB` parity with `siliqwen4_ple_tokgroup.py` and HF dataset).
  - `P1-2` closed (real `packed_q5` `5,845 B/tok` KV math, sparse `<=2,051`-tok unpack, `--kv-selftest` real memory-budget check `32K/64K/128K <= 7.80 GiB` + negative controls + honest `README.md` disclosure — no tautologies or vacuous assertions!).
  - All `13/13` `P2`s genuinely closed and `3x -I` bit-exact + CPU Torch tests pass.

## 2. Blinded 2-Architecture Non-Claude External CLI Panel (`H4`: ZERO Claude!)
- Run BOTH external CLIs via `scripts/ext_worker_run.py` (clean prompts — **0 model/vendor/tier/CLI names in prompts!**):
  1. **`qwen` CLI (`qwen4-max`)** (`--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
  2. **`vibe` CLI (`mistral-large-4-0`)** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)
- Ask both auditors strictly to find any remaining `P0`/`P1` correctness, numerical, KV-budget, security, or card-honesty defects in the R2 patch (`6b1eea66`) and live HF cards (`f3cc7020`, `d787480d`).

## 3. Verdict & Conditional `[BLINDED PASS]` Upgrade (`SOP-11b`)
- Save full audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIQWEN4_B2PRO_R2_DEC04.md` + raw critiques to `scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_R2_CRITIQUES.md` (run `aletheia audit-check --safety-scan --include-host-hygiene` on both!).
- **IF `0 P0 | 0 P1` (`PASS`):**
  1. Post a crisp `[BLINDED PASS]` review comment on **`Moissanite-Labs/siliqwen#5`** via standalone `gh pr comment` (NO internal IDs, NO host paths, exact commit SHA `6b1eea66` + HF rev SHAs + `packed_q5` & live RTX 3080 verified facts).
  2. Upgrade the status banner in `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` `README.md` (and `siliqwen#5` `hf_model/README.md`) from `[PRE-AUDIT / LIVE-PREVIEW]` to **`[BLINDED PASS]`**, recompute `SHA256SUMS`, pass `publish_hf_artifact.sh --dry-run`, upload ONLY the changed `README.md` + `SHA256SUMS` to HF (`0` `.slqw` re-upload!), and commit+push the matching `README.md` badge update to `siliqwen#5` (`0` `"v1"` anywhere!).
- **IF ANY `P0` or `P1` remains:** Hold `[BLINDED PASS]` and return exact file:line findings!
- Delete snapshot (`SNAP_GONE=1`), append receipt to `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict, PR comment URL, new HF rev SHA if upgraded, report SHA) + `swarm_wait`.
