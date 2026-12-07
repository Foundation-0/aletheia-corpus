# Worker Brief: `b2pro-hotfix-r3` — 5-Minute Closure of R2 `P1-1`, `P1-2` & `P2`s on `siliqwen#5` + HF Cards

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-13`, `SOP-20`, `H4` zero Claude, `$0.00` CPU-only, `0` `.slqw` re-upload, `0` `"v1"`).

## 1. Read R2 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILIQWEN4_B2PRO_R2_DEC04.md` (`sha256:bc682fea`).

## 2. Close BOTH Remaining Blocking `P1`s + Clean `P2`s
1. **Close `P1-1` (`190 MiB` vs actual `110.02 MiB` recurrent/scratch):**
   - Reconcile `siliqwen4_packed_engine.py:1622`, `hf_model/README.md:112`, `hf_dataset/README.md`, and tests to exact `siliqwen4_codecs.py:206,210` (`62.02 MiB` recurrent + `48.00 MiB` scratch = **`110.02 MiB`**), ensuring every single sum in the table matches exact byte arithmetic (`<= 8.00 GiB` nominal at `128K` with `184/256` experts).
2. **Close `P1-2` (Nominal `8.00 GiB` vs Tested RTX 3080 Laptop `7.7087 GiB` usable / `7.5418 GiB` free):**
   - Explicitly add an honest hardware-headroom note & exact `--vram-experts` table to `hf_model/README.md` (`:112`) and `hf_dataset/README.md` (`:102`) showing BOTH:
     - Nominal `8.00 GiB` GPU oracle budget (`184/256` VRAM experts: `32K/64K/128K` exact GiB using `110.02 MiB` recurrent+scratch), AND
     - Real desktop/laptop GPU with display compositor overhead (tested RTX 3080 Laptop: `7.7087 GiB` CUDA-usable / `7.5418 GiB` initial-free per `rtx3080_8gb_nvml_bench.json:29,31`) with exact computed `--vram-experts` setting (e.g. `160/256` or `152/256`, verified by exact byte math in `--kv-selftest`!) that keeps `64K` and `128K` strictly `<= 7.50 GiB` on laptop!
3. **Close all clean `P2`s (`9` listed in `AUDIT_SILIQWEN4_B2PRO_R2_DEC04.md`)** without breaking any existing test!

## 3. Verify & Push (`SOP-11b` + `SOP-13`)
- Run `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`) + CPU Torch `3/3` + `--kv-selftest` + `verify_slqw4_archive` + `audit-check` + `publish_hf_artifact.sh --dry-run 2/2`.
- Commit & push to `Moissanite-Labs/siliqwen#5` (`feat/siliqwen4-bankai-8gb`, standalone `git -C <dir> push`).
- Sync ONLY changed text/README/SHA256SUMS files to `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` and `ahrazzle/qwen4-linguistic-tokenpage-ple` (`0` `.slqw` re-upload, `0` `"v1"`, keep `[PRE-AUDIT / LIVE-PREVIEW]` until R3 passes).
- Write `$HOME/Projects/expedition/scratch/B2PRO_HOTFIX_R3_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, git SHA, HF rev SHAs, P1/P2 closures, test verdicts) + `swarm_wait`.
