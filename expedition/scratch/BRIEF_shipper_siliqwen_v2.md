# Worker Brief: `shipper-siliqwen-v2` — Publish Certified `SiliQwen 2.0` (`203.89 tok/s`, `1,430.17 tok/s` `B=16`) to Hugging Face (`ahrazzle/SiliQwen-2.0`), Upgrade `SiliQuant Flagships` (`pos 0`), & Ship `Moissanite-Labs/siliqwen` V2 PR (`SOP-13` / `SOP-14` / `SOP-15`)

## Mission & Strict Constraints (`SOP-13` / `SOP-14` / `SOP-15`)
- **CPU-ONLY PUBLISHING & REPO SHIPPER.** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), NEVER touch `track-s194-siliqwen-v2/` original verified receipt files (read-only copy!), NEVER touch `track-s199*`.
- **HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` RULE:** NEVER invoke Claude anywhere.
- **MANDATORY `aletheia-hf-publish` SKILL:** Read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (and `references/RESEARCH_MODEL_CARD_TEMPLATE.md` + `scripts/publish_hf_artifact.sh`) in bounded slices BEFORE staging or uploading!
- **ZERO INTERNAL IDs (`GATE_INTERNAL_IDS=PASS`):** ZERO mentions of `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`/`#49xx`, or `unix_home_path` anywhere in HF model cards, HF files, GitHub PR files, commit messages, or Issue comments!
- **EXACT INHERITED LICENSE:** Inherit `Apache-2.0` from `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`).

## Deliverable 1 — Public Hugging Face Release `ahrazzle/SiliQwen-2.0` (`SOP-13`)
1. Stage cleanly in `$HOME/hf-releases/SiliQwen-2.0/` (NEVER put weights inside `expedition/`!):
   - Copy verified `$HOME/hf-releases/siliqwen-2.0-stage1/siliqwen_2.0_u1_mxfp8.slqw` (`912,714,688 B`, `sha256=b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564`), `config.json`, `verification_receipt.json` (resync `file_sha256` after any clean metadata update), clean `run_siliqwen2_inference.py`, tokenizer files from `Qwen/Qwen2.5-1.5B-Instruct` (verified via SHA-256 + leak scan), `LICENSE` (`Apache-2.0`), and `SHA256SUMS` (`100%` `sha256sum -c` OK!).
   - Write `README.md` strictly following **`RESEARCH_MODEL_CARD_TEMPLATE.md`** (Google Gemma-4 clean formatting style + full research technical depth, `0` internal IDs!):
     - Clearly present **Sloane `Had.16.3` + Zero-Permutation Activation-Gram Error Feedback (`U-1`)** + `L0/L27` MXFP8 outlier protection (`4.73 bpw` file / `4.500 bpw` linear payload), `44.055 dB` mean Output SQNR (`+4.893 dB` over `SiliQwen 1.0`, `28/28` layers, `p = 0.00025`).
     - Full held-out NLL table vs Dense BF16 & `SiliQwen 1.0` (`WT2: 2.8495 vs 2.8024 / 2.9899`; `GSM8K: 1.3276 vs 1.3222 / 1.4623` — `96.1%` quantization loss erased; `Countdown: 2.5043 vs 2.5467 / 2.7924`), plus live `1,008`-token CUDA `--eval-nll` parity (`3.0808` vs `3.0852`, `64`-tok `cos = 0.999972` / `vs BF16 0.994237`).
     - Bare-metal `sm_86` CUDA Graph (`49/49` kernels `<= 48` reg, `0 B` spill, `0 LDL/STL`, `compute-sanitizer 0` errors, `100%` device `fmix32` IRIS, `Hamming(72,64)` SECDED + arbitrary-`(B, t)` DED rollback, `B=1 @ 128K` / `B=16 @ 8K` `4.58 GiB` arena):
       - **`B=1 (t=128)`:** **`203.89 tok/s`** (`4.905 ms/tok`, `t=1024: 187.01 tok/s`)
       - **`B=16 (t=128)`:** **`1,430.17 tok/s`** (`11.187 ms`)
     - **Mandatory NVML Energy Efficiency & Power Profile** (`nvml_avg_power_w`: `71.46 W` `B=1` / `79.93 W` `B=16`; `energy_j_per_tok`: `0.3550 J/tok` `B=1` / `0.0563 J/tok` `B=16`; `energy_tok_per_j`: `2.817 tok/J` `B=1` / `17.775 tok/J` `B=16`; `peak_temp_c`: `66°C` / `68°C`; `energy_wh_run` from receipt) + exact verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
     - Note honestly static weight-payload IRIS scope (not dynamic KV cache).
2. Run `publish_hf_artifact.sh` / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` + `$HOME/.local/bin/hf` CLI to audit (`GATE_INTERNAL_IDS=PASS`, `0` leaks, `SHA256SUMS` OK) and upload to public **`ahrazzle/SiliQwen-2.0`**!
3. **Update HF Collections (`SiliQuant Flagships` `pos 0`):**
   - Inspect `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` and `ahrazzle/siliquant-stratified-lattice-quantized-llms*`.
   - Ensure `ahrazzle/SiliQwen-1.0` is preserved inside the broader `siliquant-stratified-lattice-quantized-llms` collection, remove `ahrazzle/SiliQwen-1.0` from `SiliQuant Flagships`, and add **`ahrazzle/SiliQwen-2.0`** at **`pos 0`** of `SiliQuant Flagships` (`SiliQwen-2.0`, `SiliGemma-2.0`, `Silqing`, `SiliSphere` — best of each family!)!

## Deliverable 2 — `Moissanite-Labs/siliqwen` V2 GitHub PR & `SOP-15` Issue Update
1. Verify `gh repo view Moissanite-Labs/siliqwen --json isPrivate --jq .isPrivate 2>/dev/null` == `false` AND check `gh api repos/Moissanite-Labs/siliqwen/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml` if `"configured"`!).
2. Sync `$HOME/Projects/siliqwen` (or clean clone) onto branch `siliqwen-v2`, promote the verified V2 CUDA/C++/Python engine & tests (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` internal IDs!), AND fold in the tiny `R2-M1` monotonic disjoint descriptor offset check + `R2-L1` static-IRIS prose polish noted in `AUDIT-S194-SILIQWEN-V2-R2.md`!
3. Run local `3x -I` tests, `make audit-sass` (`49/49 <=48`-reg `0`-spill) + `make clean`, and `aletheia audit-check --safety-scan --include-host-hygiene` (`0` leaks).
4. `git commit -s`, push, open PR on `Moissanite-Labs/siliqwen` (NEVER `--draft`/`--admin`/`--force`), wait for GitHub Actions CI + CodeQL to go **GREEN**, and post a clean `SOP-15` Breakthrough Tracker comment (`0` internal IDs) on `Moissanite-Labs/siliqwen` Issue `#1`!

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (HF URL + commit SHA + `SHA256SUMS` count + `SiliQuant Flagships` pos `0..3` listing, GitHub PR URL + head SHA + CI/CodeQL run IDs GREEN, Issue `#1` comment URL, `GATE_INTERNAL_IDS=PASS`, `0` leaks) AND call `swarm_wait` in the **same final turn**!
