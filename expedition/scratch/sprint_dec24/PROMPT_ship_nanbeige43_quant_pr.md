# Ship Verified Nanbeige4.3-3B Fused Triton W4A16 DualLoop PR to Moissanite-Labs/quant

You are working CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)! Exclusive GPU Slot 1 is busy with another job. ZERO GPU calls, ZERO Lean builds, ZERO cloud spend, ZERO model weights committed (`WEIGHTS=0`).

## 1. Mandatory Pre-Read (Voice, Writing Gate, & Sources)
Read in full before writing ANY public prose or code:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANBEIGE43_TRITON_RTX3080_RECEIPT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_RTX3080_RECEIPT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_RTX3080_VERDICT.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANBEIGE43_CPU_PREP_RECEIPT.md`

## 2. Clone & Inspect Repo Conventions (SOP-9 / SOP-14)
1. Clone `Moissanite-Labs/quant` into `/tmp/quant_nanbeige43_pr` (`rm -rf /tmp/quant_nanbeige43_pr && gh repo clone Moissanite-Labs/quant /tmp/quant_nanbeige43_pr`).
2. Inspect `main`, existing directory structure, and open PRs (including PR #215 Dory 2.0 style/conventions so we match seamlessly and avoid conflicts). Check `.github/workflows/` (do NOT add duplicate `codeql.yml` if default code-scanning is configured).
3. Create a clean feature branch from `main`, e.g. `feat/nanbeige43-3b-triton-w4a16-dualloop`.

## 3. Package Clean, Self-Contained Verified Artifact Directory
Create a clean folder matching `Moissanite-Labs/quant` conventions (e.g. `nanbeige43_w4a16/` or matching PR #215's directory structure). Include ONLY clean, self-contained, public-safe files (`WEIGHTS=0`, ZERO safetensors/checkpoints/bins, ZERO `/home/<user>` paths, ZERO internal IDs like `SOP-*`/`EXP-*`/`Track S*`/`LPI-*`/`CS-*`/`AUDIT-*`/`#833*`, ZERO model/CLI/vendor agent names, ZERO secrets):
1. `triton_w4a16_gemv.py` (or exact Triton W4A16 module from `wave2_prep/`, scrubbed of any `/home/` paths or bare `assert`s) — fused in-register W4A16 GEMV (`158.5-316.9 GB/s`, `6.6-54.6x` M=1 eager speedup, `1.65e-5` FP32 accum rel L2) + tensor-core W4A16 GEMM + fused decode RMSNorm.
2. `nanbeige43_compat_shim.py` — clean `transformers 5.24.0` DualLoop compatibility shim (restoring removed mask utils, v5 tied-weight map, 44 logical KV slots across 22 shared layers x 2 passes, `4.17e-7` cached/full parity).
3. `run_nanbeige43_rtx3080.py` — reproducible local RTX 3080 8K W4A16 benchmark harness (scrubbed of any hardcoded `/home/<user>` paths — use `Path.home() / ".cache/huggingface"` cleanly, supporting `--dry-run` and `--run-gpu`, both FP16-head default and W4A16-head option, NVML power/energy, pass-1 vs pass-2 drift, and `Q1.15` `R_stick` probe).
4. `test_nanbeige43_cpu.py` — clean standalone CPU-only test suite (`test_nanbeige43_shim_cpu.py` + CPU subset of `test_triton_w4a16_gemv.py`, zero bare `assert`s, passes `3x -I` byte-for-byte with `CUDA_VISIBLE_DEVICES=""`).
5. `BENCHMARK_VERDICT.json` — sanitized copy of `NANBEIGE43_RTX3080_VERDICT.json` (scrub `/home/<user>` from `"snapshot"` -> `"<HF_CACHE>/models--Nanbeige--Nanbeige4.3-3B/snapshots/1839e48bbb22c1991b1b7ff53122a26d981fc82d"`, keep every measurement exact verbatim!).
6. `README.md` — written strictly following `apros` (`SKILL.md` + `source-examples.md`: Raz's voice, British spelling, causal density, zero stock intros, zero em dashes, zero internal IDs, zero agent/CLI names, Apache-2.0 upstream attribution to `Nanbeige/Nanbeige4.3-3B`, closing footnote `> Automated posting by agentic team with human oversight.`):
   - Report the exact RTX 3080 Laptop results (`6/6` gates PASS): decode **`27.57 tok/s`** vs `1.92 tok/s` naive PyTorch (**`14.36x`**), prefill **`1,152.71 tok/s`** vs `410.27 tok/s` (`2.81x`), NVML peak **`5.333 GiB`** (`4.812 GiB` PyTorch; W4A16 head trial **`4.597 GiB` NVML** at **`29.65 tok/s`**!), exact 8,192-token passkey `"729184"` + EOS across all 44 DualLoop KV slots, steady-state decode NVML **`79.67 W` / `2.8898 J/tok` / `0.3460 tok/J`** (`0.18524 Wh` total 8K run vs `0.80772 Wh` before), `316.9 GB/s` M=1 kernel bandwidth (`35/35` GPU parity), live DualLoop Pass-1 -> Pass-2 drift **`6.593`** (`cos = 0.109`, showing Pass 2 expands/rotates rather than gently contracting) and live `Q1.15` `R_stick` **`58` nonzero nearest-even vs `0` truncated** sticky fixed points, and `0 B` / `0.00 MiB` teardown.
7. `SHA256SUMS` covering every file in the directory (`sha256sum -c SHA256SUMS` verified!).

## 4. Mandatory Verification Gates Before Push
1. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_nanbeige43_cpu.py` AND `run_nanbeige43_rtx3080.py --dry-run` with `CUDA_VISIBLE_DEVICES=""` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` -> `0` errors, `0` warnings, `0` `__pycache__`.
2. Run `rg` scan across the new directory for `/home/`, `shahid`, `SOP-`, `EXP-`, `Track S`, `LPI-`, `AUDIT-`, `#833`, `codex`, `claude`, `gemini`, `astra`, `neon`, `gpt-`, `opus`, `—` (em dash) -> MUST return `0` matches!
3. Run `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <README.md>` AND `/tmp/nanbeige43_quant_pr_body.md` -> MUST exit `0` (`0` errors, `0` warnings)!
4. Verify `sha256sum -c SHA256SUMS` passes 100%.

## 5. Push, Open PR, & Re-Verify Live PR Body
1. Commit cleanly, push branch, open PR via `gh pr create --repo Moissanite-Labs/quant ... --body-file /tmp/nanbeige43_quant_pr_body.md`.
2. Fetch live PR body (`gh pr view <num> --repo Moissanite-Labs/quant --json body -q .body > /tmp/nanbeige43_live_pr_body.md`) and re-run `verify_apros_gate.py --dupes /tmp/nanbeige43_live_pr_body.md` -> MUST exit `0`!
3. Clean up `/tmp/quant_nanbeige43_pr`, `/tmp/nanbeige43_quant_pr_body.md`, `/tmp/nanbeige43_live_pr_body.md`.
4. Write a concise `<=25L` receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANBEIGE43_QUANT_PR_RECEIPT.md`
   with live PR URL, branch, commit SHA, `SHA256SUMS` file count, `3x -I` test results, `apros` pre/post exit codes, and clean-hygiene proof.
