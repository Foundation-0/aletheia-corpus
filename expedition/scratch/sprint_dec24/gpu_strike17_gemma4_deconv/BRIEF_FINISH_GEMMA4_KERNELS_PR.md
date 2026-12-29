# Brief: Verify & Finalize `Moissanite-Labs/kernels#80` + Post `#52` Ping-Pong Comment + Write Receipt

## Context
The previous pass ALREADY committed, pushed, and opened **`Moissanite-Labs/kernels#80`** (`branch: study/gemma4-e4b-lut4-multiband-deconv`, working tree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ship_work/kernels`) and hit its 80-turn limit right before finishing the `#52` comment and receipt.

## Fast Finish Checklist (Keep Commands Batched — Target <= 25 Turns!)
1. **Verify PR #80 (locally + live on GitHub):**
   - Check `git -C ship_work/kernels log -1 --stat` and confirm author `shahid arifuddin <shahid@askaconsult.com>` and zero `Co-Authored-By`.
   - Verify `sha256sum -c SHA256SUMS` BOTH inside `ship_work/kernels/studies/gemma4-e4b-lut4-multiband-deconv/` AND via `git archive HEAD studies/gemma4-e4b-lut4-multiband-deconv/`.
   - Run all 3 R4 test modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on `studies/gemma4-e4b-lut4-multiband-deconv/tests`.
   - Run a single batched leak grep over `studies/gemma4-e4b-lut4-multiband-deconv/` confirming `0` hits for `[REDACTED_SECRET:unix_home_path]`, `aletheia`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `GPU_STRIKE`, `K-1`, `K-2`, `K-3`, `Co-Authored-By`, `astra`, `opus`, `glm-5`, `hy4`, and `0` weight files (`*.safetensors`, `*.bin`, `*.pt`, `*.gguf`, `*.npz`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, `protocol.md`, AND the fetched live PR #80 body (`gh pr view 80 --repo Moissanite-Labs/kernels --json body -q .body`).
   - Check `gh pr checks 80 --repo Moissanite-Labs/kernels`.
   - If ANY check above fails (e.g., `apros` warning, PR body warning, CI failure, or leak hit), fix it cleanly, recompute `SHA256SUMS`, push/edit PR #80, and re-verify!
2. **Post `orda-aska` Ping-Pong Update on `Moissanite-Labs/kernels#52`:**
   - First read the last comment on `Moissanite-Labs/kernels#52` (`gh issue view 52 --repo Moissanite-Labs/kernels --comments | tail -n 35`) to confirm we haven't already posted a Gemma-4 comment.
   - If not yet posted: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, draft a crisp, direct Raz-voice comment (~12-18 lines, zero em dashes, zero internal IDs) pointing `orda-aska` to live HF `https://huggingface.co/ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv` (`44f52a54`) and PR `#80` (`studies/gemma4-e4b-lut4-multiband-deconv/M1_MAX_CROSSVAL_DIRECTIVE.md`), giving the exact `-15.3%` to `-21.5%` OOD/ID KL wins at `0 B` / `0` FLOPs, candidly noting the causal scale-vs-norm split (`100%` of KL recovery from group-ridge scales; `96.6%` of WikiText-2 PPL drop from `model.norm.weight`), and proposing the Apple Silicon M1 Max Metal/MLX cross-validation checks (both Dory-2.0-4B and Gemma-4-E4B-IT).
   - Verify the draft passes `verify_apros_gate.py --dupes --strict` (`0/0`) BEFORE posting with `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file ...`, then verify the live posted comment also passes `apros 0/0`!
3. **Cleanup & Receipt:**
   - Delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ship_work/` completely once all checks pass.
   - Write a compact receipt (<= 30 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/SHIP_GEMMA4_DECONV_KERNELS_PR_RECEIPT.md` with PR `#80` URL, head commit SHA, CI check summary, `#52` comment URL, `SHA256SUMS` counts (working tree & `git archive`), R4 test pass counts, leak grep `0`, and `apros 0/0` results.
