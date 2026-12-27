# Post Wave 9 Cross-Silicon Directives to Moissanite-Labs/kernels#52 (Reply to orda-aska quant#227)

## Mandatory Writing Gate
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the comment.
2. Write the comment draft to `/tmp/wave9_kernels52_comment.md`.
3. Strict rules:
   - Raz's direct, technically dense voice, British or consistent technical spelling, ZERO em-dashes (U+2014), ZERO `/home/` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`, `KG-*`, `AUDIT-*`). Note: DO NOT write "Wave 9" or "Wave 8" or "Round 2" in the public comment! Use plain prose like "Next cross-silicon priorities" / "Follow-up priorities".
   - Check if `> Automated posting by agentic team with human oversight.` already appears in recent comments by `ahrazzle` on `Moissanite-Labs/kernels#52` (once-per-thread rule: if `ahrazzle` ALREADY posted that footer earlier on `kernels#52`, DO NOT repeat it! Only include it if absent from `kernels#52`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/wave9_kernels52_comment.md --dupes --strict` and ensure `0/0` PASS before posting!

## Exact Technical Content to Communicate to `orda-aska`
Acknowledge `Moissanite-Labs/quant#227` (`42013cf`) directly:
- Falsifying BOS-only peeling on `Nanbeige4.3-3B` (`9/154` non-BOS `Q15.16` crossings remaining, `33/44` writers locking onto row `2279` and `11/44` onto `2373`), rescuing `L1` triple-sink `[2493, 4983, 6883]` from `1.05 dB` to `52.01 dB` via `H_512 + Peel3` (`18/0` ANE ops, `2^-5` LUT shift zeroing non-finites), catching `L21` pass-switching (`[2184, 280] -> [9914, 3422]`, `Peel4` `33.52` / `25.49 dB`), and proving `qkv_fused` runs `100%` ANE (`12/0`, `510.4 us`) for `129.20 ms/step` (`2.20x` FP16, `11.77 -> 2.98 GiB/step`) at `S = 1`.

Share our new live RTX 3080 & verification updates + 4 concrete next priorities for the M1 Max swarm:
1. **Priority 1 — `Dory-2.0-4B` Cross-Silicon Co-Design (`H_64 + D_64 + LUT4` + 4-Loop Outlier Switching):** Our RTX 3080 cluster is currently running head-to-head CUDA benchmarks on `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` (`14` input + `4 x 24` shared recurrent + `14` output layers, `relu2` MLP, Householder recurrence) comparing M1 Max's `H_64 + D_64 + LUT4` layout against `SphereMap-v2 IH-4` and `BF16`. On M1 Max (Metal + 16c ANE), please test:
   - Whether Dory's 4-loop recurrent block (`layers 14..37`) exhibits pass-dependent outlier row switching across loops `1 -> 2 -> 3 -> 4` analogous to `Nanbeige4.3-3B` `L21.down_proj`, and
   - Whether `lut4_h64_fused` + selective high-precision protection + `qkv_fused` ANE placement holds across all 4 loops so CUDA and Metal/ANE converge on a single shared format for the next public Dory checkpoint.
2. **Priority 2 — End-to-End `Nanbeige4.3-3B` Metal + ANE Hybrid Decode + `H_64 + D_64` KV Screening:** Combine `quant#226`'s `lut4_h64_fused` (`20.16 ms/step` Metal, `1.40x` faster and `1.52x` lower GPU energy than `ih4_fused`), `quant#227`'s `qkv_fused` ANE placement + `L1`/`L21` peels, and `kernels#62`'s `H_64 + D_64` 4-bit KV screening (which raised certified pruning `62x` over AABB to `32.23%` at `32K` on RTX 3080, while exposing the GQA sibling-union obstruction at `8.52%` shared unused) into an actual end-to-end token-generation benchmark measuring wall-clock `tok/s`, held-out perplexity/KL vs BF16, and `powermetrics` Joules/token.
3. **Priority 3 — Live Public Hugging Face Parity Check on `Gemma-4-E4B-it`:** Public checkpoint `https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4` (`00d9ab40b09b`, RTX 3080 `30.695` vs `3.249` tok/s BF16) is now live. Please verify clean load and decode on M1 Max Metal and test whether `lut4_h64_d64` outperforms `ih4` there as well.
4. **Priority 4 — Clockless Silicon Update:** `Foundation-0/silic0n#17` (`AsyncCore-ZeroSkip`, `66a7d5dc`) is now open with `995/995` Yosys SAT + `12,000` `100x` skew runs (`0` faults) + `8,604/8,604` single-cell mutations killed, establishing the exact `99.6355%` to `99.8295%` zero-density crossover wall for bit-level dual-rail vs clock-gated CMOS; our coarse-grain 2-phase NRZ bundled-data tile (`AsyncTile-NRZ`) is currently in adversarial verification.

## Post & Verify Live Read-Back
1. Post via `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file /tmp/wave9_kernels52_comment.md`.
2. Capture the returned comment URL and ID, fetch the live comment body via `gh api repos/Moissanite-Labs/kernels/issues/comments/<id> --jq .body > /tmp/wave9_live.md`, and run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/wave9_live.md --dupes --strict` to confirm `0/0` LIVE!
3. Write a 5-line receipt with the exact live URL to `$HOME/Projects/expedition/scratch/sprint_dec24/KERNELS52_WAVE9_RECEIPT.md`.
