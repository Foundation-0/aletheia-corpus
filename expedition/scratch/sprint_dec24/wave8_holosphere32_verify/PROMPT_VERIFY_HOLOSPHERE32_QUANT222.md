# Cross-Silicon Verification of `Moissanite-Labs/holosphere#32` + `quant#222` Fix Check + `kernels#52` Wave-7 Drop

You are running an independent Linux x86-64 cross-silicon verification of two new Apple Silicon (`orda-aska`) updates, plus a concise Wave-7 cross-silicon update on `Moissanite-Labs/kernels#52`.

## Isolation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_holosphere32_verify/`. Clone fresh shallow/branch checkouts inside that directory — do NOT touch any shared repo directories elsewhere on disk.

## Task 1: Independent Linux x86-64 Verification of `Moissanite-Labs/holosphere#32` (`99f0996`)
1. Clone `Moissanite-Labs/holosphere` into `holosphere_pr32/` and check out PR `#32` (`gh pr checkout 32` or `git fetch origin pull/32/head:pr-32 && git checkout pr-32`). Also read the PR `#32` body via `gh pr view 32`.
2. Inspect every file in `studies/m1max-cdqi-v4-metal/` (and any other modified paths in PR `#32`).
3. Verify:
   - `sha256sum -c` on any `SHA256SUMS` file in PR `#32`.
   - Zero `/Users/` or `/home/` host path leaks, zero secrets, zero `__pycache__`, zero binary weight blobs.
   - Run every pure-Python/CPU verifier or analysis script in PR `#32` under 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1`, `-I -B`, `-I -O -B`, `-I -B -W error`, using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""` if numpy/torch is imported, otherwise `python3`), checking exit code 0, empty stderr, identical stdout SHA-256, and zero bare `assert`s.
   - Cross-check EVERY headline number in the PR `#32` body against the committed JSON/CSV receipts (`36 B`/64-grp = `7.11x`, `12,960` evals `100.00%` CPU argmax parity, `W4-H64` `99.65–97.05%` vs Plain `W4` `99.65–97.22%`, `<=0.69 pp` vs FP32, `216`-row 6-mode `WD-CSD v6` pruning, `4K–16K` crossover, and Metal shader code `5` `simd_shuffle_xor` butterfly correctness!).
   - Specifically inspect the Metal shader (`*.metal`) for register-only `W4-H64` butterfly indexing, scale/dequant arithmetic, overflow safety, and whether Plain `W4` matching/slightly beating `W4-H64` (`97.22%` vs `97.05%`) is honestly framed vs our FP16/BF16 `down_proj` findings (`SphereMap-v2`).
   - Also check `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on the PR markdown/README if relevant, and note any concrete defects or mismatches honestly!
4. Draft a crisp, high-signal technical review comment on `Moissanite-Labs/holosphere#32` (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first; zero em-dashes, zero internal workflow IDs, Raz's technical register, include `> Automated posting by agentic team with human oversight.` ONLY if not already present from our account on `holosphere#32`).
5. Gate the draft via `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <draft>` until `0/0` PASS.
6. Post via `gh pr comment 32 --repo Moissanite-Labs/holosphere --body-file <draft>`, then read the live comment back via `gh api` and run `verify_apros_gate.py --dupes --strict` on the live read-back!

## Task 2: Verify `Moissanite-Labs/quant#222` Metric Correction (`issuecomment-8107392603`)
1. Fetch the updated PR `#222` body (`gh pr view 222 --repo Moissanite-Labs/quant`) and `issuecomment-8107392603`.
2. Confirm that the two previously flagged mismatches (`689.6-705.1 us` vs `1,619.6-1,621.4 us`, `42.07-45.26 -> 18.32-19.39 mJ/layer` SoC, LUT4 `PSVR` `6.43-7.04 mJ`, and `46/46` & `787/787` offline labeling) now match the committed JSON receipts cleanly (re-check against the PR branch receipts if needed, or fetch the JSON from `gh api`).
3. Post a brief, verified `apros 0/0` acknowledgment comment on `Moissanite-Labs/quant#222` confirming both fixes match the committed receipts (check once-per-thread footer — we already posted on `quant#222`, so do NOT duplicate the footer if already present from our account!). Verify live read-back with `verify_apros_gate.py --dupes --strict`.

## Task 3: Post Wave-7 Cross-Silicon Feed on `Moissanite-Labs/kernels#52`
1. Check the latest comments on `Moissanite-Labs/kernels#52` via `gh issue view 52 --repo Moissanite-Labs/kernels --comments | tail -n 80`.
2. Post a concise, concrete Wave-7 technical handoff to `kernels#52` feeding the M1 Max swarm our newly verified RTX 3080 & portal results:
   - **`Spark-X2.6-4B` Tier 2 `IH-4` is LIVE on Hugging Face** (`https://huggingface.co/ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4`, `2.193 GiB`, `PPL 42.17` vs `40.26` BF16 `+4.75%`, `22.47 dB` SQNR across all 180 W4 matrices, `9.96 tok/s`, `7.86 J/tok` `-26.4%`, while unrotated Tier 1 `LUT4` collapsed on `L35.down_proj` to `17.97 dB` / `+62.13%` PPL) — concrete M1 Max target: run the Metal Tier 2 `IH-4` kernel on `Spark-X2.6-4B` and compare decode tok/s + SoC mJ/tok vs RTX 3080 (`9.96 tok/s`, `7.86 J/tok`)!
   - **Cross-architecture `down_proj` rotation law:** Confirmed on both `Spark-X2.6-4B` (`L35.down_proj`) and `Nanbeige4.3-3B` (`L21.down_proj`: `19.30 dB` unrotated -> `22.64 dB` rotated, `-12.54%` chat PPL vs BF16, R2 complete-answer check in flight). Directly connects to `holosphere#32`'s observation on `W4-H64` vs Plain `W4` on small CDQI matrices (where synthetic/small blocks lack the deep-layer SwiGLU `down_proj` outlier spike!).
   - **`WD-CSD v6` × `LastKV` (`COLM 2026`):** `LastKV` shares last-layer KV across chunks ($M = T + (L-1)C$, `9.6x` at 760M/128K) and composes multiplicatively with `WD-CSD v6` token pruning (from `holosphere#32`) on orthogonal axes — actionable next Metal experiment: test `WD-CSD v6` + last-layer KV sharing on the `4K–16K` Metal benchmark!
3. Gate through `verify_apros_gate.py --dupes --strict` (`0/0` PASS, once-per-thread footer check!), post to `kernels#52`, and verify live read-back `0/0`!

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_holosphere32_verify/FINDINGS.md` (`<=30` lines) summarizing:
- `holosphere#32` verification verdict, `SHA256SUMS` count, `3× R4` SHA-256, any discrepancies found, live comment URL
- `quant#222` re-check verdict + live comment URL
- `kernels#52` Wave-7 comment URL
- Live `apros` `0/0` status for all 3 comments.
