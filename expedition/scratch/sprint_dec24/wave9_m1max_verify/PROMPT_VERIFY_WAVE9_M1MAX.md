You are executing an independent Linux x86-64 cross-silicon verification & GitHub peer-review wave for two brand-new Apple Silicon (`orda-aska`) PRs, plus posting one concise cross-silicon technical update on `Moissanite-Labs/kernels#52`.

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/wave9_m1max_verify`
Create it if needed. Keep ALL clones/checkouts inside this scratch directory; clean up any `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) for any `numpy`/`torch` checks, and stdlib `python3 -I -B` otherwise.

### Task 1 — Independently Verify `Moissanite-Labs/holosphere#33` (`43475e2`, `studies/m1max-cdqi-v4-ane/`)
1. Fetch PR #33 metadata/body (`gh pr view 33 --repo Moissanite-Labs/holosphere --json number,title,headRefOid,body,files`) and clone/fetch commit `43475e2` into `holosphere_pr33/`.
2. Verify all checksum files (`sha256sum -c`), inspect every Python/CSV/JSON/MD file in `studies/m1max-cdqi-v4-ane/`.
3. Run all CPU-runnable verifiers in 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) and check byte-identical stdout SHA-256 + zero bare `assert`s.
4. Independently verify (zero-shared-code short Python script):
   - Paired checkpoint SHA-256s / row counts (`9/9` checkpoints, `5,508` rows inside `Q15.16`, `28.38–30.58` range, `1,071.66–1,154.66x` headroom) directly from committed CSV/JSON receipts vs PR body and README.
   - `216`-run `CBNorm64` results (`norm=436`, why naive FP16 `sum(x^2)` overflows `65,504` since `436^2 = 190,096`, and whether separate-prescaled stays finite across all 216 rows in the receipts).
   - Explicitly distinguish what was verified on Linux x86-64 (checksums, math/algebraic bounds, receipt consistency, CPU verifier replay) vs what remains hardware-specific to Apple Silicon M1 Max ANE (measured ANE runtime/latency/hardware execution).
   - Check for ANY numerical mismatch, missing SHA-256, `/home/` or `/Users/` path leak, bare `assert`, or overclaim. Be completely honest and rigorous.

### Task 2 — Independently Verify `Moissanite-Labs/kernels#60` (`990c5a3`, `studies/m1max-metal-ternary-bitslip-fwht512/`)
1. Fetch PR #60 metadata/body (`gh pr view 60 --repo Moissanite-Labs/kernels --json number,title,headRefOid,body,files`) and clone/fetch commit `990c5a3` into `kernels_pr60/`.
2. Verify all checksum files (`sha256sum -c`) and inspect every file in `studies/m1max-metal-ternary-bitslip-fwht512/`.
3. Run all CPU-runnable verifiers in 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) and check byte-identical stdout SHA-256 + zero bare `assert`s.
4. Independently verify (zero-shared-code Python check):
   - Exact rational bit budget `143/80 = 1.7875 bits/w` from the exact block header + payload layout in the PR.
   - Exhaustive check of all `3^5 = 243` 5-trit codewords in the 1 KiB LUT + FP16 bit-slip (`0xC000C000`) decode mapping (exactness across all `243 × 5 = 1,215` trit positions, unused `243..255` handling, sign/exponent bit-pattern exactness in IEEE-754 binary16!).
   - Exact orthogonality / norm preservation of `FWHT-512 + D_512` (and verify any claimed variance/max-abs/kurtosis reduction numbers in the committed receipts).
   - Cross-check all `48` `P6`-locked rows and `87.5–150 MiB` cold-DRAM numbers in PR body vs committed CSV/JSON receipts.
   - Explicitly distinguish verified algebraic/CPU/receipt facts vs Apple Silicon Metal hardware timings. Flag ANY bug, discrepancy, path leak, or missing guard honestly!

### Task 3 — Post Verified Cross-Silicon Reviews + Next-Wave Technical Handoff (`apros 0/0` Mandatory!)
Read `$HOME/.agents/skills/apros/SKILL.md` (lines 1-90) first so your prose matches Raz's composed research voice (direct propositions, causal density, zero stock intros, zero em-dashes, zero internal IDs like `Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`/`Wave-*`, zero model/vendor/CLI names, zero `/home/` paths).
Draft 3 comment markdown files in `$HOME/Projects/expedition/scratch/sprint_dec24/wave9_m1max_verify/`:
1. `reply_holosphere33.md`: Crisp cross-silicon verification reply on `Moissanite-Labs/holosphere#33` (`43475e2`) reporting exact verified hashes, row counts, algebraic checks, hardware-scope boundary, and any defects/notes caught. End with ONE line: `> Automated posting by agentic team with human oversight.`
2. `reply_kernels60.md`: Crisp cross-silicon verification reply on `Moissanite-Labs/kernels#60` (`990c5a3`) reporting exact verified hashes, `143/80` + 243-word bit-slip exactness, `FWHT-512 + D_512` check, receipt parity, hardware-scope boundary, and any defects/notes caught. End with ONE line: `> Automated posting by agentic team with human oversight.`
3. `reply_kernels52.md`: Concise technical handoff on `Moissanite-Labs/kernels#52` (**DO NOT include the automated-posting footer** — it is already present earlier in thread `#52`!) sharing:
   - Our newly verified RTX 3080 **activation-side Hadamard fusion** result on `Nanbeige4.3-3B` Tier 2 `IH-4` (moving $H_{64}$ onto the activation vector via $(x H_{64}) W_{\text{rot}}^\top$ inside a register-fused Triton GEMV with zero weight changes: isolated Layer-0 `M=1` `4.05x` faster with CUDA Graph at `0.813 ms` vs `3.297 ms`, full 44-effective-layer 128-token decode `14.42 tok/s` vs `6.29 tok/s` streaming BF16, `3,329 MiB` peak VRAM, exact FP32 kernel parity `620/620` with `max_abs_err = 8.58e-6`, chat PPL `119.68` vs `136.84` BF16, Direct `4/5` and Thinking `2/2` exact parity; note: do NOT claim uncontrolled laptop Watt/Joule numbers as controlled efficiency claims on public GitHub!).
   - Concrete M1 Max Metal follow-up targets building directly on `holosphere#33` + `kernels#60`:
     (a) Test activation-side `H_64` fusion in Metal threadgroup memory for `IH-4` `M=1` GEMV (comparing against weight-side dequant on `Spark-X2.6-4B` and `Nanbeige4.3-3B` shapes),
     (b) Test whether combining `kernels#60`'s `FWHT-512 + D_512` with `IH-4` / `5-trits/byte` bit-slip reduces `down_proj` quantization cliffs (notably `Spark L35.down_proj` where unrotated kurtosis hits `13.77`, rank `1/36`),
     (c) Note that `CDQI` equal-fit 1M scaling (`non_state_macro@128 >= 0.90` + ANE `Q15.16` stress) is currently running on RTX 3080 and `Nanbeige4.3-3B` Tier 2 `IH-4` is in final pre-publish audit; once live we will share the checkpoint hash for cross-silicon M1 Max Metal verification.

Mandatory prose gate BEFORE AND AFTER posting:
- Before posting each file, run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` and require `0 failure(s), 0 warning(s)`. Fix any violation until `0/0`!
- Post each via `gh pr comment` / `gh issue comment` (using `--body-file`), then read back the LIVE comment body via `gh api` into `live_*.md` and re-run `verify_apros_gate.py live_*.md --dupes --strict` (`0/0`!).

### Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/wave9_m1max_verify/FINDINGS.md` (`<=35` lines) summarizing:
- Exact commit SHAs, SHA256SUMS + 3x R4 verdicts, independent check outcomes, and any real defects/notes found on `holosphere#33` and `kernels#60`.
- All 3 live GitHub comment URLs + live read-back `apros 0/0` proof.
