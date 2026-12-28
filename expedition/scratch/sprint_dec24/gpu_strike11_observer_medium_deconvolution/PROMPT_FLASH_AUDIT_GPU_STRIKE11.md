# Blinded 7-Gate Audit + SOP-25/SOP-27 Why-Peel: Observer Medium Deconvolution Real-Silicon Study

NEVER call `self.wait`; run synchronous bash commands only.

You are conducting a strict, independent, blinded verification audit and expectation-mismatch why-peel of a standalone real-silicon GPU benchmark package located at:
- Package directory (READ-ONLY): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/deliverable`
- Companion receipt (READ-ONLY reference): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/GPU_STRIKE11_RECEIPT.md`
- Output verdict file (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/AUDIT_FLASH_GPU_STRIKE11_VERDICT.md`
- Output why-peel file (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/SOP27_WHY_PEEL_GPU_STRIKE11.md`

Rules:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). Do NOT touch or query the GPU.
- Treat `deliverable/` as READ-ONLY! Copy it to a clean temporary directory under `$HOME/.cache/aletheia-snaps/g11_audit/` (remove any stale prior copy with `chmod -R u+w` first, and remove the snapshot cleanly after finishing).
- Do NOT mention any model-family/vendor/tier/CLI names (e.g. codex, claude, opus, astra, gemini, mistral, vibe, openai, anthropic) in either output file. Model checkpoint names actually tested in the experiment (Dory-2.0-4B, Qwen2.5-0.5B) are factual experimental subjects and are allowed.

## Required 7 Audit Gates (execute every gate independently on the temporary copy)
1. **Integrity, Size & Hygiene Gate:**
   - Run `sha256sum -c SHA256SUMS` inside the copy (must exit 0, 53/53 OK; confirm 0 missing, 0 untracked except `SHA256SUMS` itself).
   - Confirm ZERO model weights (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`), ZERO ELF binaries / `.so`, ZERO `.lake/`, `__pycache__/`, `.pyc`, `.log`, ZERO `/home/` or `/Users/` host paths, ZERO internal track/SOP/audit/LPI IDs in `README.md`/`RESULTS.md`/`src/`, ZERO em dashes (`—`).
   - Confirm package size is `<= 10 MiB` (`~4.30 MiB`).
2. **CPU Replay & 3-Mode Determinism Gate:**
   - Run `reproduce_cpu.sh` (or the Python replay verifier inside `src/`) in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the temporary copy.
   - Verify byte-identical stdout across all 3 modes matching the receipt digest (`ec6e01e38f854769360545bd5e28a5adbdc9499e9dc8a5e69c54b8d5ab289b8d`) with empty stderr.
   - Inspect all `.py` files in `src/`: confirm 0 bare `assert`s, 0 shadowed nested loop variables, clean AST.
3. **Zero-Shared-Code Independent Numerical Reconciliation Gate:**
   - Independently parse the raw JSON/CSV artifacts inside `results/` with a fresh one-off Python script (outside `deliverable/`) to recompute and cross-check:
     - Experiment 1 (`Dory-2.0-4B` v4 rank8): raw vs gain vs rank8 vs dark vs nulls (`KL`, `raw PPL`, `fitted PPL`, `Top-1`, `local MSE`, `ΔKL / ΔLabel / ΔNLL` decomposition, window win counts `[1, 1, 8]`, `0.8093%` KL reduction, `38.6%` local MSE reduction `0.26227 -> 0.16104`).
     - Experiment 2 (`Qwen2.5-0.5B` KV-Value pilot): `KL`, `PPL`, transfer error ratios (`pilot 1.00357`, `orth 1.01221`, `scramble 1.00502`, `iso 0.99974`, Head1/Head2).
     - Experiment 3 (3-seed pointer LM): `A/B/C/margin/small/iso/perm/scramble/innovation` accuracies, hard accuracies (`~2.7–3.5%` on `B`!), NLLs, early-exit rates, speed/Work/J ratios.
   - Confirm ZERO numerical discrepancies between `results/`, `RESULTS.md`, `README.md`, and the receipt!
4. **NVML Telemetry & Hardware Disclaimer Gate:**
   - Independently inspect all `*.nvml.json` traces in `results/`: verify every timed deployment window (`356`) and timed warmup (`27`) has `>= 99 Hz` effective sampling and max gap `<= 50 ms` (`<= 12.41 ms`), AND confirm that whole-stage startup gaps (`> 50 ms`) are honestly flagged as invalidating whole-stage energy claims in `README.md` and `RESULTS.md`.
   - Confirm uncontrolled-laptop GPU board-only disclaimer appears in `README.md`, `RESULTS.md`, AND every `*.nvml.json` file.
   - Confirm peak board memory (`<= 3,535.19 MiB <= 5.8 GiB`), `Live(B) = 0` on every teardown, and exit board state `2 MiB, 0%`.
5. **CUDA Source Compile-Cleanliness Gate (CPU-only `nvcc -c` syntax/warning check if `nvcc` is available, else strict source audit):**
   - Inspect all `.cu` files in `src/`; if `nvcc` is installed, compile-check syntax/warnings cleanly into `$HOME/.cache/aletheia-snaps/g11_audit/nvcc_chk/` with `-arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` (no GPU execution needed!). Verify zero warnings, zero `cuGraphInstantiateWithFlags` conditional graph nodes.
6. **External Writing (`apros`) & Honest Negative-Result Framing Gate:**
   - Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` inside the copy (must pass `0` errors, `0` warnings).
   - Confirm `README.md` and `RESULTS.md` honestly lead with the 0/3 preregistered FAIL verdicts without spinning, cherry-picking, or hiding the premise failure in Exp 3 or the whole-stage NVML startup gap!
7. **Defect Classification & Clean Teardown Gate:**
   - Classify any findings strictly as `R1_critical`, `R2_major`, `R3_minor`.
   - Delete `$HOME/.cache/aletheia-snaps/g11_audit/` cleanly (`chmod -R u+w` first) and confirm `deliverable/` was untouched (`sha256sum -c SHA256SUMS` exits 0).
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/AUDIT_FLASH_GPU_STRIKE11_VERDICT.md` with explicit `VERDICT: PASS` or `VERDICT: FAIL`, gate table, defect counts, and hashes.

## Required SOP-25 Expectation-Mismatch Inversion & SOP-27 Recursive "Why?" Peel (`SOP27_WHY_PEEL_GPU_STRIKE11.md`)
Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/SOP27_WHY_PEEL_GPU_STRIKE11.md` applying mandatory expectation-mismatch inversion and 4+ layers of recursive "Why?" peeling with the T1-T4 false-bedrock sieve across ALL THREE real-silicon failures:
1. **Exp 1 Inversion (`-38.6%` local MSE drop & `8/8` KL wins vs `+0.00318` NLL / raw PPL rise):** Peel WHY the real quantized projection has massive low-rank + dark-frame error structure (`0.2623 -> 0.2037` dark -> `0.1610` rank8), yet repairing only `layers.51.mixer.down_proj` moves total KL by only `0.81%` and worsens raw label NLL (`ΔKL = -0.000425`, `ΔLabel = +0.003602`). Isolate the exact hidden assumptions (single-layer `1/52` ceiling, Euclidean MSE vs logit-KL/Fisher geometry, upstream error correlation, temperature-calibration gap between `20.54` raw and `19.98` fitted PPL).
2. **Exp 2 Inversion (`transfer = 1.0036` on symmetric 4-bit KV Values):** Peel WHY online disjoint-prefix guide-star calibration fails on per-token symmetric 4-bit rounding (`KL = 0.00050`, near-zero systematic bias across positions), connecting explicitly to inverse-theory white-noise boundaries vs systematic-channel distortion regimes (asymmetric/outlier-clipped/per-channel quantization).
3. **Exp 3 Inversion (`B` hard accuracy `2.7–3.5%` across all 3 seeds):** Peel WHY Exp 3 was a prototype/training-premise failure (not a falsification of conditional innovation stopping), diagnosing the exact gap between a non-depth-essential model (`B` hard `3%`) and a genuinely depth-essential model (`B` hard `100%`) plus delayed-hop / flat-prefix traps.
4. Apply the T1–T4 false-bedrock sieve at every layer and state concrete falsifiable predictions for follow-up silicon experiments.
