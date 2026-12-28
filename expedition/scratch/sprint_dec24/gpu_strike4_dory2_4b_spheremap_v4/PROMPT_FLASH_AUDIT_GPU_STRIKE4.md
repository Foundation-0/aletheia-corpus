# Blinded Verification Audit & SOP-27 Why-Peel: `Dory-2.0-4B-SphereMap-v4-LUT4` & Recurrent-Loop `ClockGate`

You are an **independent blinded verifier** (CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). Do NOT execute GPU runs and do NOT modify any existing file.

Audit BOTH outputs cleanly:
- **PR-ready source package (`WEIGHTS=0`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/deliverable` (plus parent `GPU_STRIKE4_RECEIPT.md` for claim reconciliation ONLY — never ship parent!)
- **Staged local HF release (DO NOT PUSH TO HF!):** `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4`

Write TWO new files ONLY:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/AUDIT_FLASH_GPU_STRIKE4_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/SOP27_WHY_PEEL_GPU_STRIKE4.md`

## Mandatory 7-Gate Blinded Audit Checklist
1. **Gate 1 — Hygiene, Privacy, `WEIGHTS=0`, Upstream Licenses & `apros`:**
   - Verify `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/` (zero `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf` anywhere under `expedition/`!).
   - Scan ALL files in `deliverable/` AND all text/JSON/py/md files in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` for `/home/<user>` paths, internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `LOCAL*`, `CLOUD*`), internal env vars (`ALETHEIA_*`, `SMALL_CACHE`, `LARGE_CACHE`), secrets, `Co-Authored-By`, or agent/CLI/LLM vendor names (`claude`, `codex`, `gpt`, `gemini`, `mistral`, `vibe`, `opencode`). List EVERY exact `file:line` hit.
   - Verify staged HF release contains upstream license files (`LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`), proper HF YAML frontmatter (`base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`, `license_name: openmdw-1.1`), and real NVML board-power telemetry + mandatory uncontrolled-laptop disclaimer.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `deliverable/README.md`, staged `README.md`, and staged `FINDINGS.md` -> report exact failure/warning counts!
2. **Gate 2 — Raw JSON/CSV vs. Claim Reconciliation (Zero Fabrication):**
   - Independently parse raw JSON/CSV results in `deliverable/` and staged `eval_nvml_receipt.json` / `quant_manifest.json` using read-only Python (`python3 -I -B`) and cross-check EVERY headline number in `GPU_STRIKE4_RECEIPT.md`, `deliverable/README.md`, and staged `README.md`/`FINDINGS.md`:
     - Full 590-window (`301,616` targets) PPL/KL/Top-1 for BF16, v3, and v4 (`15.920562`, `0.04565827`, `89.45116%`, `-17.61%` KL vs v3).
     - All 4 ablation candidates on 32 control windows (`Adaptive`, `Six down`, `Ranked`, `Ranked + scale search`).
     - Interleaved decode `tok/s`, `W`, `J/tok`, `tok/J`, `Wh/run`, `Allocator MiB`, `Board MiB` for BF16, v3, v4 eager, v4 graph (`19.4709 tok/s`, `0.2551 tok/J`, `3479.19 MiB`).
     - Loop contraction table (`Loop 1..4` step L2, ratios `0.159 / 2.999 / 3.826`, agreed `/512`, KL `7.935 / 7.541 / 6.346 / 0`), `ClockGate` / `Margin` / `Entropy` / `Residual` flip/savings counts, hindsight `1.7578%`.
     - Verify calibration split was strictly disjoint from WikiText-2 test (check logged calibration token SHA-256 / split metadata!).
   - Report exact `matched / total` count and any discrepancy `> 1e-4`.
3. **Gate 3 — SHA256SUMS Integrity (BOTH Directories!):**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` AND inside `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` (note: hashing the 2.95 GB `model.safetensors` takes ~8s — totally fine!). Verify `100% OK` in both and ZERO `.o`/ELF/`__pycache__` in `deliverable/`.
4. **Gate 4 — Zero Bare `assert` & Python R4 Parity:**
   - AST-scan ALL `.py` files in BOTH `deliverable/` and staged HF dir for `ast.Assert` (must be `0`!) and unclosed file handles.
   - Run CPU-only unit checks / `reproduce_cpu.sh` (if present) under `-I -B`, `-I -O -B`, and `-I -B -W error` (skipping CUDA execution).
5. **Gate 5 — Honest Falsification & Scope Accounting (Law 4):**
   - Confirm prominent disclosure of: `Adaptive loops: Ineligible`, `ClockGate 0%` savings, hindsight max `1.7578%`, expansive loop ratios (`2.999×`, `3.826×`), 512 test positions overlapping control windows, uncontrolled laptop NVML disclaimer, and any graph-vs-eager numeric diff noted in receipt.
6. **Gate 6 — Proactive CodeQL C++/CUDA Security Audit (CRITICAL!):**
   - Audit EVERY `.cu`, `.cuh`, `.cpp`, `.hpp`, `.h` file in `deliverable/` AND staged HF dir (`dory_lut4_v4.py` embedded CUDA if any!) for BOTH **signed** AND **unsigned** 32-bit products widened to `size_t`/`int64_t` (`cpp/integer-overflow` & `cpp/multiplication-result-converted-to-larger-type`), narrowing casts in `dim3`/cuBLAS calls, bounds checks, and `nvcc -c` / `g++ -fsyntax-only` cleanliness (delete any `/tmp/*.o` immediately!).
   - List EVERY exact `file:line` needing pre-PR fixes.
7. **Gate 7 — Dual Readiness Checklists:**
   - (A) Org PR checklist for `Moissanite-Labs/quant` (or `kernels`) (`WEIGHTS=0`, `deliverable/` ONLY).
   - (B) `SOP-13` Public HF checklist for `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` (held awaiting PI sign-off!).

## Mandatory SOP-27 Why-Peel (`SOP27_WHY_PEEL_GPU_STRIKE4.md`)
Strip labels (Law 5) and peel FOUR major empirical discoveries/inversions to bedrock (with T1-T4 false-bedrock checks + falsifiable next-wave predictions):
1. **Why did validation-ranked W8 protection (`29/231` mixer projections) + adaptive LUT-4 + 17-start scale search cut `Dory-2.0-4B` KL by `-17.61%` (`0.05542 -> 0.04566`) and `ΔPPL` by `-34.8%` at the EXACT same `2.95 GB` footprint as `v3` (`6 down` projections)?** (Peel the recurrent-loop error-amplification exponent across `4` loops of shared mixer projections vs unshared down projections, plus why 17-start scale search broke the 3-step LS local-minimum trap!)
2. **Why did `v4` CUDA Graph jump from `13.55 -> 19.47 tok/s` (`+43.7%`) and `0.1795 -> 0.2551 tok/J` (`+42.1%`) on `Dory-2.0-4B` while using `66 MiB` LESS board VRAM than `v3`?** (Peel `stride mod 32 = 0` at `hidden=3072, inter=12288` + launch-overhead elimination across 124 effective layer passes = `14 + 4*24 + 14`!)
3. **Why did `Dory-2.0-4B`'s 4 recurrent loops show `0.159×` contraction on loop 2 followed by `2.999×` and `3.826×` EXPANSION on loops 3 and 4, yielding `0% / 1.56% / 5.27%` top-1 agreement and only `1.758%` hindsight-oracle savings?** (Peel final-loop-only supervision + `loop_conditioning` adapters turning a shared-weight recurrence into an expansive 4-stage pipeline rather than a contractive fixed-point operator — exact failure of `M` Monotonicity!)
4. **Falsifiable diagnostic prediction:** How to separate *recoverable inter-loop gauge rotation* (`h^(k) -> h^(4)` linear/low-rank map) from *genuinely uncomputed nonlinear features* in `Dory-2.0-4B` without retraining!

End `AUDIT_FLASH_GPU_STRIKE4_VERDICT.md` with `VERDICT: PASS / CONDITIONAL_PASS / FAIL`.
