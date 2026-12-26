# Frontier Strike 5 Round 2 (Astra 6.3 Adversarial Audit & Live RTX 3080 GPU Verification + PR Ship): SOCA + Viterbi Continual World-Model Adapters

You are the Frontier Adversarial ML & Systems Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).
Round 1 (`@continual-architect`, Gemini Neon XHigh) invented **Schur-Orthogonal Continual World-Model Adapters (`SOCA` + Viterbi Layer-Capacity Allocation)** and certified the exact-$\mathbb{Q}$ math (`47/47 PASS`, bit-identical `74fcc8ec...`) + CPU smoke (`6.94x` forgetting cut vs `seq_lora`, beating EWC and matched-DOF random subspace!) + verified offline cached `Qwen/Qwen2.5-0.5B` (988 MB BF16) + 3 offline domains (`NuminaMath-LEAN`, `openai/gsm8k`, CPython 3.12 stdlib).

## Read Round 1 Artifacts First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/SOCA_THEORY_AND_WHY_PEEL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/verify_soca_exact_q.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/gpu_bench_soca_continual.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/run_guarded.sh`

## Phase 1 — Ruthless Adversarial Audit of Round 1 Theory & Benchmark Code
1. Re-run `verify_soca_exact_q.py` across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout SHA-256 (`74fcc8ec56202923e1c73254e0a264837d57162a59834f773e3b683256793678`).
2. **Audit `gpu_bench_soca_continual.py` for ANY subtle confound or unfairness:**
   - Are ALL 4–5 arms (`seq_lora`, `ewc_diag_lora`, `rand_subspace_lora`, `soca_uniform`, `soca_viterbi`) **100% strictly parameter-matched and step/data-matched**?
   - Is `eval` 100% **TASK-ID-FREE merged weights** (no secret task router leaking task identity at test time!)?
   - Is `ewc_diag_lora`'s penalty strength tuned fairly (not artificially crippled with a terrible lambda)?
   - Does `soca_viterbi` actually beat `soca_uniform` AND `ewc_diag_lora` AND `rand_subspace_lora` AND `seq_lora`, or does one baseline put up a real fight? If you spot ANY bug or confound, fix it cleanly and document the fix!

## Phase 2 — LIVE RTX 3080 GPU Execution (STRICT K-06 HOST GUARD!)
Run BOTH Track A (multi-seed controlled 4-skill sequential Transformer) AND Track B (real offline `Qwen/Qwen2.5-0.5B` BF16 continual learning across `NuminaMath-LEAN` -> `GSM8K` -> CPython stdlib, `HF_HUB_OFFLINE=1`, `< 6.5 GiB` VRAM, real NVML power/energy telemetry!) via `run_guarded.sh` (verify it uses `host_resource_guard.py --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900` and logs real NVML + `memory_allocated()==0` at exit):
```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual
./run_guarded.sh --track A
./run_guarded.sh --track B --include-ablations
```
- **SOP-25 Surprise Rule:** If `soca_viterbi` shows ANY unexpected failure mode (e.g., Term-III nonlinear cascade beating Viterbi on real `Qwen2.5-0.5B`, or soft-Schur $\alpha$ mis-scaled on BF16 LayerNorm), diagnose the exact algebraic cause, test ONE clean preregistered repair if time allows, and report ALL raw numbers honestly (Law 4)!
- Verify `torch.cuda.memory_allocated() == 0` at exit and post-run `nvidia-smi < 50 MiB`.

## Phase 3 — Ship Clean Verified PR to `Moissanite-Labs/weft` (AND Update `Moissanite-Labs/quant#140`!)
- Clone `Moissanite-Labs/weft` into a fresh `/tmp/wt_strike5_soca` worktree off `origin/main` (branch `feat/soca-viterbi-continual-adapters`), placing all files cleanly under `experiments/soca-continual-adapters/` (ZERO overlap with open PR `#517` or `layer2-discrete-super-symbol`!).
- Include:
  - Plain-English first-principles `README.md` + exact Track A & Track B multi-seed tables (forgetting, plasticity, average held-out loss/PPL, curvature cosine, NVML W / J / Wh with measurement disclaimer) + honest PASS/FAIL on every kill gate + exact reproduction commands,
  - `verify_soca_exact_q.py`, `gpu_bench_soca_continual.py`, `run_guarded.sh`, cleaned theory/why-peel report, `STAGE1_VERDICT.json`, NVML traces, `SHA256SUMS` (verified via `sha256sum -c`).
- Strictly enforce `apros` prose hygiene: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 5`, `Round 1/2`, `Neon`, `Astra`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** model weights committed (`WEIGHTS=0`!).
- Open PR on `Moissanite-Labs/weft` (verify `OPEN` + `MERGEABLE`), post a concise update on `Moissanite-Labs/quant#140`, and delete `/tmp/wt_strike5_soca`!

## Final Summary
Write a concise `<=25`-line summary with Track A & Track B exact tables, kill-gate PASS/FAIL verdicts, NVML telemetry, PR URL, commit SHA, and SHA-256 receipts to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/round2_astra/SUMMARY_STRIKE5_ROUND2.md`
