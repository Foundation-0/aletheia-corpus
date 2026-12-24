# Frontier Strike 2B Round 2 (Astra 6.3 Adversarial Silicon & Live RTX 3080 GPU Verification + PR Ship)

You are the Frontier Adversarial Systems & GPU Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).
Round 1 (`@lop3-architect`, Gemini Neon XHigh) designed TWO genuinely new hardware-native systems + a zero-spill CUDA 13.4 `LOP3` × `SiliQuant` GPU benchmark (CPU/NVCC-only in Round 1):
- Read FIRST:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/FINDINGS.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/STRIKE2B_LOP3_SILICON_DESIGN.md`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/verify_wht3_and_drought_router.py`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/gpu_bench_lop3_wht3_packed.py`

## Your Mission — Ruthlessly Audit, Benchmark LIVE on RTX 3080, Repair Any Hidden Bottleneck, & Ship PR!

### Phase 1 — Independent CPU / Exact-$\mathbb{Q}$ & SASS Adversarial Audit (Run FIRST while GPU may be finishing another job!)
1. Re-run `verify_wht3_and_drought_router.py` in all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and verify byte-identical stdout SHA-256 (`5a0c8037...`).
2. **Adversarially attack the Bait-Proof Deficit-Credit Automaton (`d_entry = D_max - 1`):**
   - Write an independent zero-shared-code exact-$\mathbb{Q}$ oracle to check: can ANY adversarial acceptance sequence (length up to 200, arbitrary periodic patterns, off-by-one boundary states) violate the claimed worst-case slowdown `37/36` (`R=8`) or `69/68` (`R=16`)? Check edge cases at $t=0$ startup, cooldown exit, and $D_{\max}=1, 2, 4, 15, 18$!
   - Also check the Schur-Margin Zero-Flip Gate `(g^T H^{-1} g)(delta^T H delta) < m^2` against Cauchy-Schwarz tightness and potential floating-point/rank-deficiency edge cases!
3. **Adversarially inspect the `sm_86` SASS / CUDA code in `gpu_bench_lop3_wht3_packed.py`:**
   - Check `@lop3-architect`'s `const volatile uint32_t* base` register-pin trick: does `volatile` force `LDG.E.STRONG.SYS` (bypassing L1 cache!) and hurt live throughput on RTX 3080 vs `__ldg` / `asm volatile` / `__launch_bounds__`? Be ready to benchmark BOTH (`volatile` vs L1-cached `__ldg` / PTX `ld.global.nc` if zero-spill holds!) on the live RTX 3080!

### Phase 2 — LIVE RTX 3080 GPU Execution (STRICT K-06 HOST GUARD!)
Execute the full live GPU suite strictly under `host_resource_guard.py` (using `--wait-seconds 900` so if another GPU job is finishing, you wait cleanly for the exclusive `heavy` lock instead of colliding!):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/gpu_bench_lop3_wht3_packed.py \
  --run-gpu --dataset both --epochs 120 --trials 30 \
  --out-dir [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/round2_gpu_out
```
(If `--dataset both --epochs 120` needs Fashion-MNIST offline check: verify whether Fashion-MNIST is already cached locally or cleanly downloadable; NEVER fake data! If an unexpected bug or `volatile` L1-bypass slowdown shows up on RTX 3080, **diagnose via SOP-25 Expectation-Mismatch Inversion**, test an L1-cached repair if possible under the same K-06 guard, and report BOTH the raw Round-1 benchmark and any Round-2 repair honestly!)
Verify ALL 4 Preregistered Kill Gates honestly:
- **`KG-S2B-1` (Bit-Exact Hardware Correctness):** `0` register spill, `0` `STL`/`LDL`, `0` ballot/ID mismatches across arbitrary tail batch sizes AND `65,536/65,536` bit-exact `SiliQuant A_16 -> LOP3` syndrome bridge!
- **`KG-S2B-2` (End-to-End Pack-Charged Speedup vs FP16):** Does our coalesced 8-warp `VOTE.BALLOT` + zero-spill `LOP3` kernel beat FP16 (`cuBLAS` / `torch.mm` FP16) **INCLUDING** bit-packing cost (CI95 `> 1.10x` at `65,536` and `262,144` batch sizes)? Measure **BOTH** kernel-only AND pack-charged end-to-end latency, plus `volatile` vs L1 `__ldg` if relevant!
- **`KG-S2B-3` (`WHT_3` Training + $A_{16}$ Parity-Wall Ablation):** On real Fashion-MNIST (or exact dataset supported by the script, multiple seeds!), compare `raw_tt` vs `wht3` vs `even_a16` (degree-$\le 2$ only, zero cubic gates!) — does `wht3` beat `raw_tt`, and does blocking degree-3 cubics (`even_a16`) measurably cost accuracy or not?
- **`KG-S2B-4` (Real NVML Energy & Memory Hygiene):** Peak VRAM `< 6.5 GiB`, real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_sample`, `samples_per_j`, `energy_wh_run` + wall/GPU measurement disclaimer), `STAGE1_VERDICT.json` fsynced, `torch.cuda.memory_allocated() == 0` at exit, post-run `nvidia-smi < 50 MiB`.

### Phase 3 — Ship Verified PR(s) to Our Public Org Repo(s)!
Check `siliconcordat` repos (`gh repo list siliconcordat --limit 20`) and `Moissanite-Labs` repos (`gh repo list Moissanite-Labs --limit 20`) to pick the exact canonical home (e.g. `siliconcordat/silikernels` or `siliconcordat/holoemit` for the zero-unpack `LOP3` × `SiliQuant` CUDA kernel & `WHT_3` training + `Moissanite-Labs/quant` or the same PR for the Deficit-Credit Self-Speculation Router — check which repos exist and are NOT archived!).
- Work in a fresh `/tmp/wt_strike2b_ship` clone ONLY; NEVER dirty `$HOME/Projects/*`; delete `/tmp/wt_strike2b_ship` before exiting!
- Include a crisp `README.md` (plain-English first-principles explanation first + exact GPU/NVML tables + honest PASS/FAIL on every kill gate + exact reproduction commands), verified scripts, exact-$\mathbb{Q}$ oracle, NVML traces, `STAGE1_VERDICT.json`, and `SHA256SUMS`.
- Strictly enforce `apros` prose hygiene: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 2B`, `Round 1/2`, `Neon`, `Astra`), **ZERO** `/home/<user>` paths, **ZERO** secrets.
- Open PR(s) (verify `OPEN` + `MERGEABLE`) and post a brief note on the repo's Breakthrough Tracker (and `siliconcordat/.github#7` if shipping to `siliconcordat`).

### Final Summary
Write a concise `<=25`-line summary with all kill-gate PASS/FAIL verdicts, exact RTX 3080 latency/throughput/accuracy/NVML numbers, PR URL(s), commit SHA(s), and SHA-256 receipts to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/round2_gpu_out/SUMMARY_STRIKE2B_ROUND2.md`
