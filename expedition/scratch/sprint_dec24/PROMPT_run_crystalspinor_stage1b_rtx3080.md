# RTX 3080 GPU Strike B: Execute Repaired `CrystalSpinor-0` Stage-1B (`Track E` + `L1..L5 x 3` Seeds)

Context:
- `crystalspinor_model_v1b.py` and `run_stage1b_rtx3080.py` in `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/` already passed `298/298` checks across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Pre-verified guarded launch command from `CRYSTALSPINOR_STAGE1B_PREP_RECEIPT.md`:
```bash
CUDA_VISIBLE_DEVICES=0 PYTORCH_ALLOC_CONF=expandable_segments:True \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
  "$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage1b_rtx3080.py"
```

Hard Constraints:
- Exclusive GPU Slot 1 (ZERO Lean builds, ZERO other GPU jobs).
- Do NOT overwrite Stage-1 files (`CRYSTALSPINOR_V0_STAGE1_REPORT.md`, `STAGE1_VERDICT.json`).
- Verify `host_resource_guard.py --check` before launch and confirm clean GPU teardown afterward (`PyTorch memory_allocated == 0`, `nvidia-smi < 50 MiB`, `0` compute processes).
- Report EVERY metric, gate (`G1..G5`), Track E (`E0..E4`), inner-recurrence `Q1.15` nearest-even vs truncate `R_stick` differential, `L4` 21-point Lyapunov match, and real NVML telemetry 100% honestly (never inflate or hide failures!).

Steps:
1. Run the guarded RTX 3080 Stage-1B command above (total budget ~870 s + compile/teardown <= 1,200 s). If a runtime bug occurs (e.g. `torch.compile` indirection/CUDA graph hiccup), diagnose cleanly, patch `run_stage1b_rtx3080.py` or `crystalspinor_model_v1b.py` WITHOUT weakening any gate or math check, re-verify `test_stage1b_cpu.py -I -B` passes 298/298, and re-run cleanly.
2. Verify `STAGE1B_VERDICT.json` and `CRYSTALSPINOR_V0_STAGE1B_REPORT.md` are written and complete, and verify final `nvidia-smi` shows `< 50 MiB` and `0` compute processes.
3. Write concise receipt (`<=35L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE1B_RECEIPT.md` containing:
   - Overall Stage-1B verdict & exact per-arm (`L1..L5`) × 3-seed (`101/202/303`) summary table (`T1 128/512 bpb`, `T2 recall/decoy %`, `T3 K=4/8/12 %`, steps reached)
   - Track E (`E0..E4`) pass/fail summary
   - Inner-recurrence `Q1.15` nearest-even vs truncate `R_stick` BPB & residual differential (and pow2 linear max LSB confirming zero saturation!)
   - `L4` 21-pt Lyapunov match count (`|\Delta\lambda| <= 0.02`) and `L5` exit-inside-loop delta
   - Real RTX 3080 NVML telemetry (mean/peak W, total J, Wh, peak VRAM, GPU wall time, final teardown state) + path to `STAGE1B_VERDICT.json` and `CRYSTALSPINOR_V0_STAGE1B_REPORT.md`.
