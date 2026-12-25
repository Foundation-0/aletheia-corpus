# CrystalSpinor-0 Stage-1B CPU prep receipt

All verification used `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`. Zero GPU executions and Lean builds.

| Isolated Python flags | Checks passed |
|---|---:|
| `-I -B` | 298/298 |
| `-I -O -B` | 298/298 |
| `-I -B -W error` | 298/298 |

- All three v1b sources had zero `assert` statements. Each mini-run passed Track E and produced valid JSON and a report covering L1–L5. Smoke artifacts were removed, and the Stage-1 checksums matched.
- Stable `-expm1`/al-Kashi beta passed the Decimal reference checks. Real-2×2 WY maximum absolute error was `4.61936e-06` versus original eager `complex64` and `3.4226283e-06` versus `complex128` in all three modes.
- Mod-5 transitions gave exactly `1/5` for each destination, including transitions out of zero. At `q = 4/5`, nearest-even retained `[-2, -1, 0, 1, 2]` and truncation reached zero. Pow2-scaled linear stores stayed within `0.5001` LSB with zero saturation.
- CPU WY scan median throughput (i9-11900H, 2 threads, batch 4, length 128, 64 spins, chunk 16, 31 repeats) was 83,696.78 tok/s for original eager `complex64`, 66,760.86 tok/s for real eager (**0.7977×**), and 177,126.29 tok/s for real `torch.compile` (**2.1163×**).
- Trainable parameters were L1 `815304`, L2 `815304`, L3 `815808`, L4 `815612`, and L5 `815304`.

## Guarded RTX 3080 launch

```bash
CUDA_VISIBLE_DEVICES=0 PYTORCH_ALLOC_CONF=expandable_segments:True \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
  "$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage1b_rtx3080.py"
```
