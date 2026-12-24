# LPI-328b · Crystalline-Context-1.5B · Run 2

**HARDWARE_STOP during Step 1.** Stage 1 remains incomplete. The quality gate has no result. The worker was terminated on the first forbidden throttle reading. No retry, paid compute or downloads occurred.

## Dispatch and stop

Track A's two monitor records each show a zero return code, no faults and 2 MiB after exit. The sealed [manifest](manifest_b.json) passed its checksum. The three CPU preparation modes reproduced `b30bda192edf…` and rejected 15/15 planted faults. The [frozen protocol](PROTOCOL.md) records the optimizer, initialization, order and precision choices. [Source hashes](freeze.sha256) cover the runner, local modules and upstream inputs.

| Observation | Recorded value |
|---|---|
| Start | GPU 0, RTX 3080 Laptop, 58°C, 1.0625 MiB used, 16.319 GiB host available, offline |
| Completed layers | L0 and L1, seven of seven Full W4 calibration records matched V5 at each |
| Monitor | 433 complete samples at 19.99994 Hz and one terminal reading |
| Terminal reading | 66°C, 2,530.9375 MiB, 64% utilization, throttle 76, no Xid observed |
| Guard condition | `0x4c & 0xc8 = 0x48` |
| Peak sampled VRAM | 2,648.9375 MiB |
| Monitor elapsed | 21.992485 s of 2,700 s |
| Immediately after exit | 2 MiB and 64°C |
| [Later idle check](cooldown.csv) | 2 MiB, 57°C, 0% utilization, idle flag only |
| Spend | $0 |

The local NVML header (`/opt/cuda/include/nvml.h`, lines 3700, 3715 and 3746) identifies software power capping (0x04), hardware slowdown (0x08) and hardware thermal slowdown (0x40). The latter two bits independently require a stop. The GPU temperature never reached the separate 78°C pause threshold. This trace cannot establish the physical cause of the flag.

The [monitor](monitor.py) kills and waits for the worker on an interlock. Its own process exited with status 1. The recorded worker return code is null because the exception bypassed normal polling. The forced exit preempted the allocation check and the first post-fit checkpoint. PyTorch exit allocation and whole-run allocator peak are unknown. The 2 MiB device reading measures post-process usage only. The [log](run.log) records the two completed layers. No reusable fitted weights were saved.

## Gate disposition

- Fit stopped after the first compact layer. The log covers one protected layer and one compact layer. Later layers and held-out GPU paths remain unverified.
- No C4 or WT2 test losses, sign tests, Holm decisions, KL, L26 ablation, decode speed or read overhead were measured. Under the synthesis, unrun comparisons enter the family as p = 1.
- Cloud allocation stays locked. Any future dispatch needs a separate decision after the hardware stop.

## Offline verification

Run `bash verify_crystalline_s1.sh` here. It verifies the [original replay](replay_crystalline_s1.json) against its [checksum](replay_crystalline_s1.sha256), replays every SEIG-5 update, extracts the terminal reading from the recorded exception and reproduces the interlock. The terminal sample is stored under `faults` because the interlock fired before the ordinary sample append. Synthetic Holm boundary and parity checks use no held-out scores.

All three isolated CPU modes produced identical [output](abort_r4_A.out) with SHA-256 `8e597385fb5ca8c101d59ae48fe419e83855fe02c040c6a3d19a53a23e58ba09`. They caught 34/34 mutations and found zero bare assertions. This validates the abort evidence only.
