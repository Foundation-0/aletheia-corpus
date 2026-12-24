# LPI-328c · Hermitian-Weft 37.9M pilot · STAGE1_FAIL
HF job `6b2d62de1ba84414f28f991a` completed on `l40sx1` in 537.632 s (8m 57.632s), estimated $0.268816 at $1.80/h. One launch, no retries.
All arms trained on the same 4,194,304 bytes at seed 328. Evaluation used 600 C4 documents and 600 length-2048 binding draws at seed 329.

| Arm | C4 BPB ↓ | Binding ↑ | Peak PyTorch bytes |
|---|---:|---:|---:|
| candidate | 4.47420672 | 61/600 (10.17%) | 1,556,127,744 |
| static_haar | 4.38905294 | 58/600 (9.67%) | 1,539,325,952 |
| additive_memory | 4.34794866 | 60/600 (10.00%) | 1,487,970,304 |
| flat_sliding8 | 4.18166207 | 60/600 (10.00%) | 1,178,003,968 |

- C4 vs static_haar W/L/T 7/593/0, raw p = 1 − 63837877652371/2^600, Holm-6 p = 1. BPB gain −0.08515378, gap to flat +0.29254464.
- Binding vs additive_memory W/L/T 4/3/593, raw p = 1/2, Holm-6 p = 1. Margin +0.1667 pp. Required 90% and +10 pp.
- FP32 pre/post maximum drift 0/0 with all eight prefix argmax checks identical in both runs. Chunk vs sequential max difference 9.5367431640625e−7.
- Candidate/flat matrix FLOP ratio 0.9309453012× analytically and by first-update dispatch trace × 1,024. Scalar ops and optimizer excluded.
- NVML 20 Hz, 10,613 samples, maximum interval 0.133 s, peak 77 °C and 2,759,458,816 B. Mask OR 0x05, zero 0xc8 faults, Xids or pauses. Exit and post-exit 0 B.
- Offline R4 passed 3/3 with identical stdout SHA-256 `14dacd87affd3127ebd8e4c90ec72e509c27225e3de8bf39c935131372441401`, 22/22 faults caught, zero bare assertions.
- [Report](hermitian_weft_s1/cloud_out/HERMITIAN_WEFT_STAGE1_REPORT.md) SHA-256 `5f5c17c573960dcafaec63e5e21d59ba9fdccc62154ae9bfb8cde5f8b295d6b3`
- [Replay](hermitian_weft_s1/cloud_out/replay_hermitian_weft_s1.json) SHA-256 `77d4db405f8dcdc01081fa05ed43a6868ab8a5a37c5aea9e6ff9b78184403383`
- [HF job log](hermitian_weft_s1/cloud_out/hf_job.log)
