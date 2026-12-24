# LPI-325c · Overall FAIL
One 173.589 s guarded pass on the RTX 3080 Laptop GPU, sm_86.
[Report and complete frontier](gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md) · [Plot](gpu_async_hardware_mcp/frontier_v3.svg)

- **KG-325c-1 FAIL.** Qwen2.5-1.5B, all 196 projections (84.873% of parameters), WikiText-2 raw, 2,048 train inputs and 1,024 disjoint test targets.
- Dense PPL 15.299260. Full 64/8 PPL 77,703.440, KL 8.406334 nats/token.
- Active 14/8 PPL 207,171.998 vs 14,999.369 mean Null. KL 9.517774 vs 6.916148. Both 0/100 wins, raw and Holm p=1.
- **No joint K∗.** Swept every K=1–64 at R=8 with matched nulls, plus 10/4 and 14/16.
- Within +5% of Full at K=26–48, 50–51, 54–56 and 64. None within +5% of Dense. Best PPL 19,271.011 at K=40.
- Real projection speed at 14/8 was 1.184× / 0.912× / 0.431× for B=1 / 8 / 32. Peak over K was 1.594× / 1.575× / 1.294×.
- **KG-325c-2 PASS** for synthetic 4096² × 32 wall and EDP. Native FP16 MMA, 64 B=32 output CTAs, tiled shared-X projection.
- Fixed speed 7.335× / 6.859× / 3.723×. Adaptive 9.633× / 7.924× / 4.787×. Minimum EDP gain 13.962×.
- Same-epoch MCP vs Null wall −0.769% / −0.957% / +0.162%. Identical cool counts. Primary read tax ≤0.041%.
- **Numerical repair PARTIAL.** Worst local Triton L2 0.00021508. FP32 chain peak 0.00120740, 80/480 misses. GPU Paired-RoPE XOR 160/160.
- **KG-325c-3 FAIL.** Schmitt 0.98/0.92 produced 5 stress-cycle transitions, 0 one-tick reversals. Live wall drops 21.36% / 20.49% / 23.29%.
- Cool 10/4 PPL 335,008.143 (+61.705%) vs 20,907.405 mean Null, 0/100 wins.
- **KG-325c-4 PASS.** Zero 0xc8 faults. Peak allocated 2,922.363 MiB, peak NVML 3,671 MiB, exit 0 B and 2 MiB post-exit.
- Run `gpu_async_hardware_mcp/verify_v3.sh` for CUDA-hidden CPU replay. Three identical modes, 24/24 planted faults, zero warnings or bare assertions.
- Raw replay SHA-256 `96cc13286438ce7c718e2e8e076c789c571d73b3913779906e083a7ec6fc1cb5`
- R4 stdout SHA-256 `954587c9e34dcf9fb8487efc2705a185523b8cea0adf61ecfaaecf0d4783301b`
