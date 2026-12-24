# LPI-325d · Qwen2.5-1.5B GPU V4 · Overall FAIL

One guarded RTX 3080 Laptop pass, 128.44 s. All 196 matrices and all 28 layers.
V3 WikiText-2 test IDs matched exactly, 4 × 256 targets. Calibration used 2,048 train positions.
Batch order below is 1 / 8 / 32.

- **KG-325d-1 PARTIAL** · Dense 15.3002 PPL, W4 Full 17.9410, Normal 20.2855, Cool 23.6438.
  Normal +13.07% vs Full. KL(Full ∥ Normal) 0.11151 passes the 0.25 alternative.
  Both budgets won 100/100 on PPL, KL and PPL at T*. Rank p 0.009901, six-test Holm 0.059406.
  Normal and Cool T* PPL 20.26 / 23.58 vs null means 3,152.68 / 7,661.72.
  Hadamard diagonal-Hessian ternary Full collapsed to 10,561.77 PPL, KL 6.52919.
- **KG-325d-2 FAIL** · Normal projection speed 1.871× / 1.250× / 1.122× vs dense FP16.
  Estimated EDP gains 3.576× / 1.590× / 1.297×. Worst paired overhead +4.644%.
  B=1 down core 2.035×, including routing 0.638×. Normal union 90.84% at B=8 and 99.77% at B=32.
- **KG-325d-3 FAIL** · Routed down wall fell 5.49% / 5.74% / 1.42%, below 15%. Cool PPL +16.56%.
  Two transitions, no one-tick chatter. The 72°C override triggered entry before the 0.98 crossing.
  Max local rel-L2 0.00032349, fused parity exact, Hermitian XOR 160/160. All W4 chains missed the bound.
- **KG-325d-4 PASS** · No sampled 0xc8 bits. Peak NVML 2,917 MiB. Exit 0 B, post-exit 2 MiB.
  Three isolated CPU modes matched byte for byte. All 33 planted faults detected.

[Detailed report](gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V4_REAL_QWEN_REPORT.md) · [Replay](gpu_async_hardware_mcp/replay_v4.json)
CPU verification runs with `cd gpu_async_hardware_mcp && ./verify_v4.sh`.
Replay SHA-256 `2c0c8f1ae35f0beb0ea86f0ad232a8b1207c251e6211364be21cdc5746c9d54f`
