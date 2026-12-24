# LPI-325e · GPU V5 · Overall verdict: FAIL
One guarded RTX 3080 Laptop pass completed in 283.900 s on all 28 layers and 196 projections.
The offline Qwen2.5-1.5B run matched V3/V4's 2,048 train inputs and 4 × 256 WikiText-2 targets.
- **KG-325e-1 PASS** — Normal PPL 19.948621, KL(Full ∥ Normal) 0.089523. Full W4 17.942234, Cool 21.917676.
- Normal and Cool each won 600/600 on raw PPL, KL from Dense and T* PPL. Rank 1/601, Holm 6/601 = 0.009983361 throughout.
- All 1,200 causal null evaluations took 197.131 s. Only cached CPU replay met 15 s at about 0.10 s.
- Cholesky GPTQ ternary PPL / KL from Dense was 136.329423 / 2.341341, improving to 84.550188 / 1.836655 with W4 only at L0, L26, L27.
- **KG-325e-2 FAIL** — worst paired read overhead +3.21944% at B=2 exceeds +1.5%. Direct read fraction peaked at 0.008379%.
- Projection gains at B=1/2/8/32 were 3.0341× / 2.1909× / 1.9950× / 2.0357×. B=1 estimated EDP gain 9.7812×.
- Sparse at 1/2 and dense W4 at 8/32 won the crossover. Full W4 reached 179.90 GB/s at B=1, below 250.
- B=1 gate/up through down was 3.5262× FP16. Routed down was 2.8932× Full W4 versus V4's 0.638×.
- **KG-325e-3 FAIL** — Cool routed saving 14.82799% < 15%. Worst logit KL 0.0803801 > 0.001, B=2 Normal 0.0064844.
- Max local rel-L2 0.00032349, fusion error zero, live XOR 160/160. Score cycle 65→62°C, diode-led entry 70°C, zero chatter.
- **KG-325e-4 PASS** — 5,549 samples, zero 0xc8 or Xid events. ECC reporting unavailable. Exit 0 B, post-exit 2 MiB.
- Three isolated CPU modes matched byte for byte with zero bare asserts and 53/53 faults caught per mode.
[Report](gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md) · [Replay](gpu_async_hardware_mcp/replay_v5.json) · [CPU verification](gpu_async_hardware_mcp/verify_v5.sh)
