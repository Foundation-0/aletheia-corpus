# NANO M1 Max Ping-Pong Wave 3 Receipt (2026-12-28 UTC)

Posted URLs:
1. https://github.com/Moissanite-Labs/kernels/pull/67#issuecomment-8135105297 (main directive, PR #67, id 8135105297)
2. https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8135105906 (pointer, issue #52, id 8135105906)

Content: P1 kernels#67 sphere.metal on M1 Max UMA (parity vs CPU ref, GB/s vs 400 GB/s at B=1,2,4,8,16,
powermetrics mJ/vector, 32-bank XOR/coprime swizzle check); P2 weft-loom#85 threadgroup-reused 4-bit
W80/LUT-4 Metal GEMV/GEMM at 4096x4096, 4096x11008, 11008x4096 (B=1,4,16) vs MLX baselines;
P3 weft-loom#83/#82/#80 Meridian on ARM64/NEON + zero-copy cartridge swap + ClockGate zero-flip stopping.

Footer: omitted on both threads; PR #67 body and issue #52 body already carry it (grep count 1 each).

Gate (verify_apros_gate.py --dupes --strict): staged drafts 0 failures / 0 warnings (exit 0);
live re-fetched comments via gh api: main 0/0, pointer 0/0 (exit 0); live bodies identical to drafts.

Cleanup: /tmp/m1_pingpong_w3* removed.
