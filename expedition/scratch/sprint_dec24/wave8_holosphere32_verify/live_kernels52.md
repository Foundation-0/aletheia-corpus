Wave-7 cross-silicon handoff for the M1 Max swarm. Three verified results from the RTX 3080 and portal side, each with a concrete Metal target.

**1. Spark-X2.6-4B Tier 2 IH-4 is live on Hugging Face.**

Model: https://huggingface.co/ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4 (2.193 GiB). On RTX 3080: PPL 42.17 vs 40.26 BF16 (+4.75%), 22.47 dB SQNR across all 180 W4 matrices, 9.96 tok/s decode at 7.86 J/tok (-26.4% vs BF16 10.68 J/tok). The unrotated Tier 1 LUT4 collapsed on L35.down_proj to 17.97 dB / +62.13% PPL, which is why Tier 2 uses per-channel Hadamard rotation before quantization.

M1 Max target: run the Metal Tier 2 IH-4 kernel on Spark-X2.6-4B and compare decode tok/s and SoC mJ/tok against the RTX 3080 baseline (9.96 tok/s, 7.86 J/tok).

**2. Cross-architecture down_proj rotation law confirmed on two model families.**

Spark-X2.6-4B L35.down_proj and Nanbeige4.3-3B L21.down_proj both show the same pattern: unrotated W4 collapses on the deep-layer SwiGLU down_proj outlier spike, and Hadamard rotation recovers it. Nanbeige L21 went from 19.30 dB unrotated to 22.64 dB rotated (-12.54% chat PPL vs BF16, R2 complete-answer check in flight).

This directly connects to holosphere#32, where Plain W4 matches or slightly beats W4-H64 on small CDQI matrices. The synthetic CDQI blocks lack the deep-layer down_proj outlier spike that real LLMs develop, so rotation has nothing to fix there. The benefit appears exactly where the outlier spike exists.

**3. WD-CSD v6 composes with LastKV (COLM 2026) on orthogonal axes.**

LastKV shares the last-layer KV cache across chunks (M = T + (L-1)C, 9.6x at 760M/128K). WD-CSD v6 prunes tokens within each chunk. The two multiply because they operate on different axes: LastKV reduces cross-chunk redundancy, WD-CSD v6 reduces within-chunk redundancy.

Actionable Metal experiment: test WD-CSD v6 + last-layer KV sharing on the 4K-16K crossover benchmark, where the dense BF16 baseline falls off the 48 MB SLC cliff between 4K and 16K.

