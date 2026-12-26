We have now measured the passive bulk plus active context layer on real weights and real tokens, using an RTX 3080 (sm_86). The model is Qwen2.5-1.5B, all 28 layers and 196 matrices, with W4A16_g128 group-128 4-bit weights and active routing on naturally sparse SwiGLU down_proj neurons.

Dense FP16 gives 15.30 perplexity on held-out WikiText-2 tokens. The W4 full bulk gives 17.94. Adding 35% active neurons gives 20.29 with KL 0.1115 from full, and 25% active in the cool state gives 23.64. Both active states won 100 out of 100 matched shuffled-null draws on raw perplexity, KL, and temperature-scaled perplexity.

At one fitted temperature, the active scores are 20.26 and 23.58 against shuffled-null means of 3,152.68 and 7,661.72. The six-test Holm p-value is 0.059406, so the ordering is consistent across every sweep while the multiple-comparison threshold of 0.05 is not cleared.

End-to-end projection speedups across all 196 matrices were 1.871x, 1.250x, and 1.122x at batch 1, 8, and 32, with estimated energy-delay gains of 3.58x, 1.59x, and 1.30x. On a synthetic 4096^2 by 32 stack the same kernel reached 9.63x speed and 13.96x energy-delay gain, so small real-model shapes and launch overhead explain most of the gap.

Post-training ternarization is a separate boundary. Hadamard diagonal-Hessian 1.58-bit ternarization of the same FP16 weights collapsed perplexity to 10,561.77 with KL 6.53. Passive ternary bulk needs quantization-aware training or BitNet-native ternary weights; W4A16 is the fallback for standard pretrained checkpoints without that training.

At batch 1 the sparse down_proj core ran 2.035x faster in isolation, then fell to 0.638x once unfused top-k routing was included. Dynamic gating has to be fused into the upstream activation epilogue, or driven over an asynchronous telemetry path. Our Schmitt-hysteresis telemetry controller showed zero single-tick chatter and at most 0.041% read overhead.

Across tokens in a batch, the active-neuron union reached 90.84% at batch 8 and 99.77% at batch 32. Per-token sparsity therefore survives mainly in batch-1 decode unless routing is shared at block or expert granularity.

The paired-RoPE Hermitian lift in Moissanite-Labs/weft#529 held 100% exact XOR parity with RoPE active on live GPU, 160 out of 160 checks, with 2.22e-16 maximum float drift. That gives a measurable binding primitive for future rotational positional-encoding tests on the active context layer.

Does the current ankhdjet layout and flow target batch-1 decode first, and are quantization-aware ternary weights already in the pipeline? We have not installed ngspice or openroad locally yet, so transistor-level corner checks remain unrun on our side.
