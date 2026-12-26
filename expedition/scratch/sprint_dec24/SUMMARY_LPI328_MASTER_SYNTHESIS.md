# LPI-328 | Astra executive receipt

**Run A first. Hold all cloud spend.** Three proposed open models, zero new GPU runs, $0 spent. [Full specification](LPI328_MASTER_SYNTHESIS_ASTRA.md)

## What changed
All three lineages proposed Schur site selection. Two proposed block routing and two paired deep compression with Hermitian features.
[V5 failed overall](SUMMARY_LPI325E_GPU_V5.md). All six shuffled controls passed 600/600, Holm 0.009983. Paired overhead +3.219%, Cool saving 14.828% and worst free KL 0.08038 missed their gates.
Projection gains were 3.034/2.191/1.995/2.036× at B=1/2/8/32, using dense W4 at 8/32. Estimated B=1 EDP gain was 9.78×.
B=1 full MLP gained 3.526× over FP16 and 1.572× over W4. The 2.893× W4 gain covers SwiGLU through down only.
Cholesky and W4 protection at L0/26/27 cut ternary PPL from 10,562 to 136.33 to 84.55. Full W4 scored 17.94. Drop pure ternary PTQ.

## Serial RTX 3080 queue
1. **ahrazzle/SchurDiff-0.5B-Coder** | 840 s. Learn commit interference. On 256 Python files require +2 points over spacing, shuffled Gram and confidence. Match ten-round accuracy in eight rounds at least 15% faster.
2. **ahrazzle/Crystalline-Context-1.5B** | 2,700 s. Fix the FFN footprint at 25/35 blocks outside protected layers. Beat both context controls, keep KL ≤0.001 and gain ≥1.10× full decode over W4 at both B=8 and 32.
3. **ahrazzle/Hermitian-Weft-151M** | 5,400 s. Train a 37.9M causal Haar memory pilot. Require ≥0.02 bits/byte gain over fixed Haar, ≥90% binding and ≥10 points over additive.

Six exact paired tests across all tracks, Holm <0.01. B and C use 600 units per test. Every track also has mandatory engineering gates. Implement the GPU paths before timing.

## Conditional ceilings
HF Jobs A $16.50 + B $40 + C $40 = **$96.50**, leaving about $24.50. Nebius Token Factory supplies C teacher data only, capped at **$10.24**. Combined ceiling **$106.74**.
Close the local queue and verify balances first. A failed or incomplete track receives $0. No transfer of unused allocations.
