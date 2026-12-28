# LOCAL43 completion receipt

27 December 2026. Local CPU work only. No model downloads, checkpoint loads or PyTorch CUDA calls.
CUDA_VISIBLE_DEVICES was empty. OMP_NUM_THREADS was 2. Python bytecode writes were disabled.

- [Toolkit and instructions](deliverable/README.md)
- [Proof assumptions and bounds](deliverable/MATHEMATICS.md)
- [Post-pause capture and evaluation](deliverable/POST_PAUSE_QWEN4_DORY_RECIPE.md)
- [Build, test and proof log](deliverable/results/verification.txt)

## Checks

- Python 3.14.8 and NumPy 2.5.5. GCC 16.2.1 with C++17, Wall, Wextra and Werror.
- 21 tests passed in each of the optimised and address plus undefined-behaviour sanitizer runs.
- Lean 4.37.1, import Init only, 18 theorems. No proof holes or custom axioms.

- Both `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Local43` passed.
- Strict prose and duplicate checks passed on all three documents with zero warnings.
- `cd deliverable && sha256sum -c SHA256SUMS` verified 20 of 20 files.
- Manifest SHA-256 `083aaae313ea29b431d316a6b6d5a723672627c4dc53a7f407d442a7f60413a3`.

## Evidence and limits

Five synthetic seeds gave matching-cartridge relative error below 6e-16.
At 8× KV compression, worst attention L1 was below 2.06e-6. Faster drift reached 0.0281.
Rational checks covered 51,186 KV rows across 13 constructed layouts from 4× through 16×.

Both probability L1 and output error bounds stayed below 0.001 under the stated assumptions.
The sensor caught 155 of 155 sign reversals. The matched shuffled alarm schedule caught 39.

Coherent errors need an independent checker. No factuality guarantee follows from trace coherence.
All five family tags were exercised with synthetic arrays only. Native capture and evaluation remain post-pause work.
