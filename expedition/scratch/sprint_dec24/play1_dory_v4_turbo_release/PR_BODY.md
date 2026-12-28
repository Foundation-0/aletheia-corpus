## Dory 2.0 4B SphereMap v4-Turbo

The CUDA runtime runs greedy generation against the existing [v4 LUT4 checkpoint](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4). It compiles locally and checks the checkpoint and loader hashes before loading the model. This change contains no weights.

The optional suffix decoder finds a repeated span in the prompt and checks seven proposed tokens with Dory. A rejection commits the target correction, restores the recurrent state and clears later attention slots.

## Checks

An RTX 3080 Laptop GPU produced identical v4 and Turbo logits across 256 steps. Both greedy modes matched on 256 of 256 tokens and both final caches. The code edit exercised a partial rejection. Only the RTX 3080 ran inference. The additional builds for SM 80, 89 and 90 check compilation.

Run the CPU tests from the engine directory with the dependencies in `requirements.txt`.

```bash
cd cuda/dory_v4_turbo
sha256sum -c SHA256SUMS
CUDA_VISIBLE_DEVICES="" python3 -I -B test_cpu.py
CUDA_VISIBLE_DEVICES="" python3 -I -O -B test_cpu.py
CUDA_VISIBLE_DEVICES="" python3 -I -B -W error test_cpu.py
```
