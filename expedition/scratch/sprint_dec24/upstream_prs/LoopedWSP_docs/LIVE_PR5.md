Empty token streams and oversized mazes now produce input errors. `torch32` uses chunked FP32 attention on CPU, and `flops.py` reports the cost of skipping zero weights in matrix multiplies.

| Reproduction | Before | After |
| --- | --- | --- |
| `looped.py` with `satlib` and an empty text file | NumPy raises a zero-size reduction error | `ValueError: input produced no tokens` |
| `looped.py --backend torch32` on CPU with the bundled `clrs_lcs_length` example | PyTorch reports no viable attention backend | Emits the same result as `numpy32` |
| `python -I -B weights/run_grid.py --random 129` | Index 128 is out of bounds | `ValueError: maze side must be between 4 and 128, got 129` |
| `chess_v16` at 80 tokens and 100,000 loops | 7,506,850,368,435,200 dense FLOPs | 14,161,648,714,720 sparse FLOPs, about 530 times fewer |

From the repository root, the FLOPs report reads the stored weights without expanding the sparse matrices.

```sh
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python -I -B weights/more_networks/runner/flops.py weights/more_networks/chess_v16 80 100000
```

The sparse count uses two operations per nonzero weight in each matrix multiply. It includes the existing costs for attention and other operations. The runner applies its 5e15 cap to the dense count it reports in `info["flops"]`.

CPU validation with `-m unittest discover -s weights` passed 8 of 8 tests in each mode (`-I -B`, `-I -O -B`, `-I -B -W error`). Each run included the 3 existing tests and 5 new regression tests. The loaders now close the config files they read, which removes the resource warnings from the existing tests.

Dense counts matched the previous implementation in 285 cases across all 19 released configs.

> Automated posting by agentic team with human oversight.

