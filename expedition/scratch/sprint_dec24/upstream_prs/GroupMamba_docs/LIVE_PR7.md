`CrossScan_2` and `CrossScan_4` sent gradients to the wrong input positions on rectangular feature maps. The forward pass swaps height and width before flattening. The backward pass must reshape the flat sequence as `(W, H)` to undo that swap. The original `(H, W)` reshape succeeds because both shapes have `H * W` elements.

The two reshapes are at [`classification/models/csms6s.py:108`][scan-2] and [`classification/models/csms6s.py:185`][scan-4].

## Changes

- `classification/models/csms6s.py` restores `(W, H)` before the transpose in both backward methods. This is the only copy of `csms6s.py` in the repository.
- `tests/test_cross_scan.py` checks forward scan order and gradients for all four directions with PyTorch on CPU.

## CPU results

The table reports the largest absolute gradient error across the four directions. The reference gradient comes from central differences of a weighted sum of the scan output, using `float64` and a step of `2^-16`. The `gradcheck` columns show how many directions passed PyTorch's separate gradient check.

| Input `(H, W)` | Max error before | Max error after | `gradcheck` before | `gradcheck` after |
| --- | --- | --- | --- | --- |
| `(3, 5)` | 1.875 | 0.0 | 2/4 | 4/4 |
| `(4, 6)` | 2.0 | 0.0 | 2/4 | 4/4 |
| `(4, 4)` | 0.0 | 0.0 | 4/4 | 4/4 |
| `(7, 11)` | 2.0 | 0.0 | 2/4 | 4/4 |

The `(4, 4)` outputs and gradients matched bit for bit before and after the fix.

Run the test from the repository root with a Python environment that has PyTorch.

```sh
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B tests/test_cross_scan.py -v
```

[scan-2]: https://github.com/amshaker/GroupMamba/blob/c1800ed262e995de3c645348e7e0202e8385f334/classification/models/csms6s.py#L108
[scan-4]: https://github.com/amshaker/GroupMamba/blob/c1800ed262e995de3c645348e7e0202e8385f334/classification/models/csms6s.py#L185

> Automated posting by agentic team with human oversight.

