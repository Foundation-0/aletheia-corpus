# ASTRA-83C repair receipt

## Changes

- **P1-6.** In `verify_matching_cayley.py`, removed `exceeds_block` and the two comparisons. The replacement keeps `obstruction=2` and 183,728 total checks.

```python
block_cap = n - 2
first = min(i for i in degrees if i > 1)
check("obstruction", first == block_cap + 1)
```

- In `mutate_matching_cayley.py`, replaced the old helper mutant with eight cases covering both shifts of the cap, offset, first degree and degree filter. Cases 49 through 56 all failed first at `obstruction`. Raised the campaign minimum to 56 and updated the report and manuscript. Replaced manuscript dash placeholders with `Cutoff` or `N/A` and wrote out ranges.
- **Residual 1.** In `run_r4.py`, retained the original `prereg-` and `prereg_` matches and added `\bpre[-_]reg(?:istration)?(?:\b|_)`. Added seven synthetic probes before the bundle scan. A separate scan caught 10/10 positive probes with zero matches across 14 benign strings and all 15 manifest files.

## CPU verification

With `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`, both `python3 -I -B run_r4.py --write --jobs 2` and `python3 -I -B run_r4.py --check --jobs 2` exited 0. Exact check output follows.

```text
checks 183728 killed 56 usage 9 PYCACHE=0
```

The campaign killed 56/56 with zero survivors, misattributions or exception-only kills. All three modes agreed. All nine invalid-option tests passed. The bytecode search returned no paths.

**Direct verification.** The unmodified verifier in `/tmp` exited 0. Each of nine independent full-script edits exited 1 with `Rejected: obstruction` and empty stdout. The temporary directory was removed.

| Edited expression | Substitutions | Killed |
| --- | --- | --- |
| Left side of equality | `first+1`, `first-1` | 2/2 |
| Cap | `n-3`, `n-1` | 2/2 |
| Right side of equality | `block_cap+2`, `block_cap+0`, `block_cap` | 3/3 |
| Degree filter | `i > 0`, `i > 4` | 2/2 |

## Custody

`sha256sum -c SHA256SUMS.txt` passed **15/15 OK**. All four protected files were byte-identical to the supplied SHA-256 digests before and after repair.

```text
9ebe1557e1acfcaa7c1611663b3f9ab21052e85a764d18307673f2b23296d81d  GROUP_OOD_GPU.json
fd0f5600c4fa901dbe82ef4eaaa7674383c13d74e43ce49a5c2c1a7d589f4eaf  LM_RACE_GPU.json
da9c6a3f59baeaa3128fcc05d2d0a61d2680621479c47018fdf98c873d056e6c  TRITON_GPU_BENCH.json
a02582687f9fed211eb41c1ef70f8d1b4319cd985ab7e750d2a15b3201caee6b  curves.svg
```
