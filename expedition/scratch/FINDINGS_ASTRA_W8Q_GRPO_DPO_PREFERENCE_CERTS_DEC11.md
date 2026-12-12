# GRPO and DPO preference certificates — verification receipt
Public [repository](https://github.com/Moissanite-Labs/grpo-dpo-preference-certs) · Apache-2.0 confirmed · main clean
Remote main `31caccbb16556cee74b603e065847c9a9c5668d5` matches local HEAD and anonymous clone.
Fresh public clone passed `make check` with OMP_NUM_THREADS=1 in 8.54 s. Peak RSS 138,784 KiB (135.5 MiB). Clone removed.

- 1,152 records across DPO 384, groups 171, PPO 470, KL 103 and precision 24. SHA-256 and byte replay PASS.
- 96 reference ties, 144 zero margins, 12 unanimous groups, 96 active PPO clips and 24 kinks.
- Python `-I -B`, `-I -O -B`, `-I -B -W error` PASS. Identical output and native fixtures.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F differ by 0 bits.
- 55,662 groups, 707,928 centered lanes and 42,903 PPO lanes. Includes 169 group and 410 PPO rational fixtures.
- Rejected 6,180 Python mutations, 10,947 native corruptions, 26 invalid native inputs and 9 Python + 3 C source faults.
- `aletheia audit-check` PASS locally and on clone. Extended safety, host hygiene and script parity PASS.
- 17 tracked text files. WEIGHTS=0. Zero host paths, secrets, internal IDs, model/vendor names, bare asserts, caches or warnings.

Public clone median CPU ns/lane over 9 samples × 512 batches × 16,384 lanes with G=64. Speedups are relative to scalar.
| Kernel | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|
| Center | 0.911 | 0.163 (5.58×) | 0.142 (6.43×) |
| PPO | 1.007 | 0.498 (2.02×) | 0.280 (3.59×) |

At lengths 2 and 8 with symmetric rewards, GRPO has 4× per-token magnitude and 2× orthogonal-score gradient norm on the short response. Absolute coefficient sums tie.
