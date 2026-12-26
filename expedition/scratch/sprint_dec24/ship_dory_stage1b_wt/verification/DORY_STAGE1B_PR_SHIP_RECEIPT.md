# Dory 2.0 4B Stage 1B Option B+ shipping receipt

The quant PR is on hold. GitHub reports that `Moissanite-Labs/quant:main` is unprotected and has zero active branch rules. The branch is on GitHub, and the PR list has zero entries for that head.

| Item | Result |
| --- | --- |
| Quant branch | `feat/dory2-stage1b-option-b-plus` |
| Local and remote branch head | `31b95ba8fdfe428ac36d8ed3f956c2c951a64aec` |
| Base checked | `main` at `63488efb35bb7ce019c8f8ba43d570e123267950` |
| PR URL and PR head | Pending branch protection or authorization to use the current base |
| Diff | 19 text files under `dory2_4b_stage1b/`, 304,470 bytes, clean merge checks with quant PRs 213 and 214 |
| Prose gate | `apros --dupes --check-code` exit 0, 0 errors, 0 warnings for all package docs, the benchmark receipt, the commit message and the prepared PR title and body |
| Leak scan | 0 secret, host path, internal ID, weight, binary, trace or cache hits across the branch diff and prepared PR text |
| Shipped `SHA256SUMS` | 18/18 entries verified. Manifest SHA-256 `fd9942a488a70af2ba96b778cd7c38eb9cb67c096143c08b813a79b3fe8502e9` |
| Source kit `SHA256SUMS` | 7/7 entries verified. Manifest SHA-256 `0f99b8e1fe90e676a7016f72e4378c521953f22c173ed9b72bb5ff68010a2acd` |
| CPU verification | Three isolated dry runs produced identical output at SHA-256 `549c5cdd83f4a0301a57d243b6b123c6ed35ff3880dcb84ba8bae2158ccb82a3`. Decode, requantization and loop-stability self-tests passed with zero GPU use. |

[Quant branch on GitHub](https://github.com/Moissanite-Labs/quant/tree/feat/dory2-stage1b-option-b-plus)

## Kernel comparison

The mixed CUDA source and Python backend match kernels PR 43 byte for byte at `6d7e8201ff6ee7b129cebda3f46b7d43ee2992f7`. Arm A activates the existing layer-18 `vkqz` fusion. There is no Stage 1B kernel delta to ship. [Existing kernels PR](https://github.com/Moissanite-Labs/kernels/pull/43)

Sparse squared ReLU compaction still uses warp `atomicAdd`, whose summation order can flip zero-margin BF16 ties. The deterministic tie fix remains open.

## Evidence cutoff

The branch records the benchmark snapshot from before the host GPU reset. Its historical benchmark values match the source after metadata cleanup. The separate release run has since added NVML telemetry. The W4 loop-stability and long-context reruns were pending at the report cutoff.

The live run directory now differs from its earlier manifest in four entries, covering the benchmark JSON and the benchmark, long-context and loop-stability scripts. The verified branch retains the prepared source and historical receipt.
