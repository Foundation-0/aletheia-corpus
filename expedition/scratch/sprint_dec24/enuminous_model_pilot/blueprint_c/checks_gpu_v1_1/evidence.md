## Artifact integrity and teardown

[Artifact inventory](checks_gpu_v1_1/artifacts.sha256) covers `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1/`. The freeze SHA-256 is `9f10e5911f867a3e12f534faafdca0903bb8dad57386c40086f2ec46e3a41ede`. The supplemental assessment SHA-256 is `ce49a91a0962897b474ad5c24a718b15d5a7366c17eadc859fe8a3fec7ff1033`. The [offline measured result](checks_gpu_v1_1/measured.json) SHA-256 is `01b0d1f3e0171a7ed77f38c40ff42141c3dc2d3aee412029ddc9f4d5df58992e`.

**WEIGHTS=0 new files.** [Sorted NUL-delimited inventories](checks_gpu_v1_1/inventory.log) of Expedition contained the same 1,344 pre-existing .pt, .pth, .safetensors and .bin paths before execution and after both commands. Byte comparison passed, SHA-256 `474e01c58db9a1422d668f329876bee1e72bde8c15b49c222d54f248bd9af822`. Blueprint C itself contained zero matching files.

[Primary](checks_gpu_v1_1/teardown.log) and [supplemental](checks_gpu_v1_1/recovery_teardown.log) teardown each measured 2 MiB used, 0% utilization, zero GPU compute processes, zero remaining Stage 1 Python processes and zero allocated bytes in a fresh PyTorch process. No Stage 2 or publication occurred.
