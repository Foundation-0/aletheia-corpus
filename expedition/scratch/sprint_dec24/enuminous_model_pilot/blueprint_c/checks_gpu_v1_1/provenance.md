## Preregistration and scope

[Audit line 11714](../../../../verification/AUDIT_LOG.md#L11714) was appended at 04:29:50 UTC on 2026-12-29, before [device preflight](checks_gpu_v1_1/preflight.log) and the [guarded launch](checks_gpu_v1_1/launch.sh) at 04:29:50.591032807 UTC. The [v1.1 manifest](SHA256SUMS_C_v1_1) passed 19/19 before and after execution. The [original manifest](SHA256SUMS_C) passed 16/16 and the original report and check directories matched their [pre-run hashes](checks_gpu_v1_1/legacy.sha256).

| Pinned bytes in order | SHA-256 |
|---|---|
| [Config](stage1_c_v1_1.json) | `a2471b9c6ae7951019635dc90fea0b782e66548f2cbb2742dc086decf22472a0` |
| [Runner](pilot_c_stage1_v1_1.py) | `0e42698430bb5707605a093723e30de0dba6807aadac8847e0c4ad5109a5991f` |
| [Runtime](stage1_runtime_v1_1.py) | `73d0886f3b531bf206a1efa24d58a47795e5a45525463cc16f66ad69097f890c` |
| [Zoo](zoo_replay_c_v1_1.py) | `8b58ff8e0bee88d0c8b21afc3f146ac88e4d640a23b9342f6263ca9c45ba4955` |
| Raw config + runner | `c73a1ab111493c1246fd7287de41bc131f90b7e72cfa670f6479a7403b519d0e` |
| Raw config + runner + runtime | `0f4e319458bef89ca3445cf9e4e3e0c7389aad2aaf72651ae5e97792597c8acd` |
| SHA256SUMS_C_v1_1 | `9a4193c3cbb2143a95816123d3e37b3ebf3b2ea6dee98aa3c43f86161cbda67e` |

The [T1 peel](SOP27_WHY_PEEL_STAGE1_C_PIN_MISMATCH.md) identifies the Xet ID `2b9d5a54a773ac33ffd53bd50baf170ebeb718cd94ea271a8ef4c89a01b582f5`. The [full 3,457,635,448-byte digest](checks_gpu_v1_1/payload.log) is `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330`, independently recorded in [SphereMap pins](../../gpu_strike20_gauss_seidel_deconv/deliverable/pins.json). The snapshot stays at LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Only the two identifiers and output path changed in the config. Both the runtime and Zoo needed separate copies because they pinned v1.0 paths. The fixed diagnostic was saved after the unchanged three-arm timing loop.

[CPU R4](checks_gpu_v1_1/r4.log) passed 3/3 with `model_pins(full=True)` under `-I -B`, `-I -O -B` and `-I -B -W error`. Dry-run SHA-256 was `0f609cad9874f4da3615397d2a7e3027462669d7ff2d317afb6e05c840693d4e` and Post156 fixtures passed 3/3 with `30837bef411be4a80b07ad304294fbf7fcb6ebdd525f3d0ae3ee8f076c6c58a8`. All used the offline aletheia-gpu venv with bytecode disabled. The guard required 10 GiB available RAM and an idle GPU, with a 2,100-second timeout. The pinned teacher emitted cache-API deprecation and docstring messages during loading and inference. The snapshot was left unchanged.
