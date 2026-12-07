# Public Metadata & Issue `#1` Text for `Moissanite-Labs/sili-vertical`

## 1. Repository Description

```text
Vertical C11/AVX2 + zero-spill CUDA sm_86 quantised MoE runtime, .slqw v4/v5 multi-family adapters & packer, and Pure-Init Lean 4.36.0 (17/17 [] axioms) causal controller for 8 GiB GPUs.
```

---

## 2. Issue `#1` Title (`Moissanite-Labs/sili-vertical#1`)

```text
Verification Baseline & Open Hardening Notes (C11/CUDA sm_86, .slqw v4/v5, Lean 4.36.0)
```

---

## 3. Issue `#1` Body

Tracks the verified release baseline and non-blocking hardening notes for `Moissanite-Labs/sili-vertical`, where archive I/O, register-bounded CUDA kernels, formally verified control logic, and host telemetry sit inside one vertical tree rather than across unchecked boundaries.

- **Native C11 AVX2/FMA & Ampere CUDA (`sm_86`) Kernels (`csrc/`):** `26` `sm_86` CUDA kernels (`17` core `.slqw v4` inference/pack kernels, `1` thermal-soak utility kernel `k_soak_fma`, and `8` universal `.slqw v5` adapter kernels `A1..A4`), every kernel compiled at `10..48` registers (`<= 48`), `0 B` stack/spill, and `LDL=0 / STL=0` verified by `cuobjdump --dump-sass`, paired with C11 CPU references passing ASan + UBSan (`-fno-sanitize-recover=all`, `stderr == ""`).
- **Pure-`Init` Lean `4.36.0` Causal Controller (`lean/`):** `17/17` theorems carrying literal `[]` axioms (`0` external dependencies, `0` `sorry`, `0` floats); `lake build` exits `0` with `0` warnings and `leanchecker --fresh` exits `0` on both `CausalEndocrineGate` and `VerifyAxioms`.
- **Universal `.slqw v5` Adapters & Streaming Packer (`src/sili_vertical/`):** Backward-compatible `.slqw v5` header routing (`family_id`, `attn_mask`, `ssm_kind`, `ffn_act`, `n_global_attn_layers`, `n_ssm_layers`, `swa_window`, `global_head_dim`), `Slqw5ArchiveLoader`, fail-closed non-finite/empty guards on `argmax`, MoE router `softmax`/`topk`, and QSA block `topk`, and a PEP 723 streaming safetensors-to-`.slqw v5` GPU packer & Stage-2 SQNR verifier covering `10` open-weight model specs spanning `9` family IDs across `8` model lineages (`--plan-hf-jobs` renders the batch plan purely locally at `$0.00`, while `--dry-run-all` validates all `11` job specs at `$0.00` through the `hf jobs` CLI).
- **Live RTX 3080 Laptop (`8 GiB`) 3-Pass `.slqw v4` Run (`Qwen4-35B-A3B`, `14.67 GiB` `siliqwen4_b2.slqw` + `K=1` LoRA, `packed_q5` KV, `32` greedy tokens):** Cold `10.806 tok/s` (`majflt=161,236`, `TTFT=2,933.43 ms`) -> Warm `11.278 tok/s` (`75.19x` vs `0.15 tok/s` Python baseline, `majflt=0`, `TTFT=1,352.33 ms`) -> Thermally Soaked `11.952 tok/s` (`79.68x`, `76-78 C < 85 C`, `SM=1,687.3 MHz`, `0x404`); peak PyTorch VRAM `6.9890 GiB`, `0 B` post-teardown, `100%` bit-exact FP32 logit parity across all three passes.

*Scope note:* Full end-to-end live GPU decoding currently runs `.slqw v4` and `.slqw v5` `qwen4_moe` archives; live GPU end-to-end decoding across non-`Qwen4` `.slqw v5` architectures and `K=1` LoRA recovery on newly packed `.slqw v5` archives are tracked as separate downstream evaluation runs.

---

## 4. Issue `#1` Verification Comment

### Verification Receipt & Non-Blocking Hardening Backlog (`6cc10d20`)

- **Verified Public Baseline Commit:** `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`
- **Licence:** `Apache-2.0` ([`LICENSE`](./LICENSE), full canonical 201-line text)

#### Deterministic Local Verification (`$0` CPU / Offline + `sm_86` SASS)

- **C11 ASan + UBSan (`make test-cpu`):** `PASS` (`rc=0`, `stderr == ""`, `0 B`).
- **CUDA `sm_86` PTXAS & SASS (`make lib` + `make sass-audit`):** `26/26` kernels (`17` core `.slqw v4` + `1` `k_soak_fma` + `8` `.slqw v5` adapters `A1..A4`) at `10..48` registers (`<= 48`), `0 B` stack frame, `0 B` spill stores/loads, `LDL=0 / STL=0` (including predicated instructions); empty `NVCC` fails closed (`rc=2`).
- **Lean `4.36.0` Pure-`Init` Kernel (`0` external packages):**
  - `lake build`: exits `0` with `0` warnings.
  - `lake env lean VerifyAxioms.lean`: `17/17` literal `does not depend on any axioms`.
  - `lake env leanchecker --fresh`: exits `0` on both `CausalEndocrineGate` and `VerifyAxioms`.
- **Python `3x -I` Bit-Exact Verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - PyTorch + `safetensors` CPU venv: `3/3 PASS` bit-exact (`stdout sha256: 8920cfd6c43d390a524e2fc330601d0d50f9dc5aac5142f2be81624c2f60f717`, `payload sha256: 3a606444d639be8b02257904f6074092516fd1ed6806eeef763c193f2d882230`, `32` core + `84` `.slqw v5` + `25` runtime/manifest negative controls, `stderr == ""`).
  - Bare `/usr/bin/python3`: `3/3 PASS` bit-exact (`stdout sha256: a547e0a39f9269e2f98384dbdef5524295d15d77b953ba6c0b834d43fc334e82`, `payload sha256: 596e896a2914b05aa4ab71cad044c70b03036a3f0b6851fd6a5aa17cf99f7121`, `32` core + `84` `.slqw v5` negative controls, `stderr == ""`).
  - `bench/bench_cold_warm_laptop.py --mode cpu`: `rc=0` (`stderr == ""`); `v5_hf_packer --plan-hf-jobs --namespace M-Labs`: `10` specs rendered locally at `$0.00`; `v5_hf_packer --dry-run-all --namespace M-Labs`: `11/11` `PASS` (`$0.00`, `total_usd_exact="3961/100"`).
- **Repository Hygiene:** `24/24` files clean (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0`, `CRLF=0`, `SYMLINKS=0`, `0` broken links).

*Scope note:* Local verification in this release pass ran CPU-only offline (`CUDA_VISIBLE_DEVICES=""`) alongside `nvcc` `sm_86` PTXAS/SASS compilation and audit; live `sm_86` GPU execution and the `14.67 GiB` `Qwen4-35B-A3B` 3-pass archive run were measured separately on an RTX 3080 Laptop (`8 GiB`) GPU and were not re-executed on GPU during this offline release pass.

#### Non-Blocking Hardening Backlog

1. `csrc/quant_kernels.cu` (`k_fwht64`): widen `(size_t)wid * 64U` offset arithmetic — `wid * 64` currently uses signed `int32` and overflows `INT32_MAX` at `wid = 33,554,432` blocks (`>= 8.00 GiB` / `8.59 GB` raw FP32 buffer), below the `16.00 GiB` (`17.18 GB`) ceiling permitted by the host `sv_fits_warp_rows` (`INT_MAX / 32`) guard.
2. `csrc/quant_kernels.cu` (`k_gl128`): widen `(size_t)h * 16384U` and `(size_t)h * 128U` index arithmetic — signed `int32` overflows at `h = 131,072` (`gl_mats >= 8.00 GiB` / `8.59 GB`) and `h = 16,777,216` (`x_in >= 8.00 GiB` / `8.59 GB`); PLE currently uses `16` heads.
3. `csrc/quant_kernels.cu`: tighten `int32` stride-loop termination margins near `INT_MAX` (`>= 64.00 GiB` / `68.72 GB` to `256.00 GiB` / `274.88 GB` raw buffers).
4. `bench/bench_e2e_slqw4_3pass.py`: optionally verify post-load `fstat` `(st_dev, st_ino)` identity between the streaming SHA-256 file descriptor and `rt.mm.fd`.
5. `tests/test_sili_vertical.py`: optionally probe `safetensors` explicitly alongside `torch` so environments with `torch` installed without `safetensors` emit a structured skip.
