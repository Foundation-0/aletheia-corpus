# Wave-15 `EXP-Q31b` (`W15-OBS-2`): Live `nvcc 13.4.92` ASLR vs `setarch x86_64 -R` `5x` PTX/CUBIN/SASS Determinism Probe

- **Preregistration:** `PREREG-W15` (`SHA-256 = 6c938ddb41b912f01dba3ccb58e3f8cb54ebe60f93f6bc0eaec134bc93f189a0`)
- **Reference Portal:** `ashhart/TensorFold#5170 [sass-no-aslr]` (`W15-OBS-2`: `setarch <arch> -R nvcc` for PTX/SASS build determinism)
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), `0` GPU touch, ephemeral temp build directory removed after execution, `0` pushes, read-only source inputs.
- **Host & Toolchain:**
  - OS / Arch: Linux `7.2.15-1-omarchy` `x86_64`
  - Kernel ASLR: `/proc/sys/kernel/randomize_va_space = 2` (full ASLR enabled)
  - Compiler: `nvcc` release `13.4`, `V13.4.92` (`Build cuda_13.4.r13.4/compiler.38855100_0`)
  - Flags: `-O3 -arch=sm_86 -std=c++17` (`-ptx` and `-cubin` + `cuobjdump -sass` into fixed identical output filenames per iteration to eliminate path-string confounders)
- **Source Inputs (Read-Only, `holosphere` `PR #4` commit `dede69cb397bd0b173074987a47752bf0e67cc87`):**
  - `holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu` (`1,108` lines, `SHA-256 = dd79c5d220e533e1d84cf789710fc2adb975f9357cc484255b9abc10d35b057d`)
  - `holosphere/kernels/csrc/holosphere_v3_ext.cu` (`766` lines, `SHA-256 = 492715cb0179ff25f96a6888a8dcecdb5f4e1962613915f4362ae97d55491f46`)

---

## 1. Live `5x` Rebuild Determinism Results

| Source File | Build Mode (`5` Runs Each) | Distinct PTX | Distinct CUBIN | Distinct SASS (`cuobjdump -sass`) | Exact SHA-256 (PTX / CUBIN / SASS) |
|---|---|---:|---:|---:|---|
| `holosphere_v3_infer_sm86.cu` | Default Linux ASLR (`va_space=2`) | **`1 / 5`** | **`1 / 5`** | **`1 / 5`** | PTX: `8c9ec426fc0dc7635b72cfd68914050377fd00366c36887b3791c61d487e46d8`<br>CUBIN: `7dc663b6b58ee4f6a9984edc08426fd9a0be1ff6fdcbc9def99508c666c38966`<br>SASS: `43fb2cd141104118c192f9849b4cf6c485618d8744deb8133c9fc9c7700fc705` |
| `holosphere_v3_infer_sm86.cu` | `setarch x86_64 -R nvcc` | **`1 / 5`** | **`1 / 5`** | **`1 / 5`** | Identical `10/10` cross-mode match (all `3` hashes bit-for-bit identical to default ASLR) |
| `holosphere_v3_ext.cu` | Default Linux ASLR (`va_space=2`) | **`1 / 5`** | **`1 / 5`** | **`1 / 5`** | PTX: `edf26e5766c4e27c3e1f877e53b17962aa1b72d276f486265260fdc1ed0a662f`<br>CUBIN: `7c350ceb770c1def16e2e38eea28e8993def0ed7b021a723f49b95aee0855168`<br>SASS: `ec21ef3c054147a6eca07b03c3a4833d7e1fc27b5dc05320a884e3ac95013c85` |
| `holosphere_v3_ext.cu` | `setarch x86_64 -R nvcc` | **`1 / 5`** | **`1 / 5`** | **`1 / 5`** | Identical `10/10` cross-mode match (all `3` hashes bit-for-bit identical to default ASLR) |

---

## 2. Honest Assessment (`W15-OBS-2` Anchor Ruling)

1. **No ASLR Drift Observed on `x86_64` `nvcc 13.4.92` (`sm_86`) for These Kernels:** Across `20` PTX builds, `20` CUBIN builds, and `20` `cuobjdump -sass` disassemblies (`5x` default ASLR + `5x` `setarch x86_64 -R` per file), `nvcc 13.4.92` produced **`1/5` distinct PTX, `1/5` distinct CUBIN, and `1/5` distinct SASS** under BOTH modes—and `default_aslr == setarch x86_64 -R` bit-for-bit (`10/10` identical per artifact).
2. **`setarch x86_64 -R` Confirmed Idempotent & Safe:** Wrapping `nvcc 13.4.92` with `setarch x86_64 -R` introduces zero codegen change (`0` byte diff across PTX, CUBIN, and SASS) while preserving `1/1` bit-identical reproducibility.
3. **Scope Boundary vs `ashhart/TensorFold#5170`:** This negative drift result is scoped strictly to `x86_64` CUDA `13.4.92` (`sm_86`) compiling lean standalone HoloSphere `.cu` translation units; it does not contradict `TensorFold#5170`'s `3 -> 1` drift report on `aarch64` / other CUDA versions or heavier template/CUB/CUTLASS compilation graphs. Adopting `setarch $(uname -m) -R` in release/reproducibility scripts remains zero-cost defensive hygiene.
