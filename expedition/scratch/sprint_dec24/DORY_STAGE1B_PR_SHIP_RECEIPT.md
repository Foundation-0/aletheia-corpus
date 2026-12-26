# Dory 2.0 4B Stage 1B Option B+ shipping receipt

- Open `Moissanite-Labs/quant` PR to `main` at head `31b95ba8fdfe428ac36d8ed3f956c2c951a64aec`. [Pull request](https://github.com/Moissanite-Labs/quant/pull/215)
- Branch `feat/dory2-stage1b-option-b-plus` matched the verified head. The all-state duplicate check returned zero PRs before opening. The PI authorised targeting `main` under SOP-11b.
- The branch contains 19 text files under `dory2_4b_stage1b/`. `sha256sum -c SHA256SUMS` passed 18/18. The prior `apros --dupes --check-code` gate exited 0 with 0 errors and 0 warnings. The prior leak scan recorded zero hits.
- The shipped manifest SHA-256 is `fd9942a488a70af2ba96b778cd7c38eb9cb67c096143c08b813a79b3fe8502e9`. Three prior CPU dry runs produced identical outputs and passed the decode, requantisation and loop-stability checks.
- The mixed CUDA source and Python backend match the companion kernel package. Warp `atomicAdd` can still change summation order and flip zero-margin BF16 ties. [Existing kernels PR](https://github.com/Moissanite-Labs/kernels/pull/43)
- Final PR `verify_apros_gate.py --dupes` exited 0 with 0 errors and 0 warnings. The live title and body match the checked text, including the closing oversight note.
- Public Hugging Face release at `59cb895932d0b590b8a1fcb37185e6683f02da47`. [Model repository](https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype)
- Anonymous verification matched all 18/18 release files to staging by name, size and checksum. Hugging Face also added `.gitattributes`.
- The PR links to the public release and records RTX 3080 Laptop GPU NVML at 80.02 W and 1.632 J/tok, the 8K result of 67/1,024 changed top predictions and 2/2 passkeys, and the -0.0493 Lyapunov exponent.
- The shipping pass ran with `CUDA_VISIBLE_DEVICES=""` and used zero GPUs.
