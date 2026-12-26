# Dory 2.0 4B CrystalSpec W4A16 Prototype release receipt

- Public Hugging Face release at `59cb895932d0b590b8a1fcb37185e6683f02da47`. [Model repository](https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype)
- Anonymous verification matched all 18/18 release files to staging by name, size and checksum. Hugging Face also added `.gitattributes`.
- Staging contained 18 files totalling 3,086,433,434 bytes. Pre-upload `sha256sum -c SHA256SUMS` passed 17/17. `model.safetensors` was `0644` with SHA-256 `439fdbb2e8a9ca90b71852d5be223aeb5bb6a39bd8c627ab75506f30ca64885a`.
- The model card gate and publisher checks passed. OpenMDW 1.1 matched upstream revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`. Attribution and the Apache 2.0 code license shipped. The Expedition scan found zero Dory Stage 1B weights.
- The earlier RTX 3080 Laptop GPU benchmark recorded 80.02 W, 1.632 J/tok, 0.6128 tok/J and 2.60967 Wh for the full run. Peak temperature was 78 °C. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- The fused four-loop baseline ran at 57.58 tok/s for decode and 49.03 tok/s including prefill, with 4.321 GiB peak GPU-wide use. MTP-4 with suffix lookup had 41/192 greedy mismatches on repeatable prompts. Each of the other three variants had 0/192.
- After an 8K prefix, shared last-loop caching changed 67/1,024 top predictions. Both cache modes recovered 2/2 passkeys. Fixed conditioning across loops four to eight gave a Lyapunov exponent of -0.0493, versus +0.33993 with rescaled conditioning. Fixed-conditioning WikiText-2 perplexity rose from 6.7952 to 36.4810 on the 256-token window.
- Open `Moissanite-Labs/quant` PR to `main` at head `31b95ba8fdfe428ac36d8ed3f956c2c951a64aec`. [Pull request](https://github.com/Moissanite-Labs/quant/pull/215)
- Final PR `verify_apros_gate.py --dupes` exited 0 with 0 errors and 0 warnings.
- The shipping pass ran with `CUDA_VISIBLE_DEVICES=""` and used zero GPUs.
