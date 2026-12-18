# Task: Cache `Inkling-2-Mini-Base` Byte-Aligned Twin + Log `LPI-143` + Check Local Base Models for GPU Transfer

**STRICT `H4` COMPLIANCE:** Zero Claude. CPU-only. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` for `huggingface_hub` / `hf`.

1. **Log `LPI-143` (`SOP-12`):**
   - Append `LPI-143` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`status: ALIVE`):
     "Fused Tomographic Model Specializer: (Dir 1) aim Google Model Specializer's group-disjoint receipt-audited discovery loop at all 1,244 byte-aligned tensors of Inkling-2-Mini-Base vs Inkling-2-Mini (experts, 201k tokens, 23 vision layers, loop controllers, Hadamard tails) to emit an audited Specialization Blueprint; (Dir 2) feed that ΔW blueprint into an open white-box Model Specializer on our local 8 GiB RTX 3080 GPU vs uniform LoRA & inverted-prior nulls."
2. **Download `thinkingmachines/Inkling-2-Mini-Base` into Local HF Cache (`$0`, Apache-2.0, 515 GiB disk free):**
   - Run `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` calling `huggingface_hub.snapshot_download("thinkingmachines/Inkling-2-Mini-Base", allow_patterns=["model.safetensors", "config.json", "tokenizer.json", "tokenizer_config.json", "special_tokens_map.json", "chat_template*"])` (enabling `HF_HUB_ENABLE_HF_TRANSFER=1` if installed, or default fast download).
   - Record exact resolved local paths for BOTH `thinkingmachines/Inkling-2-Mini-Base` and cached `thinkingmachines/Inkling-2-Mini` `model.safetensors` & `tokenizer.json`!
   - Verify exact byte size equality and exact safetensors header SHA-256 equality between both local `model.safetensors` files!
3. **Audit Local Small Base Models for Direction 2 (8 GiB RTX 3080 GPU):**
   - Check which small models (`<= 4B` params, e.g. `Qwen2.5-0.5B`, `Qwen2.5-1.5B`, `Qwen2.5-3B`, `SmolLM2-360M`, `gemma-4-E2B`, `theta-200M/1B`) ACTUALLY have full weight blobs already cached locally under `~/.cache/huggingface/hub` (check actual resolved `.safetensors`/`.bin` sizes with `du -shL`, NOT just stub directories!) AND check whether `peft` / `datasets` / `bitsandbytes` are installed in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu`.
4. **Write crisp `<=25L` receipt** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/SETUP_RECEIPT.md` with:
   - `LPI-143` confirmation,
   - Exact local paths + sizes + header SHA-256 parity of Base & Post `Inkling-2-Mini` `model.safetensors` and tokenizers,
   - Available local small models (with actual on-disk weight sizes) + `aletheia-gpu` package check (`peft`, `datasets`, `scipy`, `transformers`).
