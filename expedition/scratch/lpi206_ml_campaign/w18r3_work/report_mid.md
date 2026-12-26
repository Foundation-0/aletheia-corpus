
## 4. Consumer-value and drop-in compatibility audit (62 models)

### 4.1 Rubric

Every model repo is classified on what a consumer actually gets, not on how clever the format is:

- **`DROP_IN_STANDARD`** — loads with stock `transformers` / PEFT / llama.cpp / plain PyTorch, with no repo-specific loader, and the artifact is appropriately sized for its declared purpose.
- **`CUSTOM_LOADER_WITH_GAIN`** — needs repo-specific code (custom modelling/loader `.py`, `.slqw`/`.slqi`/`.slgb` runtime, or CUDA kernels), but buys a real, documented win: a large model inside a stated consumer VRAM envelope, a 2x+ size reduction, or a sub-MiB CPU micro-model.
- **`POINTLESS_CUSTOM_OR_OVERSIZED`** — custom ingredients and/or a download that cannot deliver a consumer win: the runtime far exceeds the card class it claims, or the file is several times the bit-packed equivalent with no added capability.

The distinction is about the artifact a person downloads, not the research value of the format. A repo can hold excellent research (the Gemma GGUF's KL result is real) and still be a pointless consumer artifact.

### 4.2 Totals

| Class | Models | Download |
|---|---:|---:|
| `DROP_IN_STANDARD` | 14 | 4.64 GB |
| `CUSTOM_LOADER_WITH_GAIN` | 46 | 360.66 GB |
| `POINTLESS_CUSTOM_OR_OVERSIZED` | 2 | 69.50 GB |
| **Total** | **62** | **434.79 GB** |

The fleet is overwhelmingly custom-runtime: only 14 models, 1.1% of the bytes, are drop-in. That is a property of the quantization work, not a defect by itself; the defect is when the custom runtime buys nothing, which is what the two `POINTLESS` rows are.

### 4.3 Per-model table

`Documented footprint` quotes the card where it states a measured or target memory figure; `-` means the card gives no such figure. `Format / stack` is the `library_name` plus the file inventory from the live repo listing.

