
### 4.4 Glimmer deep dive — `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs`

**Verdict: `POINTLESS_CUSTOM_OR_OVERSIZED`.** This is the clearest case in the fleet of a download that looks consumer-sized while the runtime is not.

| Fact | Value |
|---|---|
| Download | `16,754,644,965 B` = **16.7546 GB** (38 files) |
| Parameters | `29,776,626,688` |
| Packed bit rate | `4.4928 bpw` including packing metadata |
| Format | `Dyadic-Cathedral-v1`, group size 64; `25,273,630,720` weights at 4 bits, `4,250,664,960` at 5 bits, `252,331,008` at 16 bits |
| Loader | custom `cathedral.py` + `load_cathedral.py`; **expands the checkpoint to BF16 before inference** |
| Runtime memory | card: “allow at least **60 GB** for parameters alone”; measured **peak PyTorch CUDA allocated `80,366,088,704 B` (80.37 GB)** on one H200 |
| Compatibility | no `AutoModel` path, no vLLM / llama.cpp / MLX path; you run the bundled loader |
| Measured quality | mean BF16-to-quantised forward KL `0.05377` nats/token on a 16,384-token held-out panel; `reload_exact: true` |

So the 16.75 GB download buys a model that needs an **80 GB** GPU. The compression ratio on disk is real (29.78B BF16 would be 59.55 GB), but it is undone at load time. Against the three card classes: it does not fit 16 GB, 24 GB or 32 GB, and it does not run in any standard runtime either. The only machine it fits is the one it was measured on.

**Why it sacrifices compatibility for nothing.** The dyadic gauges and Schur feedback are an interesting packing experiment, and the KL is measured, but a consumer gets neither a VRAM reduction (the loader materialises BF16) nor a framework win (custom code only). The card itself is honest about this: “the packed size is not the runtime memory requirement.” That honesty is why the artifact, not the card prose, is the problem.

**What drop-in target would actually fit.** Arithmetic from `29,776,626,688` parameters (`GB ≈ 3.722 × bpw`), reserving headroom for KV cache and activations:

| Card | Weight budget (after KV/activations) | Max average bpw | Realistic drop-in target |
|---|---:|---:|---|
| 16 GB | ~13.5 GB | ~3.6 | 3-bit AWQ/GPTQ or a GGUF Q3-class file, ~13–14 GB |
| 24 GB | ~21 GB | ~5.6 | 4–4.5-bit AWQ/GPTQ, GGUF Q4_K_M, or MLX 4-bit, ~16–19 GB |
| 32 GB | ~28 GB | ~7.5 | 6-bit AWQ/GPTQ or GGUF Q6_K, ~22–25 GB |

The packed weights at 4.49 bpw are already 16.75 GB, so the 24 GB row is achievable with the *same bit budget* if the model ran packed instead of expanding to BF16. For 16 GB, a ~3.5 bpw export (~13 GB) is needed. These are ceilings from parameter count, not tested configurations.

<details>
<summary>Exact file list (38 files)</summary>

| File | Bytes |
|---|---:|
| `.gitattributes` | 1,570 |
| `LICENSE` | 11,358 |
| `NOTICE_UPSTREAM_LICENSE.txt` | 135 |
| `README.md` | 8,408 |
| `SHA256SUMS` | 3,129 |
| `USAGE_POLICY.md` | 5,238 |
| `cathedral.py` | 13,209 |
| `cathedral_manifest.json` | 2,226 |
| `chat_template.jinja` | 17,034 |
| `config.json` | 5,179 |
| `generation_config.json` | 178 |
| `layer_stats.json` | 59,944 |
| `load_cathedral.py` | 5,939 |
| `model-00001.safetensors` | 1,026,933,456 |
| `model-00002.safetensors` | 1,054,421,664 |
| `model-00003.safetensors` | 1,021,194,672 |
| `model-00004.safetensors` | 1,021,194,712 |
| `model-00005.safetensors` | 1,021,194,712 |
| `model-00006.safetensors` | 1,021,194,712 |
| `model-00007.safetensors` | 1,021,194,712 |
| `model-00008.safetensors` | 1,021,194,712 |
| `model-00009.safetensors` | 1,021,194,712 |
| `model-00010.safetensors` | 1,021,194,712 |
| `model-00011.safetensors` | 1,021,194,712 |
| `model-00012.safetensors` | 1,021,194,712 |
| `model-00013.safetensors` | 1,020,872,712 |
| `model-00014.safetensors` | 976,120,856 |
| `model-00015.safetensors` | 1,071,683,928 |
| `model-00016.safetensors` | 1,068,246,672 |
| `model-00017.safetensors` | 292,211,040 |
| `model.safetensors.index.json` | 224,300 |
| `power.jsonl` | 2,787,279 |
| `processor_config.json` | 1,119 |
| `quantization_config.json` | 272 |
| `receipt.json` | 425,588 |
| `tokenizer.json` | 28,129,897 |
| `tokenizer_config.json` | 79,967 |
| `verification.json` | 425,588 |

</details>

### 4.5 The other `POINTLESS_CUSTOM_OR_OVERSIZED` repo

`ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` — **52.741 GB**, a single F16 GGUF.

The card is explicit: this is a “dequantized FP16 evaluation GGUF, not a bit-packed 4.5-bpw binary.” The `4.5018 bpw` figure describes the *modelled* codebook, while the file stores the reconstructed values as ordinary F16 tensors (808 tensors, 27.0B total params, 25.6B quantized linears). The bit-packed equivalent is stated on the card as **~14.82 GiB**. The file needs **>= 64 GB** of system or unified memory.

The research result is genuine: WikiText KL `0.017873 ± 0.000603` versus `0.031029 ± 0.001252` for the matched `Q4_K_M` control, i.e. 42.4% lower KL at a comparable modelled bitrate. But as a downloadable artifact it is strictly worse for a consumer than the Q4_K_M it beats: four times the size, no GPU fit, and it only runs where 64 GB of memory exists. The useful artifact would be the actual bit-packed GGUF (~14.8 GiB) plus its kernel; the F16 file is an evaluation vehicle.

### 4.6 Cross-cutting observations

- **Download is not runtime.** Several repos ship 2x the memory they need on disk: the two Inkling `.slqi` repos are 12.07 GB downloads for `6.12–6.18 GiB` runtime, and the two Qwen4 `.slqw` repos are 15.7–15.8 GB downloads for an 8 GB VRAM target (the extra is the CPU-mmap half). The cards mostly say so; the numbers are easy to misread in a repo listing.
- **Twin archives.** `Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` and `...-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` each contain one `inkling2_formb.slqi` of exactly `12,068,... B` with the same filename. I did not download 12 GB to compare hashes, so I cannot claim they are byte-identical, but if they are, one shared weights repo plus thin variant repos would halve that storage.
- **The abliteration fleet is the value.** 46 of 62 models need custom code, but most of those put a 20–31B model into an 8–24 GB envelope, which is the actual point of the work. `CUSTOM_LOADER_WITH_GAIN` is a compliment, not a criticism.
- **Drop-in is rare.** The 14 `DROP_IN_STANDARD` models are mostly LoRA adapters, micro-models and small fine-tunes (4.64 GB total). If drop-in compatibility matters to users, it is currently the exception rather than the default.

## 5. Systemic fix — `scripts/verify_hf_cards_clean.py`

A reusable, fail-closed linter now lives at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py` (zero bare `assert`s).

- `--live` (default): reads the 67 repo IDs from `RENAME_EXECUTION_LOG_W18R2.json`, downloads each live `README.md` with retry/backoff, and checks every card. A fetch error is a failed card, never a skip.
- `--local DIR`: checks a staged directory of `*.md` cards (used here on `w18r3_work/cleaned`).
- `--expect N`: fails unless exactly N cards were checked (used with `67`).
- Checks: the four gate patterns, with the `Silicon Concordat` / `siliconcordat` heritage exemption applied at token level.
- Exit status is 0 only on `PASS (0/N)`; any hit, unreadable card or fetch failure exits non-zero.

Verified runs:

```
PASS (0/67) from scratch/lpi206_ml_campaign/w18r3_work/cleaned
PASS (0/67) from live Hugging Face
```

## 6. Honest limits

- The value classifications are judgements from repo metadata, file inventories and the cards' own documented footprints. I did not load and benchmark all 62 models; “gain” means documented, not independently re-measured here.
- Runtime figures (GiB, tok/s, VRAM) are quoted from the cards, which are the model authors' measurements, not re-run in this pass.
- The twin `.slqi` archives were compared by filename and byte size only, not hash.
- The 16/24/32 GB fit targets are arithmetic ceilings from parameter count with assumed KV headroom, not tested configurations.
- The gate is only as good as its regexes. The extra substring sweep covered the known blind spot (`sili` after `_` or a digit); other embedded spellings could still evade a pattern-based gate.
