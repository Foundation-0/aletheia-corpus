---
license: apache-2.0
language:
  - en
base_model: plasmova/Superintelligence-1
pipeline_tag: text-generation
---

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo-light.svg" />
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo.svg?v=3" />
    <img src="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo.svg?v=3" alt="Superintelligence" width="84" />
  </picture>
</p>

<h1 align="center">Superintelligence 1 (GGUF)</h1>

<p align="center">
  Official GGUF quantizations of <a href="https://huggingface.co/plasmova/Superintelligence-1">Superintelligence 1</a> (v1.1.0, 72.9M SOTA frontier reasoning language model).
</p>

## Files

| File | Quantization | Size | Recommended Use |
| :--- | :---: | :---: | :--- |
| `Superintelligence-1-F16.gguf` | `F16` | 146.6 MB | Full-precision reference and evaluation |
| `Superintelligence-1-Q8_0.gguf` | `Q8_0` | 78.3 MB | Best quality-to-size balance (recommended for desktop & Ollama) |
| `Superintelligence-1-Q4_K_M.gguf` | `Q4_K_M` | 50.8 MB | Ultra-compact edge and mobile inference |

## Usage

### llama.cpp

Native `superintelligence` architecture support is available on the [`superintelligence`](https://github.com/CyberTofue/llama.cpp/tree/superintelligence) branch of `llama.cpp`:

```bash
git clone -b superintelligence https://github.com/CyberTofue/llama.cpp.git
cd llama.cpp
cmake -B build && cmake --build build --config Release -j
./build/bin/llama-cli -m Superintelligence-1-Q8_0.gguf -sys "Reasoning effort: medium"
```

### Ollama

Using the [`superintelligence`](https://github.com/CyberTofue/ollama/tree/superintelligence) build of Ollama:

```bash
echo 'FROM ./Superintelligence-1-Q8_0.gguf' > Modelfile
ollama create superintelligence-1 -f Modelfile
ollama run superintelligence-1
```

## Benchmarks (`v1.1.0`)

At **50.8 MB (`Q4_K_M`) / 78.3 MB (`Q8_0`)**, Superintelligence 1 beats billion-parameter models up to **2,400x larger** across math and science reasoning:

- **GSM8K:** **19.0%** pass@1 (**23.6%** maj@8) · beats `LLaMA-1 13B` (17.8%), `Gemma 1 2B` (17.7%), `MobileLLM-R1 140M` (16.3%), `GPT-3 175B` (15.6%), `Llama-2 7B` (14.6%), `LaMDA 137B` (14.3%), `Qwen1.5 0.5B` (12.2%), `TinyLlama 1.1B` (1.4%), `Gemma 3 270M` (1.4%)
- **MATH-500:** **4.0%** pass@1 (**7.2%** maj@8, **19.0%** pass@8) · single-try beats `Llama-2 13B` (3.9%), `LLaMA-1 13B` (3.9%), `Llama-2 7B` (2.5%), `PaLM 8B` (1.5%)
- **ARC-Challenge:** **27.3%** · beats `BLOOM 1.7B` (26.9%), `Pythia 1B` (26.5%), `BLOOM 1.1B` (25.7%), `Pythia 410M` (24.3%), `OPT-350M` (23.9%)
- **General & Commonsense:** **SciQ** 79.4% (beats `OPT-350M`), **ARC-Easy** 47.5% (beats `OPT-350M` & `GPT-2`), **WinoGrande** 50.9% (beats `BLOOM 560M` & `OPT-125M`), **HellaSwag** 31.8%, **PIQA** 58.7%

See [plasmova/Superintelligence-1](https://huggingface.co/plasmova/Superintelligence-1) and [CyberTofue/Superintelligence-1](https://github.com/CyberTofue/Superintelligence-1) for full charts, evaluation commands, and architecture details.
