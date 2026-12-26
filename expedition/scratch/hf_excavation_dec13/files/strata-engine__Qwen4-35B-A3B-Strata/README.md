---
license: apache-2.0
base_model: Qwen/Qwen4-35B-A3B
base_model_relation: quantized
pipeline_tag: text-generation
tags:
  - strata
  - qwen
  - qwen4
  - moe
  - quantization
  - mtp
---

<p>
<a href="https://github.com/Niko1221/Strata"><img class="dark:hidden" src="./assets/masthead-light.svg" width="100%" alt="Strata on GitHub"><img class="hidden dark:block" src="./assets/masthead-dark.svg" width="100%" alt="Strata on GitHub"></a>
</p>

<h1 align="center">Qwen4-35B-A3B for Strata</h1>

<p align="center"><b>Run Qwen4-35B-A3B on your own computer.</b> Three packs to choose from. It starts on a graphics card with 6 GB of memory, or on a Mac with 16 GB. Free and open source. No account needed.</p>

<p align="center">
  <a href="#get-started"><b>Get started</b></a> · <a href="#pick-your-pack">Pick your pack</a> · <a href="#how-close-is-each-pack-to-the-original">Quality</a> · <a href="#files">Files</a> · <a href="#support-strata">Support Strata</a>
</p>

**Qwen4-35B-A3B** is a free, open AI model from the Qwen team at Alibaba. It has 35 billion parameters, but for each word it writes it only uses a small part of itself, about 3 billion. Strata builds on that. It keeps the parts in use on your graphics card and the rest in your computer's memory or on your drive. That is how a model this size runs well on an ordinary gaming PC or a Mac.

## Get started

1. **Install Strata.** [Download the app for Windows, Linux or Mac](https://github.com/Niko1221/Strata/releases/latest). It needs no account.
2. **Choose Qwen4-35B-A3B** and the pack that fits your computer (see below).
3. **Start chatting.**

Qwen4-35B-A3B needs Strata 0.2.26 or newer.

<details>
<summary><b>Prefer the terminal?</b></summary>

Linux or Mac:

```sh
curl -fsSL --connect-timeout 15 --max-time 120 https://github.com/Niko1221/Strata/releases/latest/download/install.sh -o install.sh && sh install.sh
```

Windows PowerShell:

```powershell
irm -TimeoutSec 120 https://github.com/Niko1221/Strata/releases/latest/download/install.ps1 | iex
```

On Windows, open a new terminal afterwards. Then run `strata launch` and follow the prompts.

</details>

## Pick your pack

**Every pack starts on a graphics card with 6 GB of memory, or on a Mac with 16 GB or more.** With more memory it gets faster. The table shows the graphics card each pack is at its best on.

| Pack | Recommended GPU | Download |
| --- | --- | ---: |
| **Compact** | 12 GB | 11.49 GB |
| **Balanced** | 24 GB | 22.64 GB |
| **Ultra** | 32 GB | 28.08 GB |

- **Bigger packs are closer to the original model.** Ultra and Balanced stay very close. Compact is the small one: it gives up some quality to fit fully on a 12 GB card. [See the numbers](#how-close-is-each-pack-to-the-original).
- **Every pack needs one more file:** the model's lookup table, 11.52 GB. On a PC with plenty of RAM, Strata takes the more precise 21.76 GB version instead. It takes no graphics memory.
- **Less memory than recommended?** It still runs. Strata keeps what fits on the card and reads the rest from RAM or from the drive. Answers come slower, and in our tests they were the same answers.

## How close is each pack to the original?

**Ultra picks the same next word as the original model 97.6% of the time, Balanced 96.8% and Compact 89.3%.** Each pack is a smaller copy of the original, so a little is lost on the way. This is how much.

<p>
<img class="dark:hidden" src="./assets/quality-light.svg" width="100%" alt="How often each pack picks the same next word as the original Qwen4-35B-A3B, measured on 36 test prompts. Ultra (28.08 GB): 97.6%. Balanced (22.64 GB): 96.8%. Compact (11.49 GB): 89.3%.">
<img class="hidden dark:block" src="./assets/quality-dark.svg" width="100%" alt="How often each pack picks the same next word as the original Qwen4-35B-A3B, measured on 36 test prompts. Ultra (28.08 GB): 97.6%. Balanced (22.64 GB): 96.8%. Compact (11.49 GB): 89.3%.">
</p>

- **Ultra and Balanced stay very close.** When the original is sure of the next word, Ultra changes it in 0.04% of cases and Balanced in 0.13%.
- **Compact is clearly further away.** It changes a sure word in 3.69% of cases. Choose it for a small graphics card or a small download, not for the best quality.

<details>
<summary>How this was measured</summary>

The original model (full precision, BF16) and each pack continued the same 36 test prompts, 160 tokens per prompt, 5,760 tokens in all. At every token, the word the pack would write next is compared with the word the original would write.

| Pack | Same next word | Original's top 5 in the pack's top 5 | Drift (KL) | Changes a sure word |
| --- | ---: | ---: | ---: | ---: |
| Ultra | 97.622% | 100.000% | 0.013379 | 0.04% |
| Balanced | 96.788% | 99.983% | 0.026649 | 0.13% |
| Compact | 89.288% | 99.514% | 0.213052 | 3.69% |

- **Drift (KL)** measures how far the pack's whole list of likely next words is from the original's. Lower is better.
- **A sure word** is one the original gives a probability of 90% or more.
- **The hardest prompt** of the 36 scored 91.87% for Ultra, 90.62% for Balanced and 75.62% for Compact.
- **One test set.** These 36 prompts do not show how the packs behave on every kind of task.

</details>

## Recommended settings

| Setting | With thinking | Without thinking |
| --- | ---: | ---: |
| `temperature` | 1.0 | 0.7 |
| `top_p` | 0.95 | 0.80 |
| `top_k` | 20 | 20 |
| `presence_penalty` | 0.0 | 1.5 |

These are the settings the model's makers recommend. Thinking is on by default.

## Files

| File | What it is | Size |
| --- | --- | ---: |
| `Qwen4-35B-A3B-Compact.strata` | The Compact pack | 11.49 GB |
| `Qwen4-35B-A3B-Balanced.strata` | The Balanced pack | 22.64 GB |
| `Qwen4-35B-A3B-Ultra.strata` | The Ultra pack | 28.08 GB |
| `Qwen4-35B-A3B-PLE-Q4.gguf` | The lookup table that every pack needs | 11.52 GB |
| `Qwen4-35B-A3B-PLE-Q8_0.gguf` | The same lookup table, stored more precisely | 21.76 GB |
| `Qwen4-35B-A3B-MTP.strata` | Optional draft file. Makes answers faster | 0.38 GB |
| `Qwen4-35B-A3B-Loop.safetensors` | Optional add-on. Lets the model go over its reasoning a second time | 0.15 GB |
| `Qwen4-35B-A3B-Vision.strata` | The part that reads images. Not yet measured with these packs | 0.89 GB |

**About the Loop add-on.** In the 36-prompt test it left quality about the same, and on an M5 Max it made answers about a third slower (from 79–80 to 51–53 tokens a second with Compact).

<details>
<summary>What is inside a pack</summary>

- **One file per pack.** It holds the part of the model that every word uses, the 10,240 "experts" (small specialist blocks, of which the model picks a few for each word), and a small guide of about 0.16 GiB. The guide tells Strata which experts are likely to be needed next, so it can fetch them from RAM or the drive ahead of time.
- **More precision where it matters.** Experts that are used often, and the layers at the start and end of the model, are stored more precisely than the rest. On average an expert weight takes 2.13 bits in Compact, 4.85 in Balanced and 6.21 in Ultra. The original uses 16.
- **Compact in detail.** 6,560 of its experts (64.1%) are stored at 1.81 bits per weight, 2,576 (25.2%) at 2.19 bits, 784 (7.7%) at 3.19 and 4.19 bits, and 320 (3.1%) at 4.19 bits.
- **Trained, not only rounded.** The packs were made with quantization-aware training: the model was trained to work with the reduced precision.
- **Chat memory is small.** At the default setting a conversation takes 10,560 bytes per token, about 0.32 GiB for 32K tokens.

</details>

<details>
<summary>File checksums (SHA-256)</summary>

```text
57bd0ebba1813cbbc0677803fe63ea35a09bb6131273da765a8a2dde979a4829  Qwen4-35B-A3B-Compact.strata
8f2ee55fe78b42653909e2d21caa8a120e7e9cf055b4af30506b2beca1340be7  Qwen4-35B-A3B-Balanced.strata
63c6473c4e561457590e9b209ad6b0366011a60fdec12f6d74781e2bb2205438  Qwen4-35B-A3B-Ultra.strata
2d98fe1c307fa80497dfc5e10ac47afddee0154a210f420431fe51831cda2c60  Qwen4-35B-A3B-PLE-Q4.gguf
d40e5a44c5859d1a9c215c219feb1108d212898f8f3b74565703e3147d7bbf56  Qwen4-35B-A3B-PLE-Q8_0.gguf
a88c15d27b271bb379ff03755c49bea761d5c17ec55ddb0b3ef36e1a3eebcbc2  Qwen4-35B-A3B-MTP.strata
072faae7c344eaa807fa19c0e6c2a1d87bec7503452f5403be75d05e2210b7f2  Qwen4-35B-A3B-Loop.safetensors
950cf1924f70cc7022d77a8608e2530441c877c4668095571392ded39f2005b0  Qwen4-35B-A3B-Vision.strata
```

</details>

## Support Strata

<p align="center">
  <b>Help keep local AI fast, independent, and open to everyone.</b><br>
  <sub>Strata is built independently and released free under the MIT license. Sponsoring on GitHub or buying a coffee directly funds new GPU kernels, model quantizations, and hardware testing.</sub>
</p>

<p align="center">
  <a href="https://github.com/sponsors/Niko1221"><img src="./assets/btn-sponsor.svg" alt="Sponsor Strata on GitHub" height="44"></a>&nbsp;&nbsp;
  <a href="https://buymeacoffee.com/strataengine"><img src="./assets/btn-coffee.svg" alt="Buy Strata a coffee" height="44"></a>
</p>

## Licence

- **The model:** Qwen4-35B-A3B is made by the Qwen team at Alibaba and released under the [Apache 2.0 licence](https://www.apache.org/licenses/LICENSE-2.0). The files here are builds of [Qwen/Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B) packed for Strata.
- **The Strata engine:** [MIT](https://github.com/Niko1221/Strata/blob/main/LICENSE).

<!-- Quality chart data. The quality chart is drawn from this table. Edit a row, then run tools/make_charts.py.

| Pack | Download | Same next word |
| --- | ---: | ---: |
| Ultra | 28.08 GB | 97.6% |
| Balanced | 22.64 GB | 96.8% |
| Compact | 11.49 GB | 89.3% |

-->

<!-- Source: the figures in this card come from "Qwen4-35B-A3B Strata quants: quality, memory, speed and side files"
(measurements of 4 December 2026). Model facts, the licence and the recommended settings come from the Qwen team's model
card. -->
