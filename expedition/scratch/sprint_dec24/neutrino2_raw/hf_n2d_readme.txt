---
base_model: FermionResearch/Neutrino-2
pipeline_tag: text-generation
license: other
license_name: fermion-community-license-1.1
license_link: LICENSE.md
tags:
  - speculative-decoding
  - neutrino-2
  - fermion-research
  - apple-silicon
---

# Neutrino-2-Draft

A 131 MB speculative decoding head for [Neutrino-2](https://huggingface.co/FermionResearch/Neutrino-2). It takes Neutrino-2 past **100 tok/s** on a fanless 16 GB MacBook Air (M5): **102.1 tok/s** sustained, bursts up to 150 tok/s, against 50.3 tok/s without it. Neutrino-2 checks every drafted token before it is kept.

| Task on the M5 MacBook Air | With the head (tok/s) |
|---|---:|
| Structured output | 102.1 |
| Structured output, Fermion-KV at 32K | 98.9 |
| Math | 80.5 |
| Without the head | 50.3 |

- **Checked output:** lossless target verification across all draft lengths (`M=1..16`), keeping output unchanged under greedy and sampled decoding.
- **Mean acceptance:** 3.27 tokens per step in live runs.
- **Memory:** the head steps aside above 32,768 tokens of context, so a full 131K session stays at 6.3 to 6.5 GB of RAM.

## Files

| File | Size | SHA-256 | Used by |
|---|---:|---|---|
| `neutrino-2-draft-mac-v4.weights` | 137,539,456 B | `3e9c7f4fd60bd39d76e811ddfdb32371c8b693ee0a0947aad8f2c3b00f40ac69` | Apple silicon, fermion-research 0.3.23 and later (`fermion`, Collider) |
| `neutrino-2-draft-mac.weights` | 137,539,456 B | `ccb03b2bb175fa30121ce34923b56ed00ccce7bde80ddc5e361528dde42e5cb7` | Apple silicon, fermion-research 0.3.22 and earlier |
| `neutrino-2-draft-server.weights` | 136,455,910 B | `944a3108b1f71405c511f8b38433926332d243b5d76780ad9b2b55e0db810718` | NVIDIA GPUs, fermion-research 0.3.25 and later (one conversation at a time) |

## Usage

`fermion` downloads and checks the head on first run. Nothing to set up.

```bash
pip install -U fermion-research
fermion chat neutrino-2             # head on
fermion chat neutrino-2 --no-spec   # head off, same output
```

## Licence

Fermion Community License 1.1 (`LICENSE.md`): free for research, education and personal use, and for organisations under US$1M revenue and under US$1M funding raised. Larger organisations need a commercial licence: [fermionresearch.com/deploy](https://www.fermionresearch.com/deploy). See `NOTICE` for upstream attribution.
