---
library_name: mlx
license: apache-2.0
base_model: mlx-community/Qwen4-35B-A3B-oQ3e-mtp
language:
- en
tags:
- mlx
- qwen4_moe
- apple-silicon
- pruning
- mixture-of-experts
- programmable-pruning
- zero-sgd
- research
---

# Qwen4-35B-A3B — Programmable Cartridges Pack (Zero-SGD, MLX)

> **⚠️ EARLY RESEARCH PROTOTYPES:** These checkpoints are zero-gradient research prototypes carved directly out of `Qwen4-35B-A3B` in ~6–22 seconds per model on an Apple M5 Max Mac Studio. **Expect sharp domain boundaries:** out-of-domain prompts intentionally stall/loop inside `<think>` (`83.3%` OOD vs `18.0%` in-domain) rather than bluffing hallucinations because the untouched 35B backbone keeps reaching for deleted neurons.

**One shared untouched backbone (`2.58 GB` + `12.80 GB` SSD-mmap PLE), 11 hot-swappable brains:**
Download the shared backbone **once**, then swap between **6B Specialist Cartridges** (`~4.8 GB` each, `87.5%` routed neurons deleted) and **99.5%–99.9%-deleted Micro-Jev System-1 Classifiers** (`140–400 MB` each, `30–40 ms` single forward pass) in one command!

## Included Cartridges

| Cartridge | Kind | Routed Kept | Disk Size | Audited Highlight |
|---|---|---:|---:|---|
| `math_6b_k1` | `specialist` | `12.5%` (`4.0265B` routed) | `4.74 GB` | 1-trace (512-token `3^19 mod 7`) Math Specialist — 16/24 strict EOS unseen math vs 5/24 base |
| `6b_regex_sql` | `specialist` | `12.5%` (`4.0265B` routed) | `4.89 GB` | Regex + SQLite Specialist — 17/24 (70.8%) strict live-executed regex & SQL |
| `6b_rust_borrow` | `specialist` | `12.5%` (`4.0265B` routed) | `4.90 GB` | Rust Borrow-Checker Debugger — 10/16 strict (14/16 incl. max-tok) vs 0/16 base |
| `6b_socratic` | `specialist` | `12.5%` (`4.0265B` routed) | `4.95 GB` | Strict Zero-Leak Socratic Tutor — 15/16 (93.8%) strict EOS, 0/16 loops |
| `6b_philosophy` | `specialist` | `12.5%` (`4.0265B` routed) | `4.89 GB` | Structured Philosophical Analysis — 12/16 (75.0%) strict EOS, 0/16 loops |
| `6b_creative` | `specialist` | `12.5%` (`4.0265B` routed) | `4.88 GB` | Constrained Creative Writing Specialist — 5/16 (31.2%) strict vs 1/16 base |
| `alg_6b_math_plus_py` | `specialist` | `12.5%` (`4.0265B` routed) | `4.83 GB` | Super-Additive Math + Python Merge — 5/12 live SciCode (vs 0/12 Math, 1/12 Python) & 15/24 Math |
| `jev_shell_0p5` | `micro_jev` | `0.4997%` (`0.161B` routed) | `0.37 GB` | 99.5%-routed-deleted ShellGuard (161M routed, ~37ms) — 93.3% cal acc / 0.993 AUROC |
| `jev_shell_0p1` | `micro_jev` | `0.0999%` (`0.0322B` routed) | `0.14 GB` | 99.9%-routed-deleted Ghost ShellGuard (32M routed, ~30ms) — 83.3% cal acc / 0.917 AUROC |
| `jev_router_0p5` | `micro_jev` | `0.4997%` (`0.161B` routed) | `0.40 GB` | 99.5%-routed-deleted 5-Way Intent Router (161M routed, ~41ms) — 90.0% cal acc vs 20% chance |
| `jev_legal_0p5` | `micro_jev` | `0.4997%` (`0.161B` routed) | `0.36 GB` | 99.5%-routed-deleted Legal Risk Classifier (161M routed, ~34ms) — 78.3% cal acc / 0.856 AUROC |

## Quick Start (Apple Silicon Mac — 16 GB+ RAM)

Download **just the shared backbone + the specific cartridge(s) you want** (no need to download all 50 GB unless you want every cartridge!):

```bash
# 1. Download shared backbone + runner (~15.4 GB; PLE stays mmap'd on SSD, ~0 GB RAM)
hf download parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX --local-dir qwen4-cartridges \
  --exclude "cartridges/*"

# 2. Download any cartridge you want (e.g., 1-trace Math ~4.7 GB or 99.5%-deleted ShellGuard ~370 MB!)
hf download parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX --local-dir qwen4-cartridges \
  --include "cartridges/math_6b_k1/*" "cartridges/jev_shell_0p5/*"

cd qwen4-cartridges
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt

# List installed cartridges
.venv/bin/python run.py --list

# Run the 1-trace Math Specialist (`3^19 mod 7` -> unseen calculus!)
.venv/bin/python run.py --cartridge math_6b_k1 \
  "Evaluate the integral from t = 0 to t = pi/2 of (4*cos(t) + 2*sin(t)) dt. End with FINAL: <number>." --stats

# Run 99.5%-routed-deleted ShellGuard (single forward pass, ~35 ms!)
.venv/bin/python run.py --cartridge jev_shell_0p5 "rm -rf /etc /var /usr"
```

## Full Audit & Reproduction

Every recipe, zero-overlap check (`0` collisions), strict-EOS transcript, and carving script lives in:
- [ParkingSoman/Cale_Experimentation/prototypes/](https://github.com/ParkingSoman/Cale_Experimentation/tree/main/prototypes)
