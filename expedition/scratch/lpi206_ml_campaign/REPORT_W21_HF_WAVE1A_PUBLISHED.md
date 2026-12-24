# Wave 1A | DSSC diffusion model published | 2026-12-21

**Status: PUBLISHED AND VERIFIED** (public, MIT, download tracking enabled).
- Model: https://huggingface.co/ahrazzle/dssc-baremetal-diffusion-poc-mlabs
- Collection: https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f (1 item, public)
- HF commit: `37896630aa107907ecaf98b55b4ca5e6ee173da0`
- Staging: `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/dssc-baremetal-diffusion-poc-mlabs/`
- Live readback: all 13 uploaded files byte-identical, plus Hub-generated .gitattributes. No compiled ELF files uploaded.

## Weight verification

| Check | Result |
|---|---|
| Checkpoints | 15/15 (5 N1, 5 N2 vanilla, 5 N2 laminar) |
| FP32 payload | 3,921,920 B, 980,480 parameters |
| Fingerprints vs original science | 15/15 exact, 0 mismatches |
| Safetensors vs raw | 0 payload byte mismatches |
| Safetensors SHA-256 | `709c24e744c5a4b4878cb6083c9a21c08eb1860801df4f14cb359404bf28f9eb` |
| Raw bin SHA-256 | `4f358f10d241259f772eb42ac2f96288808f2ee4e1e47a9b910550bb24a0634a` |
| Science JSON SHA-256 (original and retrained) | `bc13eb1c1d1c53a39f287db863d442d44cca78a1469541d0a9f6bd43eabea82f` |
| Split manifest SHA-256 (original and retrained) | `5333b5e1c1c2ccf1daf37e0f04af24f197603a58ac53c479b7d347cb2fd133d9` |

## Frozen inference

- GCC 16.2.1 x86_64: `make` and `make PORTABLE=1` both exit 0, reload binary weights, no training.
- Native vs portable: 0 evaluation mismatches, 0 prediction difference (120 cases, 5,120 scalars), byte-identical outputs.
- Python Safetensors vs both C++ engines: max absolute difference 4.76837158203125e-7. Custom N1/N2 examples: 0.
- N1: violations 9,626→4,640 (-51.80%), 40.94% head skip, 15,775 vs 3,009 committed flips, exact recovery 0/2,560.
- N2 NFE=8: endpoint MSE 0.0180823683→0.0126864366 (-29.84%), sliced W2 0.095695→0.080529.
- N2 limitations: raw curl RMS 0.559775→0.879268, equal-arc turn 0.003124→0.012242 (prior trajectory replay).
- Original science criteria 6/7. CPU-only, NVML absent. ARM64 software fallback supplied, hardware execution untested.

## Release gates

| Gate | Result |
|---|---|
| R4 `-I -B` | rc=0 |
| R4 `-I -O -B` | rc=0 |
| R4 `-I -B -W error` | rc=0 |
| R4 environment | CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE=1, 0 bare asserts |
| Native R4 stdout SHA-256 (all three) | `88db01bb591e0f89fb023469d7e823558366f488f36558229b84d10609665c56` |
| Portable R4 stdout SHA-256 (all three) | `3ca28ff4a7898cbb05ecf2f1ee015e0e6f9e3ccda107c3f1c58b10517dc4268e` |
| verify_apros_gate.py --dupes | local rc=0, live rc=0, 0 failures/warnings |
| SHA256SUMS | rc=0, 12/12 entries; live copies verified |
| Publishing helper | dry-run rc=0, publish rc=0, LIVE_CHECK PASS |

All newly exported weights, staging files and compiled binaries were created outside expedition in the canonical release directory. Original Stage-2 files are untouched. Pre-existing unrelated Safetensors and binary fixtures were observed in expedition, so a tree-wide literal WEIGHTS=0 claim cannot be made.
