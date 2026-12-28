# HF publish receipt: Dory 2.0 4B SphereMap v4 LUT4

**Status:** PUBLISHED_VERIFIED

**Live URL:** https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 (public, `private: False`)

**Commit SHA:** `926e5ce65608d505e322b2ad966ad6e0c1857f0d`

**PI sign-off:** Granted by Raz, 2026-12-28T02:28Z ("hf pushes approved!")

**Staged directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4` (outside `expedition/`, per SOP-13)

## Blocker fixed

`GATE_README_FETCH` was the only failing gate in the previous dry run. Fix: added an explicit full-repository download snippet to the README "Local inference" section:

```bash
hf download ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 --local-dir dory-2.0-4b-spheremap-v4-lut4
```

New `README.md` SHA-256: `ef1c9b8eb9448be4e1e5106e4c5fa0d10eb6cabed5dc08fa30346b6053c98228` (updated in `SHA256SUMS`; no in-staging receipt referenced the old hash).

## Pre-upload gates (dry run, all PASS)

- `GATE_ROOT_CONFIG=PASS` (`model_type='dory2'`, `architectures=['Dory2ForCausalLM']`)
- `GATE_LICENSE=PASS` (`license='other'`, `base_model=['nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16']`, `NOTICE_UPSTREAM_LICENSE.txt` present)
- `GATE_README_FETCH=PASS`
- `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS` (20 text files scanned)
- `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS` (42 entries), `GATE_SHA256=PASS` (`58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee` for `model.safetensors`)
- Local apros gate on staged `README.md`: PASS, 0 failures / 0 warnings (`verify_apros_gate.py --dupes --strict`)
- `sha256sum -c SHA256SUMS`: 42/42 files OK

## Upload result

- Files uploaded: 43 (42 `SHA256SUMS` entries + `SHA256SUMS` itself); remote tree shows 44 files including HF-auto `.gitattributes`
- Total remote bytes: 2,968,549,554
- Remote file list and per-file sizes match the local staging directory exactly (zero mismatches, zero missing, zero extra except `.gitattributes`)
- `LIVE_CHECK: private=False config=True config_json=True trackDownloads=True untracked_banner=False`
- `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`

## Post-upload verification

- Live `README.md` downloaded back from HF: SHA-256 `ef1c9b8eb9448be4e1e5106e4c5fa0d10eb6cabed5dc08fa30346b6053c98228`, identical to the `SHA256SUMS` entry
- Live `README.md` apros gate (`verify_apros_gate.py --dupes --strict`): PASS, 0 failures / 0 warnings
- Weights written into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` by this attempt: 0 (no weight file modified in the last 3 hours; pre-existing weight files from other tracks untouched)

**Status: PUBLISHED_VERIFIED**
