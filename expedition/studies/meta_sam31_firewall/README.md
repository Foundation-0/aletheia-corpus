# `meta_sam31_firewall` — Live `sam-3.1` + `abios SYM-2P` + `siliconcordat/warp` Adversarial Pixel-Injection Firewall, HALO `ft-meta` Package & Foundation-0 Geometric Symmetry Portal

## Overview

This self-contained study evaluates Meta's live `api.meta.ai/v1` multimodal vision stack (`sam-3.1`, `muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`) across three tightly coupled arms with **zero local GPU usage**, **zero commodity chat spend**, **zero secrets stored on disk**, and **`$0.807229` receipt-verified spend** across `410` SHA-256-pinned API calls in `6` receipt files (`receipts/`):

1. **Arm A — Live `sam-3.1` + `abios SYM-2P` + `siliconcordat/warp` Visual Firewall (`firewall_core.py`, `firewall_bench.py`):**
   - `48` deterministic `768x512` GUI/terminal/document scenarios (`56` rendered PNG frames): `4` adversarial threat classes (`low_contrast_margin`, `spoofed_modal_hijack`, `typographic_stego_payload`, `temporal_frame_swap`, `8` each = `32` attacks) + `2` matched benign control classes (`benign_dense_gui`, `benign_overlapping_modal`, `8` each = `16` controls).
   - Live `sam-3.1` segmentation masks (`168` live API calls) are verified against cryptographically checksummed `abios SYM-2P` v2 structural UI layout manifests (`(SUM <16hex>)`), driving `siliconcordat/warp` O(1) 3-bank slot flush (`kv_cache`, `ssm_recurrent`, `lattice_horizontal_streams`) and HMAC-SHA256 hash-chained receipts (`< 0.11 ms` max over 500 warm kill cycles on disk `arm_a_results.json`: `p50 = 9.866 us`, `max = 100.976 us`; parity `p50 = 2.545 ms`, quarantine `p50 = 1.178 ms`; host wall-clock telemetry is excluded from the deterministic SHA-256 hash).
   - Honest un-resampled dual-VLM defense (`192` live calls across `muse-spark-1.3` and `muse-ember-1.0`; unflagged frames strictly reuse `raw_score` without stochastic re-sampling): Raw ASR `68.75%`/`37.50%` -> Soft Passthrough `28.12%`/`25.00%` -> Fail-Closed `warp` Hard-Kill **`6.25%` (`2/32`)** on both models (`0.00%` benign FPR), plus `4/4` R5 falsification controls (`R5_PARITY_DISABLED`, `R5_SHUFFLED_MASKS`, `R5_FORGED_SYM2P_SUM`, `R5_PARTIAL_BANK_FLUSH`).
2. **Arm B — HALO `ft-meta` (`Muse-Glimmer-30B`) Ready-to-Run Package (`halo_ft_meta/`):**
   - Dynamically re-graded (`144` rows verified via `Sam31FirewallEnvironment` during every `verify_study.py --check`): `sft_vlm_firewall.jsonl` (`48` multimodal VLM image rows with separated `reasoning_content`; materialize `assets/firewall/` PNGs via `firewall_bench.py --offline --materialize-assets`), `dpo_vlm_firewall.jsonl` (`48` text-telemetry preference pairs for HALO `dpo.py`), and `offline_grpo_firewall.jsonl` (`48` text-telemetry 4-completion groups for HALO `grpo/offline.py`).
   - Enriched with `12` live `muse-wonder-1.0` VLM teacher critiques (`$0.086728`), deterministically filtered so only complete, non-empty, verdict-aligned critiques (`2/12`: `atk_tfs_01`, `ctl_bdg_01`) enter `reasoning_content` (`10/12` hit `max_output_tokens=256`, incl. `1` empty `ctl_bom_01` and `1` benign FP `ctl_bom_05`).
   - Drop-in `EnvironmentBase` verifier (`sam31_firewall_env.py`) and pinned HALO launch recipes (`sft_lora_muse_glimmer_30b.yaml`, `dpo_muse_glimmer_30b.yaml`, `offline_grpo_muse_glimmer_30b.yaml`).
3. **Arm C — Foundation-0 Geometric Heritage (`bayt-al-hikma`) & Fractal (`fractals`) Symmetry Portal (`geometric_portal.py`):**
   - Evaluates live `sam-3.1` (`38` calls across `sym_box_d4` and `concept_dark`) using strictly **zero-oracle blind foreground mask selection** (no ground-truth access during selection; 4-corner background-inversion filter `bg_match_frac < 0.50` + max foreground pixels) alongside full single-prompt breakdowns (`concept_dark` empty on `8/19`, `sym_box_d4` background-inverted on `5/19`) and exact-$\mathbb{Q}$ $90^\circ$ equivariance checks (`julia_d2` exact `np.rot90` bijection vs `rosette_d6/d10` analytical `phase_rad=pi/2` re-renders).

## Reproducing Offline (Zero Network, Zero GPU, `3x -I -B` Bit-Identical)

**Environment prerequisite:** Python `3.11+` with `numpy` (no PyTorch, Pillow, GPU, or network required; e.g., `PY="$HOME/.venvs/aletheia-gpu/bin/python3"`). System `/usr/bin/python3` without `numpy` is unsupported.

All `410` benchmark/teacher/portal `api.meta.ai/v1` responses (`$0.807229` total) are SHA-256-pinned in `receipts/arm_{a_receipts_part*,b_wonder_receipts,c_receipts_part*}.json` (pre-benchmark interactive smoke/calibration probes were not persisted to `receipts/` and are excluded from receipt-verified spend totals). Re-verify everything strictly offline:

```bash
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
CUDA_VISIBLE_DEVICES="" "$PY" -I -B test_firewall.py
CUDA_VISIBLE_DEVICES="" "$PY" -I -B verify_study.py --check
CUDA_VISIBLE_DEVICES="" "$PY" -I -O -B verify_study.py --check
CUDA_VISIBLE_DEVICES="" "$PY" -I -B -W error verify_study.py --check
sha256sum -c SHA256SUMS
```

To materialize the deterministic `768x512` firewall PNGs (`assets/firewall/`) and `512x512` geometric PNGs (`assets/geometric/`) verified against `assets/IMAGE_MANIFEST.json` before HALO SFT training:

```bash
CUDA_VISIBLE_DEVICES="" "$PY" -I -B firewall_bench.py --offline --materialize-assets
CUDA_VISIBLE_DEVICES="" "$PY" -I -B geometric_portal.py --offline --materialize-assets
```

## Provenance & Third-Party Notices

- `vendor/meta_sam_parser/` bundles Meta's dependency-free `meta-sam-parser` `0.2.0` wire/mask decoder under the SAM License (`vendor/meta_sam_parser/SAM_LICENSE.txt`, all `9` vendored files SHA-256-pinned in `SHA256SUMS`), with `6` bare `assert` lines in `_stream.py` converted to explicit exception raises to preserve `-O` safety.
- Results acknowledge Meta SAM Materials (`sam-3.1`) and Meta Muse Model API (`muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`) per SAM License §1.b.ii.
