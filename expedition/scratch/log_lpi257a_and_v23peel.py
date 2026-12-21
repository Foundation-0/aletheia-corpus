#!/usr/bin/env python3
"""Log LPI-257A and Tidepool v2.3 SOP-27 Why-Peel into AUDIT_LOG.md."""
from __future__ import annotations

import pathlib
from datetime import datetime, timezone

AUDIT = pathlib.Path.home() / "Projects" / "expedition" / "verification" / "AUDIT_LOG.md"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = AUDIT.read_text(encoding="utf-8")

blocks = []
if "LPI-257A-PHYS-ADA-f0ef262694394f07" not in txt:
    blocks.append(
        f"\n## LPI-257A-PHYS-ADA-f0ef262694394f07 ({TS})\n"
        "- **Kind:** Zero-skim 4-portal excavation (`K-11`, `SOP-9/10/18/19/27`, `vibe/mistral-5-0-flash`, `231.8s`, `0` em dashes)\n"
        "- **Portals (4/4 HTTP 200):** `generalised.si/research/statistical-mechanics` (GSI Lean 4 dipolar Ising + Fermi gas variational/area-law bounds), `openai.com/index/gpt-ada-physics/` (2026-12-21, links both `arXiv:2612.30255` + Craig `LPI-256`), `github.com/openai/jillclimb` (`main@0ebfe1cd`, Rust deterministic snapshot+fuel JS/WASM engine, `0/7` pillar hit -> novel harness), `arXiv:2612.30255` (De Luca/Silverstein/Torroba, 120p, `gbdl/ds-frontier`, rational Chern-Simons period matching `p'_3 = 20/3 + 8 m_3` with `-1/3`, `-1/6` shifts).\n"
        "- **Verifier:** `verify_lpi257a_operators.py` (`50/50` PASS, `0` floats, `0` bare asserts, 3-mode R4 stdout `sha256:f0ef262694394f07`).\n"
        "- **Artifacts:** `scratch/lpi257_math_phys_ml_portals/EXCAVATION_LPI257A_PHYS_ADA.md` (`5fd13885e6fd`), `LPI257A_LINK_DAG.json` (`17c3db3a`), `RECEIPT_LPI257A.md` (`63bf2b461b0e`).\n"
    )

if "LPI-239-SOP27-PEEL-V23-ae3e6febb969" not in txt:
    blocks.append(
        f"\n## LPI-239-SOP27-PEEL-V23-ae3e6febb969 ({TS})\n"
        "- **Kind:** Mandatory `SOP-25 x SOP-27` Why-Peel + `T1-T4` False-Bedrock Sieve on Tidepool v2.3 pilot (`vibe/mistral-5-0-nano`, `440.6s`, `0` em dashes)\n"
        "- **Verdict:** Headline surprise INVERTS (sphere residual HELPS `+0.5420 BPB`, `4.777844` vs prior-only `5.319824`, gate `0.563173`; `-0.5420` was sign-inverted); `T1` REFUTED, `T2` CONFIRMED (32-group quantized prior captures `0.1614/1.4390` bigram bits, fixed `GF(16)` readout rank `<=64`, scale-miscalibrated logits), `T4` `FALSE_BEDROCK_SUSPECT` (`2.3220 BPB` gap = `0.7356` first-order under-use + `1.5863` beyond-bigram/budget).\n"
        "- **Compute/Cert Bottlenecks:** `G1 0.790x` driven by pressure solver (`63.94%` of wall at `4.77%` flops, `pressure.hpp:79-82,14-31,105-115`) + host loadavg `4.3-4.6`; `G5 0.9912x` driven by certificate residual `C = 46.849 ms` (`~4,572` calls x `10.25 us`).\n"
        "- **Next Spec (`v2.4`):** `V4-1` AVX-512 site-major pressure solver (`>=2.0x` -> `G1=1.1053x`), `V4-2` hoisted 8-lane SIMD cert + integer bit-op `nextafter` (`C<=6 ms` -> `G5=1.1089x`), `V4-3` restore revealed-prefix lanes, `V4-4` `K=4` noise-draw eval averaging (`4.7501 BPB`), `V4-5` learned per-site pressure weights.\n"
        "- **Artifacts:** `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V23_PILOT.md` (`ae3e6febb969`), `RECEIPT_SOP27_PEEL_TIDEPOOL_V23.md` (`38d076fc295b`).\n"
    )

if blocks:
    AUDIT.write_text(txt.rstrip() + "\n" + "".join(blocks), encoding="utf-8")
    print(f"LOGGED {len(blocks)} blocks into AUDIT_LOG.md")
else:
    print("ALREADY_LOGGED")
