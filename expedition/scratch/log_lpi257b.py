#!/usr/bin/env python3
"""Log LPI-257B excavation into AUDIT_LOG.md."""
from __future__ import annotations

import pathlib
from datetime import datetime, timezone

AUDIT = pathlib.Path.home() / "Projects" / "expedition" / "verification" / "AUDIT_LOG.md"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = AUDIT.read_text(encoding="utf-8")

if "LPI-257B-CHORUS-ARXIV-7a9cfac2a40979d9" not in txt:
    block = (
        f"\n## LPI-257B-CHORUS-ARXIV-7a9cfac2a40979d9 ({TS})\n"
        "- **Kind:** Zero-skim 5-portal excavation (`K-11`, `SOP-9/10/18/19/27`, `vibe/mistral-5-0-flash`, `849.4s`, `0` em dashes)\n"
        "- **Portals (5/5):** `wdlctc.github.io/chorus-grad.html` + `github.com/wdlctc/chorus-grad` (`main@3153702`, `paper/main.tex` read in full, 91 public author repos incl. `chorus-grad-8b`, `open-attention-residuals`, `delta-attention-residuals-code`); `arXiv:2601.07372v2` (`Engram`, DeepSeek+Peking, U-shaped `rho` 75-80% allocation, `100B` table offload `<=2.8%`); `arXiv:2611.10556v2` (`onona`, Luo et al., post-softmax twin-table rank escape `det L != 0` breaking `d+1` to `2d+1`); `arXiv:2603.10145v2` (`Lost in Backpropagation`, Godey+Artzi, Eq. 10 `ker(W^T)` gradient annihilation `95-99%`).\n"
        "- **Key Cross-Pollinations:** Exact `LPI-255` (`S65/S71`) match on Generalized Sigsoftmax multiplier `m(z) = 1 + alpha(1 - sigmoid(alpha*z + gamma))` (strict two-regime crossover at `z* = -gamma/alpha`, `m = 1 + alpha/2`, concave Jensen bound); direct `Tidepool` (`LPI-239`) transfer candidates (`Eq. 10 R_ret` diagnostic for fixed `GF(16)` readout bottleneck, sparse-channel 3-5x LR / 0 WD, zero-served-cost folding, Offloading Trap ban).\n"
        "- **Verifier:** `verify_lpi257b_operators.py` (`60/60` exact `int`/`Fraction` PASS, `0` floats, `0` bare asserts, smuggling suite verified, 3-mode R4 stdout `sha256:7a9cfac2a40979d9`).\n"
        "- **Artifacts:** `scratch/lpi257_math_phys_ml_portals/EXCAVATION_LPI257B_CHORUS_ARXIV.md` (`da0c0d8b564c`), `LPI257B_LINK_DAG.json`, `RECEIPT_LPI257B.md` (`50671f2e59e6`).\n"
    )
    AUDIT.write_text(txt.rstrip() + "\n" + block, encoding="utf-8")
    print("LOGGED LPI-257B")
else:
    print("ALREADY_LOGGED")
