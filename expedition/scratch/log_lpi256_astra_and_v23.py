#!/usr/bin/env python3
"""Log non-leaking metadata for LPI-256 Strike 2 (Astra) and LPI-239 Tidepool v2.3 pilot into AUDIT_LOG.md."""
from __future__ import annotations

import pathlib
from datetime import datetime, timezone

AUDIT = pathlib.Path.home() / "Projects" / "expedition" / "verification" / "AUDIT_LOG.md"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = AUDIT.read_text(encoding="utf-8")

blocks = []
if "LPI-256-STRIKE2-ASTRA-9cf164cc1a39280e" not in txt:
    blocks.append(
        f"\n## LPI-256-STRIKE2-ASTRA-9cf164cc1a39280e ({TS})\n"
        "- **Kind:** Private pre-Round-S3 `DI-1` implication audit (strictly non-leaking metadata; private artifacts `0600` in air-gapped workspace)\n"
        "- **Model:** `codex/gpt-6.3-astra --thinking xhigh` (`960.5s`, report `11,942 B` `sha256:3144ad0a9cf6`, `0` em dashes)\n"
        "- **Verifier:** R4 3-mode identical stdout `sha256:9cf164cc1a39280e`, `14,806` exact checks PASS (`0` floats, `0` bare asserts)\n"
        "- **Verdict:** `S3_COMPASS_UPGRADED` (surgical upgrade to Compass #3a only via Craig ordered traversal current `(S186)` applied before endpoint collapse; `#1 -> #2 -> #3` order and `#3b` preserved; no Compass #0; all three global barriers `G1/G2/G3` remain intact; matter exterior powers `-1 -> -4` logged as negative control for `#2`).\n"
    )

if "LPI-239-TIDEPOOL-V23-PILOT-c18cfaecf8c5bd51" not in txt:
    blocks.append(
        f"\n## LPI-239-TIDEPOOL-V23-PILOT-c18cfaecf8c5bd51 ({TS})\n"
        "- **Kind:** Controlled 30s/arm Stage-3B pilot (`seed=23901`, 4 pinned CPU threads, `vibe/mistral-5-0-flash --thinking high`)\n"
        "- **Verdict:** `NO_GO_WITH_NEXT_PEEL` (`G1 FAIL 5/6 [0.790x AR]`, `G2 FAIL 5/10 [Val BPB 4.777844 vs v2.2 4.846770, AR 2.455890]`, `G3 PASS 25/25`, `G4 PASS 13/13 [W4 KL 0.005753 -> 0.001010, prior_max_w4_logit_delta 0.200870 -> 0.000000]`, `G5 FAIL 21/25 [scan savings 0.2573 PASS, cert 1.0, 0 flips, speed 0.9912 < 1.10 under host loadavg 4.3-4.6]`, `G6 PASS 15/15`)\n"
        "- **Key Diagnostic:** Frozen diagnostics run on both v2.2 and v2.3 weights; residual drag `-0.531303`; self-test `79/79` PASS, W4 parity `16/16`, `WEIGHTS=0`, `0` em dashes.\n"
        "- **Artifacts:** `scratch/lpi206_ml_campaign/REPORT_W23_LPI239_TIDEPOOL_V23_PILOT.md`, `RECEIPT_TIDEPOOL_V23_PILOT.md`, aggregate JSON `sha256:c18cfaecf8c5bd51` (3-mode R4 identical).\n"
    )

if blocks:
    AUDIT.write_text(txt.rstrip() + "\n" + "".join(blocks), encoding="utf-8")
    print(f"LOGGED {len(blocks)} blocks into AUDIT_LOG.md")
else:
    print("ALREADY_LOGGED")
