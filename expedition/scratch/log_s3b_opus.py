#!/usr/bin/env python3
"""Log strictly non-leaking metadata for Round S3-B (Opus pure-lean) into AUDIT_LOG.md."""
from __future__ import annotations

import pathlib
from datetime import datetime, timezone

AUDIT = pathlib.Path.home() / "Projects" / "expedition" / "verification" / "AUDIT_LOG.md"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = AUDIT.read_text(encoding="utf-8")

if "ROUND-S3B-OPUS-e79e122ae1ba9c40" not in txt:
    block = (
        f"\n## ROUND-S3B-OPUS-e79e122ae1ba9c40 ({TS})\n"
        "- **Kind:** Private Round S3-B frontier strike (Compass #2, strictly pure math/FV `H4`, non-leaking metadata; private `0600` artifacts in air-gapped workspace)\n"
        "- **Model:** `claude/claude-opus-5-5 --scope pure-lean` (`verify_s3b_compass2_equiv_det_opus.py` `15,790` exact checks PASS, 3-mode R4 stdout `sha256:e79e122ae1ba9c40`; report `12,046 B` `sha256:b39be1723b72`, receipt `ab78c288221a`)\n"
        "- **Verdict:** `S3B_PARTIAL_REDUCTION_TO_CLASS_GROUP_WALL` (new number-field proofs `0`; aligned with `S3-A` scalar-det `G3` failure). Certified `A2/A4` negative controls, `A3` rank-twin non-tautology, `B1` Swan even-multiplicity gate (`2n`), `B2` Real Schur index-2 gate (`6,561` rational pencils), and `B4/B5` `Cl(Z[Q_8]) = Z/2` (`kappa(Swan 3) = kappa(root idele) = 1`, lifted to `SL_2(F_3)`). `O_{1+2}` Part C handed to `@definition-root` Wave 2 for exact verification.\n"
    )
    AUDIT.write_text(txt.rstrip() + "\n" + block, encoding="utf-8")
    print("LOGGED ROUND-S3B")
else:
    print("ALREADY_LOGGED")
