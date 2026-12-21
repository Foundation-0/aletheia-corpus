#!/usr/bin/env python3
"""Log Moissanite-Labs/quant PR #209 and Issue #210 handoff into AUDIT_LOG.md."""
from __future__ import annotations

import pathlib
from datetime import datetime, timezone

AUDIT = pathlib.Path.home() / "Projects" / "expedition" / "verification" / "AUDIT_LOG.md"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = AUDIT.read_text(encoding="utf-8")

if "LPI-258-QUANT-HANDOFF-PR209-0367ed8c89ba" not in txt:
    block = (
        f"\n## LPI-258-QUANT-HANDOFF-PR209-0367ed8c89ba ({TS})\n"
        "- **Kind:** Public org handoff (`SOP-11b`, `SOP-24` `apros`, `vibe/mistral-5-0-nano`, `388.7s`, `WEIGHTS=0`)\n"
        "- **Target:** `Moissanite-Labs/quant` PR `#209` (`https://github.com/Moissanite-Labs/quant/pull/209`, branch `feat/nemotron-cascade3-quant-handoff`) + MacBook tracking Issue `#210` (`https://github.com/Moissanite-Labs/quant/issues/210`).\n"
        "- **Verification:** `verify_apros_gate.py --dupes` `0` failures / `0` warnings across doc, PR body, and issue body; `0` em dashes, `0` prohibited prefixes, `0` internal IDs, `0` host paths; remote file re-fetched byte-identical `sha256:0367ed8c89ba635a`.\n"
        "- **Artifacts:** `scratch/lpi258_nemotron_cascade3_2612_27713/QUANT_HANDOFF_NEMOTRON_CASCADE3.md`, `RECEIPT_LPI258_QUANT_HANDOFF.md` (`732ec52973d8`).\n"
    )
    AUDIT.write_text(txt.rstrip() + "\n" + block, encoding="utf-8")
    print("LOGGED PR #209 + Issue #210")
else:
    print("ALREADY_LOGGED")
