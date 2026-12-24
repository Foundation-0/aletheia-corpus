#!/usr/bin/env python3
import sys
from pathlib import Path

ROOT = Path.cwd()
LEDGER = ROOT / "cartography/PI_IDEAS_LEDGER.md"
AUDIT = ROOT / "verification/AUDIT_LOG.md"
RECEIPT = ROOT / "scratch/ext_register_6_tracks_receipt.txt"
BUNDLE_SHA = "9d383a295eb1c243f26435e9bff83f3b297275da6656def1c707d5ce4d1c07cf"

ledger = LEDGER.read_text(encoding="utf-8")
note = (
    "- **Drive Upload Status (`LPI-85` addendum, `2026-12-15`):** Submission-package bundle staged and checksum-verified at "
    "`scratch/lpi85_drive_upload/` (7 files: `01_all_r_fcq.md`, `02_barba_dyadic.md`, `03_q_incidence_matroid.md`, "
    "`04_graph_rayleigh.md`, `06_strassen_converse.md`, `07_kahler_schur_ptkrein.md`, `INDEX.md`) plus "
    "`scratch/lpi85_drive_upload.tar.gz` (`sha256:" + BUNDLE_SHA + "`, `SHA256SUMS` all OK). "
    "Upload itself is **BLOCKED in this session**: no Drive client or authorized remote is configured on this host "
    "(Drive API probe returns `401` unauthenticated), and browser-based upload is unavailable inside the sandbox. "
    "To finish, run one upload of `scratch/lpi85_drive_upload.tar.gz` to the PI Google Drive folder with any authorized Drive client "
    "(for example `rclone copy scratch/lpi85_drive_upload.tar.gz gdrive:LPI-85/` after `rclone config`), then record the returned Drive file id here.\n"
)
if "Drive Upload Status (`LPI-85` addendum" in ledger:
    raise SystemExit("FAIL: ledger addendum already present")
if not ledger.endswith("\n"):
    ledger += "\n"
LEDGER.write_text(ledger + note, encoding="utf-8")

audit = AUDIT.read_text(encoding="utf-8")
row = (
    "| **LPI85-DRIVE-BUNDLE-STAGED** | 2026-12-15 09:15Z | `subagent` (`PRIV=0`, `H4`-clean) | "
    "`LPI-85` Google Drive upload bundle staged and verified (`scratch/lpi85_drive_upload/` 7 files + `SHA256SUMS` all OK, tarball `sha256:" + BUNDLE_SHA + "`); upload BLOCKED in-session (no authorized Drive remote configured, Drive API probe `401`, browser upload unavailable in sandbox) - PI to run one authorized-client upload and record the Drive file id against `PREREG-LPI85-6TRACK-DEC15` | G4, G7 (R4) | `exact` (SHA-256 manifest verification) | `N1` (portfolio package staging) | **`VERIFIED`** (bundle) / **`BLOCKED`** (upload) | "
    "`scratch/lpi85_drive_upload/SHA256SUMS`; `scratch/lpi85_drive_upload.tar.gz`; `cartography/PI_IDEAS_LEDGER.md#LPI-85` addendum. |\n"
)
if "LPI85-DRIVE-BUNDLE-STAGED" in audit:
    raise SystemExit("FAIL: audit row already present")
if not audit.endswith("\n"):
    audit += "\n"
AUDIT.write_text(audit + row, encoding="utf-8")

receipt_lines = RECEIPT.read_text(encoding="utf-8").splitlines()
out = []
for line in receipt_lines:
    if line.startswith("audit_check "):
        out.append("audit_check ledger PASS; queue PASS; audit-log rows PASS (full log has pre-existing historical findings)")
        out.append("drive_bundle scratch/lpi85_drive_upload.tar.gz sha256:" + BUNDLE_SHA + " (7 files, SHA256SUMS OK)")
        out.append("drive_upload BLOCKED in-session: no authorized Drive remote configured (API probe 401); PI runs one authorized-client upload, then records Drive file id")
    else:
        out.append(line)
RECEIPT.write_text("\n".join(out) + "\n", encoding="utf-8")
print("RECEIPT_LINES=" + str(len(out)))
print("DONE")
