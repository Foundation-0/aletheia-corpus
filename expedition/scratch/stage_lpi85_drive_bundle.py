#!/usr/bin/env python3
import hashlib
import json
import shutil
import sys
from pathlib import Path

ROOT = Path.cwd()
SRC = ROOT / "palomar-submissions"
DST = ROOT / "scratch" / "lpi85_drive_upload"
DIGEST = "ed85c48043d715ba8cbad341e4b74ce5981a3dc243252e46ef1d0f5ad2e1c375"

if not SRC.is_dir():
    raise SystemExit("FAIL: palomar-submissions missing")

DST.mkdir(parents=True, exist_ok=True)
files = sorted(p for p in SRC.iterdir() if p.is_file())
if len(files) == 0:
    raise SystemExit("FAIL: no submission packages found")

manifest = []
for src in files:
    dst = DST / src.name
    shutil.copyfile(src, dst)
    data = dst.read_bytes()
    manifest.append(
        {
            "name": src.name,
            "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
    )

lines = []
for item in manifest:
    lines.append(item["sha256"] + "  " + item["name"])
(DST / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")

receipt = {
    "id": "LPI-85",
    "ts_utc": "2026-12-15T09:15:00Z",
    "preregistration_sha256": DIGEST,
    "bundle_dir": "scratch/lpi85_drive_upload",
    "files": manifest,
}
(DST / "MANIFEST.json").write_text(
    json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
)
print("BUNDLE_FILES=" + str(len(manifest)))
for item in manifest:
    print(item["sha256"] + "  " + item["name"])
print("DONE")
