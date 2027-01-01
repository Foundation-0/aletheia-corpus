#!/usr/bin/env python3
"""Split SHARD2_ML_KERNELS_PHYS_COLLAB_RAW.md into two <=4.5MB halves so 4M Savant finishes cleanly."""
from pathlib import Path
import re

RETRO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480")
SRC = RETRO / "SHARD2_ML_KERNELS_PHYS_COLLAB_RAW.md"
OUT_A = RETRO / "SHARD2A_ML_KERNELS_RAW.md"
OUT_B = RETRO / "SHARD2B_PHYS_COLLAB_RAW.md"

text = SRC.read_text(encoding="utf-8", errors="replace")
# Split by file section markers `=== FILE:` or `# FILE:` or `## FILE:`
pat = re.compile(r"(?m)^(?=## FILE:|=== FILE:|--- FILE:)")
parts = pat.split(text)
if len(parts) < 4:
    # Fallback: split on level-1/2 markdown headings with file paths
    pat2 = re.compile(r"(?m)^(?=### `|## `|--- `)")
    parts = pat2.split(text)

if len(parts) < 4:
    # Pure byte-balanced split preserving first 250KB spine in both halves
    spine_end = text.find("\n\n", min(len(text) - 1, 220_000))
    if spine_end < 0:
        spine_end = min(len(text), 220_000)
    spine = text[:spine_end]
    body = text[spine_end:]
    mid = body.find("\n#", len(body) // 2)
    if mid < 0:
        mid = len(body) // 2
    half_a = spine + "\n\n<!-- SHARD 2A BODY -->\n" + body[:mid]
    half_b = spine + "\n\n<!-- SHARD 2B BODY -->\n" + body[mid:]
else:
    # Keep header/spine (parts[0..k] up to ~200KB) in both halves, route rest by domain keywords + size balance
    spine_parts = [parts[0]]
    spine_len = len(parts[0])
    idx = 1
    while idx < len(parts) and spine_len + len(parts[idx]) < 280_000 and "PI_IDEAS_LEDGER" in "".join(spine_parts[-1:]) or (idx < 6 and spine_len < 260_000):
        spine_parts.append(parts[idx])
        spine_len += len(parts[idx])
        idx += 1
    spine = "".join(spine_parts)
    ml_kw = re.compile(r"(kernel|cuda|triton|quant|siliquant|ozaki|rns|rope|spinor|enuminous|transformer|weft|loom|train|attention|fp16|bf16|fp8|kv.?cache|inference|graph_det|titans|egha|engram|kakko|river|antifold|brainmaxxing|trellis)", re.I)
    a_chunks, b_chunks = [], []
    a_sz = b_sz = len(spine)
    CAP = 4_400_000
    for chunk in parts[idx:]:
        hdr = chunk[:300]
        is_ml = bool(ml_kw.search(hdr))
        if is_ml and a_sz + len(chunk) <= CAP:
            a_chunks.append(chunk)
            a_sz += len(chunk)
        elif (not is_ml) and b_sz + len(chunk) <= CAP:
            b_chunks.append(chunk)
            b_sz += len(chunk)
        elif a_sz <= b_sz and a_sz + len(chunk) <= CAP:
            a_chunks.append(chunk)
            a_sz += len(chunk)
        elif b_sz + len(chunk) <= CAP:
            b_chunks.append(chunk)
            b_sz += len(chunk)
    half_a = spine + "\n" + "".join(a_chunks)
    half_b = spine + "\n" + "".join(b_chunks)

# Hard cap each half at 4.5MB cleanly at a newline
for p, data in ((OUT_A, half_a), (OUT_B, half_b)):
    b = data.encode("utf-8")
    if len(b) > 4_500_000:
        b = b[:4_500_000].rsplit(b"\n", 1)[0] + b"\n"
    p.write_bytes(b)
    print(f"{p.name}: {len(b)/1e6:.2f} MB, lines={b.count(b'\\n')}")
