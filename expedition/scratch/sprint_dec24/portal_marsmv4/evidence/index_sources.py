"""Verify all tracked text and index every original physical line and audit signal."""
from collections import Counter
from hashlib import sha1, sha256
from pathlib import Path
import gzip
import io
import json
import re

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent / "repo"

SIGNALS = {
    "literal": re.compile(r"(?<![\w.])(?:0x[0-9a-f]+|\d+(?:\.\d*)?(?:e[+-]?\d+)?)(?:[uUlLfF]+)?(?![\w.])", re.I),
    "guard": re.compile(r"\b(?:if|else|clamp|fminf?|fmaxf?|isfinite|assert|throw|static_assert|check|overflow|underflow|satur\w*|floor|safe\w*|epsilon|eps|denom\w*)\b", re.I),
    "formula": re.compile(r"\$|(?:=|\+=|-=).*(?:[+*/^]|\bsqrt|\bexp|\bmax|\bmin|tanh|norm)|\b(?:LLG|Cayley|Möbius|Schulz|Jacobi|eigen\w*)\b", re.I),
    "performance": re.compile(r"\b(?:benchmark\w*|bench|throughput|latency|perf\w*|FLOP\w*|occupancy|complexity|Mnps|bd/s|sims/s|clock|Elo|bandwidth|speedup|milliseconds)\b|\bO\(", re.I),
    "verification": re.compile(r"\b(?:test|verify|parity|perft|gradcheck|check-clean|D4|D_4|unitarity|reference|oracle|sanity|exact|SHA-256)\b", re.I),
}

files = []
totals = Counter()
with (ROOT / "line_audit_index.tsv.gz").open("wb") as target,      gzip.GzipFile(fileobj=target, mode="wb", mtime=0, filename="") as compressed,      io.TextIOWrapper(compressed, encoding="utf-8", newline="\n") as index:
    index.write("path\tline\tstart_byte\tend_byte_exclusive\tsignals\n")
    for entry in json.loads((ROOT / "tree.json").read_text())["tree"]:
        if entry["type"] != "blob":
            continue
        path = entry["path"]
        local = REPO / path
        record = {key: entry[key] for key in ("path", "mode", "size", "sha")}
        record["materialized"] = local.is_file()
        if not local.is_file():
            files.append(record)
            continue
        data = local.read_bytes()
        git_sha = sha1(f"blob {len(data)}\0".encode() + data, usedforsecurity=False).hexdigest()
        if len(data) != entry["size"] or git_sha != entry["sha"]:
            raise ValueError(f"worktree text differs from Git at {path}")
        if b"\0" in data:
            raise ValueError(f"unexpected binary payload: {path}")
        data.decode("utf-8", errors="strict")
        cursor = 0
        counts = Counter()
        for line_number, raw in enumerate(data.splitlines(keepends=True), start=1):
            end = cursor + len(raw)
            if path.endswith("_src.inc"):
                tags = ["generated"]
            else:
                source = raw.decode()
                tags = [name for name, regex in SIGNALS.items() if regex.search(source)]
            counts.update(tags)
            index.write(f"{path}\t{line_number}\t{cursor}\t{end}\t{','.join(tags)}\n")
            cursor = end
        if cursor != len(data):
            raise ValueError(f"incomplete byte index: {path}")
        record.update(sha256=sha256(data).hexdigest(), lines=len(data.splitlines()), signals=dict(counts))
        totals.update(counts)
        files.append(record)

embedded = (REPO / "mac/marsv4_metal_src.inc").read_text()
shader = (REPO / "mac/marsv4_metal.metal").read_bytes()
decoded = bytes(int(code, 16) for code in re.findall(r"\b0x([\da-f]{2})\b", embedded))
if shader != decoded:
    raise ValueError("checked-in generated Metal bytes differ from canonical source")
summary = {
    "tracked_blobs": len(files),
    "text_blobs": sum(item["materialized"] for item in files),
    "text_bytes": sum(item["size"] for item in files if item["materialized"]),
    "text_lines": sum(item.get("lines", 0) for item in files),
    "signal_lines_by_kind": dict(totals),
    "embedded_metal_bytes": len(decoded),
    "embedded_metal_matches": True,
    "files": files,
}
(ROOT / "source_inventory.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps({key: value for key, value in summary.items() if key != "files"}, indent=2))
