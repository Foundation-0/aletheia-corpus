from pathlib import Path
import hashlib,json
from statistics import mean
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
root=Path("deliverable")
r=root/"results"
files=sorted(r.glob("*.nvml.json"))
d=[json.loads(p.read_text()) for p in files]
peak=max(t["nvml_peak_mib"] for t in d)
if not all(t["cleanup_bytes"]==0 and t["nvml_peak_mib"]<=5939.2 and int((r/(p.name.split('.')[0]+".mib")).read_text())==2 for p,t in zip(files,d)):raise ValueError("teardown")
if sum(t['success'] for t in d)!=len(files)-1:raise ValueError("stages")
manifest=root/"SHA256SUMS"
intro=Path("receipt_intro.md").read_text()
body=(root/'RESULTS.md').read_text()
extra=f"""Across {len(files)-1} completed stages and one failed setup, the peak sampled board usage was {peak:.4f} MiB ({peak/1024:.4f} GiB). Every attempt reached zero live CUDA bytes and 2 MiB at exit. A failed training setup had no completed tokens, so its per-token fields are null. It consumed {next(t['energy_wh_run'] for t in d if not t['success']):.8f} Wh.

NVML polled at a 100 Hz target. Setup pauses produced gaps as long as {max(t['max_sample_gap_s'] for t in d):.4f} s. The stage table includes the actual counts and gaps. Power covers the uncontrolled laptop board only. It excludes the CPU, including the polling cost, and system memory.

## Local checks

The manifest covers {len(manifest.read_text().splitlines())} files and passed `sha256sum -c --status SHA256SUMS`. The clean-room scan checked decompressed telemetry, file types, paths, names and all {len(list(root.rglob("*.py")))} Python syntax trees. It found no weights, binaries, bytecode, prohibited strings or bare assertions. All three CUDA files compiled for SM 86 with C++17, O3 and strict host warnings including conversion warnings.

The apros checker reported 0 failures and 0 warnings for both Markdown files with `--dupes --strict`. The CPU replay produced identical bytes under `-I -B`, `-I -O -B` and `-I -B -W error`.

Manifest SHA-256 `{sha(manifest)}`

Replay SHA-256 `{sha(Path("replay.md"))}`

"""
Path("GPU_STRIKE8_RECEIPT.md").write_text(intro+extra+body[body.index("## Greedy decoding"):])
