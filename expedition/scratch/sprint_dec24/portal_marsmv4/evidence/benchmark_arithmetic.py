"""Recompute all complete published W/D/L rows and dimensional arithmetic."""
from math import atan, cos, log10, pi, sqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT / "repo"
TRIPLE = re.compile(r"`(\d+)\s*[-–]\s*(\d+)\s*[-–]\s*(\d+)`")
NUMBER = re.compile(r"[+-]?\d+\.\d+")

for name in ("README.md", "ARCHITECTURE.md"):
    for line_number, line in enumerate((REPO / name).read_text().splitlines(), 1):
        match = TRIPLE.search(line)
        if not line.startswith("|") or not match:
            continue
        w, d, l = map(int, match.groups())
        before, after = line.split(match[0], 1)
        n = w + d + l
        score = (w + d / 2) / n
        elo = 400 * log10(score / (1 - score))
        fields = [s.strip() for s in after.split("|")[1:-1]]
        displayed = [float(NUMBER.search(s)[0]) for s in fields if NUMBER.search(s)]
        report_score, report_elo = displayed[:2]
        delta_pct = abs(100 * score - report_score)
        delta_elo = abs(elo - report_elo)
        ratio = "na"
        if len(displayed) == 5:
            bot, other, stated_ratio = displayed[2:]
            ratio = f"{bot/other:.6f} vs {stated_ratio:.3f}"
        status = "rounding" if delta_pct <= 0.005001 and delta_elo <= 0.051 else "check published digits"
        declared_n = re.search(r"\b(16|32|64|128|256)\b", before.split("|")[-2])
        if declared_n and int(declared_n[0]) != n:
            status += " WDL sum mismatch"
        print(f"{name}:{line_number}\t{w}-{d}-{l}\t{n}\t{score*100:.6f}%\t{elo:+.6f}\t{ratio}\t{status}")

p = 136 / 256
se = sqrt(((120 + 32 / 4) / 256 - p*p) / 256)
print(f"Official unpaired descriptive SE={100*se:.4f} pp; naive interval {100*(p-1.96*se):.4f}%..{100*(p+1.96*se):.4f}%")
print(f"Official ratio={32.21/33.98:.9f}, batch rates={256/.270:.7f} K/ {256/1.368:.7f} K; fwd ratio={1.368/.270:.7f}")
print(f"Kernel breakdown subtotals CUDA/Metal={sum([.022,.004,.119,.055,.021,.045]):.3f}/{sum([.063,.019,.649,.296,.062,.181]):.3f} ms")
print(f"10K/65.72 ms={10000/65.72:.6f} K/s; cold/warm ratios={872/152.3:.6f}/{918/462.5:.6f}")
print(f"Teacher clock ratios L20/L22={62.12/33.98:.6f}/{89.22/50.90:.6f}; sims estimates={872*32.21:.3f}, {152.3*62.12:.3f}")
print(f"Elapsed reduction for 1.666->1.368: {(1-1.368/1.666)*100:.6f}%; throughput gain={(1.666/1.368-1)*100:.6f}%")
print(f"RO ratio={.375/.181:.6f}; cold gain={(152.3/119.1-1)*100:.6f}%; warm gain={(462.5/295.7-1)*100:.6f}%")
print(f"{150*9.3/60:.3f} min; steps/epoch={676608//1024}, tail per epoch={676608%1024}; max rotation={2*atan(1.25):.9f} rad")
print(f"Q1.15/INT8 bare bytes=65332/32666 = {65332/1024:.6f}/{32666/1024:.6f} KiB; LOMG f32+header={16+32666*4}")
tree = __import__("json").loads((ROOT / "evidence/tree.json").read_text())
for entry in tree["tree"]:
    if entry["path"].endswith((".egd4", ".bin")) and entry["type"] == "blob":
        size = entry["size"]
        rows, remainder = divmod(size-16, 304 if entry["path"].endswith(".bin") else 88)
        if remainder:
            raise ValueError(entry)
        print(f"{entry['path']}: {size} bytes = 16 + {rows}*{(size-16)//rows}")
z = cos(pi/9)
print(f"AFM condition numbers 8x8={((1+z)/(1-z)):.9f}, {((1+z*z)/(1-z*z)):.9f}")
