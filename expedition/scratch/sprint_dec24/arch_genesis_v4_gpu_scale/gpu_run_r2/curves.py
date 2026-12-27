"""Render loss and full-panel fit from replayed receipts, using only stdlib."""

import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT / "SUMMARY_R2.json").read_text())["results"]
parts = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="1210" height="1150" viewBox="0 0 1210 1150">',
    '<rect width="100%" height="100%" fill="#f6f7f9"/>',
    "<style>text{font:14px system-ui,sans-serif;fill:#39485c} .name{font-weight:650;font-size:17px} .small{font-size:12px}</style>",
]


def label(x, y, s, style=""):
    parts.append(f'<text x="{x}" y="{y}" {style}>{s}</text>')


def line(x, y, x2, y2, color="#dce3eb", style=""):
    parts.append(f'<line x1="{x}" y1="{y}" x2="{x2}" y2="{y2}" stroke="{color}" {style}/>')


label(34, 44, "CDQI 1M   /   Learning curves", 'style="font-size:26px;font-weight:700"')
label(
    34,
    74,
    "Each panel ends at its last update. The step scale varies by arm. Dashed lines mark the 90% fit threshold.",
)
colors = {"370": "#115ea7", "371": "#bb4a0c"}
for j, (seed, color) in enumerate(colors.items()):
    line(930 + j * 120, 37, 960 + j * 120, 37, color, 'stroke-width="4"')
    label(970 + j * 120, 42, seed)
label(236, 111, "Training loss   ·   every update and 64-step mean", 'class="name"')
label(727, 111, "Non-state accuracy   ·   full panel every 64 steps", 'class="name"')
for row, arm in enumerate(("cdqi", "no_csot", "no_delay", "qwen4_hd", "llama_rope", "alibi")):
    y = 137 + row * 165
    parts.append(f'<rect x="24" y="{y - 11}" width="1162" height="153" rx="9" fill="white"/>')
    label(42, y + 25, arm, 'class="name"')
    runs = {s: data[s][arm]["train"] for s in colors}
    xmax = math.ceil(max(v["steps"] for v in runs.values()) / 256) * 256
    for j, (s, r) in enumerate(runs.items()):
        stop = r["steps_to_90pct"]
        note = f"{stop:,}" if stop else "miss"
        label(42, y + 58 + j * 23, f"{s}   /   {note}", f'style="fill:{colors[s]}"')
    label(42, y + 113, "First full hit", 'class="small"')
    series = {}
    for seed, r in runs.items():
        with (ROOT / (r["tag"] + ".jsonl")).open() as f:
            series[seed] = [json.loads(l) for l in f]
    for x, top in ((236, 4), (727, 1)):
        w, h = 432, 108
        for fraction in (0, 0.5, 1):
            yy = y + h * (1 - fraction)
            line(x, yy, x + w, yy)
            label(
                x - 9,
                yy + 4,
                f"{fraction * top:g}" if top == 4 else f"{fraction:.0%}",
                'text-anchor="end" class="small"',
            )
            label(
                x + w * fraction,
                y + h + 19,
                f"{int(fraction * xmax):,}",
                'text-anchor="middle" class="small"',
            )
        if top == 1:
            line(x, y + 0.1 * h, x + w, y + 0.1 * h, "#637687", 'stroke-dasharray="4 4"')
        for seed, logs in series.items():

            def plot(points, alpha, width):
                coords = " ".join(
                    f"{x + w * t / xmax:.1f},{y + h * (1 - v / top):.1f}" for t, v in points
                )
                parts.append(
                    f'<polyline points="{coords}" fill="none" stroke="{colors[seed]}" stroke-opacity="{alpha}" stroke-width="{width}" stroke-linejoin="round"/>'
                )

            if top == 4:
                plot([(r["step"], r["loss"]) for r in logs], 0.18, 0.7)
                plot(
                    [
                        (j + 32, sum(r["loss"] for r in logs[j : j + 64]) / 64)
                        for j in range(0, len(logs), 64)
                    ],
                    1,
                    2,
                )
            else:
                plot([(r["step"], r["full"]["non_state_macro_128"]) for r in logs if "full" in r], 1, 2)
label(
    34,
    1138,
    "Steps × 2,048 = input tokens. Each full evaluation uses 64 held-out sequences per task at length 128.",
)
parts.append("</svg>")
(ROOT / "curves.svg").write_text("\n".join(parts) + "\n")
