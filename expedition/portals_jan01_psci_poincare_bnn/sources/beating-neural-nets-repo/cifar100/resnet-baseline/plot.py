"""Run python plot.py [test|val] to write an SVG to stdout."""

import argparse
from html import escape
from math import log10

from compare import comparison

PAPER, INK, NOTE, GRID = "#FCFBF7", "#142F3A", "#455D67", "#D4DDDA"
HL, NET = "#006C72", "#B74720"


def text(x, y, value, size=25, color=INK, weight=400, anchor="start"):
    return (
        f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
        f'font-weight="{weight}" text-anchor="{anchor}">{escape(str(value))}</text>'
    )


def line(x, y, u, v, color=GRID, width=1):
    return f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>'


def mark(x, y, color, r=8, opacity=1):
    shape = (
        f'path d="M0 -{r * 1.44} l{r * 1.44} {r * 1.44} l-{r * 1.44} {r * 1.44} l-{r * 1.44} -{r * 1.44}Z"'
        if color == NET
        else f'circle r="{r * 1.18}"'
    )
    return (
        f'<{shape} transform="translate({x:.1f} {y:.1f})" fill="{color}" '
        f'stroke="{PAPER}" stroke-width="2" opacity="{opacity}"/>'
    )


def size(row):
    return int(row["deployed_bytes"])


def accuracy(row):
    return int(row["correct"]) / int(row["images"])


def family(row):
    return NET if "torch_top1" in row else HL


PAIRS = [
    ("pairs256", "r14-w11-q3"),
    ("pairs1024", "r24-w16-q3"),
    ("rules", "r22-w46-q3"),
    ("photos", "r18"),
]
NAMES = {
    "pairs256": "256 rule pairs",
    "pairs1024": "1,024 rule pairs",
    "rules": "Rules only",
    "photos": "Stored photos",
    "r18": "8-bit ResNet-18",
    "r14-w11-q3": "3-bit ResNet-14",
    "r24-w16-q3": "3-bit ResNet-24",
    "r22-w46-q3": "3-bit ResNet-22",
}


def svg(split):
    scores, _ = comparison()
    rows = {m: row for (s, m), row in scores.items() if s == split}
    official = split == "test"
    label = "Official test" if official else "Validation"
    a, b = "pairs1024", "r24-w16-q3"
    assert size(rows[b]) <= size(rows[a]) < 70_000
    extra = int(rows[b]["correct"]) - int(rows[a]["correct"])
    lead = (
        f"Under 70 KB, a ResNet got {extra:,} more images right than the heuristic "
        f"({rows[b]['top1']} vs. {rows[a]['top1']})."
    )
    title = "CIFAR-100 under a byte limit"
    yield '<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1080" viewBox="0 0 1800 1080" role="img" aria-labelledby="title desc">'
    yield f'<title id="title">CIFAR-100. {lead}</title>'
    yield (
        f'<desc id="desc">{label} accuracy by total size of the files used to classify an image. '
        "Circles are heuristic classifiers. Diamonds are residual neural networks. "
        "Within each family, pale points have a more accurate or equally accurate, equal or smaller alternative. "
        "The table gives exact validation and test scores under matching file size limits.</desc>"
    )
    yield f'<rect width="1800" height="1080" fill="{PAPER}"/>'
    yield '<g font-family="Helvetica Neue,Arial,sans-serif" style="font-variant-numeric:tabular-nums">'
    yield text(
        72,
        50,
        f"HEURISTICS vs. RESNET   /    {label.upper()}    ·    {int(rows[a]['images']):,} IMAGES",
        23,
        NOTE,
        650,
    )
    yield text(68, 162, title, 94, INK, 650)
    yield text(72, 224, lead, 38, INK)
    yield line(72, 268, 1728, 268, width=2)

    # Left panel. Every measured classifier gets a mark, including variants
    # and classifiers that keep copies of the training images.
    left, right, top, bottom = 146, 940, 374, 805

    def x(bytes_):
        return left + (right - left) * (log10(bytes_) - 2.7) / 5.6

    def y(p):
        return bottom - (bottom - top) * p / 0.9

    yield text(72, 332, label + " accuracy", 33, INK, 650)
    for xpos, color, caption in [(565, HL, "Heuristic"), (772, NET, "ResNet")]:
        yield mark(xpos, 322, color, 8)
        yield text(xpos + 23, 332, caption, 28, color, 600)
    for i in range(0, 100, 20):
        py = y(i / 100)
        yield line(left, py, right, py)
        yield text(left - 15, py + 8, f"{i}%", 23, NOTE, anchor="end")
    for i, tick in enumerate(("1 KB", "10 KB", "100 KB", "1 MB", "10 MB", "100 MB"), 3):
        px = x(10**i)
        yield line(px, bottom, px, bottom + 7, NOTE)
        yield text(px, bottom + 36, tick, 23, NOTE, anchor="middle")
    yield text((left + right) / 2, bottom + 80, "Total file size (log scale)", 27, NOTE, 550, "middle")

    for color in (HL, NET):
        group = (r for r in rows.values() if family(r) == color)
        dots, steps, best = [], [], 0
        for r in sorted(group, key=lambda row: (size(row), -accuracy(row))):
            px, py = x(size(r)), y(accuracy(r))
            improves = accuracy(r) > best
            dots.append(mark(px, py, color, 8 if improves else 6.5, 1 if improves else 0.43))
            if improves:
                steps.append(f"H{px:.1f} V{py:.1f}" if steps else f"M{px:.1f} {py:.1f}")
                best = accuracy(r)
        steps.append(f"H{right}")
        yield f'<path d="{" ".join(steps)}" fill="none" stroke="{color}" stroke-width="2" opacity=".47"/>'
        yield from reversed(dots)

    # Right panel. Each ResNet is inside its paired heuristic's limit on both splits.
    first, last = 1025, 1728
    yield text(first, 332, "Same byte limit, same images", 33, INK, 650)
    cols = [
        (first + 28, "Classifier"),
        (1476, ("Test" if official else "Val.") + " bytes"),
        (1595, "Val."),
        (last, "Test"),
    ]
    for j, (col, name) in enumerate(cols):
        yield text(col, 385, name, 23, NOTE, 500, "end" if j else "start")

    gap = 485 / len(PAIRS)
    for i, pair in enumerate(PAIRS):
        start = 402 + i * gap
        yield line(first, start, last, start)
        for s in ("val", "test"):
            assert size(scores[s, pair[1]]) <= size(scores[s, pair[0]]), pair
        for j, model in enumerate(pair):
            baseline = start + gap * (0.40 + 0.39 * j)
            color = family(rows[model])
            yield mark(first + 6, baseline - 8, color, 7)
            yield text(first + 28, baseline, NAMES[model], 25, color, 550)
        for metric, (px, _) in enumerate(cols[1:]):
            values = (
                [size(rows[m]) for m in pair]
                if metric == 0
                else [accuracy(scores["val" if metric == 1 else "test", m]) for m in pair]
            )
            for j, v in enumerate(values):
                num = f"{v:,}" if metric == 0 else f"{v:.2%}"
                weight = 700 if metric and v == max(values) else 400
                yield text(px, start + gap * (0.40 + 0.39 * j), num, 26, INK, weight, "end")

    yield line(72, 914, 1728, 914, width=2)
    yield text(
        72,
        958,
        "Size includes the program, all learned weights and any stored photos. The OS and language runtimes are excluded.",
        27,
        INK,
        500,
    )
    yield text(
        72,
        997,
        "Heuristics use no imports or kernel ridge regression. ResNets are trained with PyTorch and run as standalone CPU programs.",
        25,
        NOTE,
    )
    yield text(
        72,
        1042,
        "Steps show the best measured score under each limit. Both splits were previously used. 1 KB = 1,000 B.",
        21,
        NOTE,
    )
    yield text(1728, 1042, "github.com/Trinkle23897/beating-neural-nets", 21, NOTE, 500, "end")
    yield "</g></svg>"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=("test", "val"), nargs="?", default="test")
    print("\n".join(svg(parser.parse_args().split)))
