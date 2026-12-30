"""A deterministic SVG with exact counts and a shared percentage scale."""

from release55 import *


def figure(shared, trials):
    arm = obj("LOCK.json")["arm"]
    colors = ["#55657a", "#116e81", "#a84724"]
    title = "Non-facts admitted by the locked cascade"
    data = []
    for seed in SEEDS:
        val = get_validation(shared, arm, seed)
        rows = [("Validation", val["false_F"], val["negatives"])]
        for part, t in trials.items():
            (r,) = [
                z
                for z in t["METRICS"]
                if z["model"] == "instruct" and z["arm"] == arm and z["bank"] == part and z["seed"] == seed
            ]
            rows.append((BANK[part], r["cond_fp"] + r["non_delete"], r["proposed"]))
        data.append((seed, rows))
    peak = max(v / n for _, rows in data for _, v, n in rows)
    maximum = max(5, math.ceil(peak * 20) * 5)
    x0 = 210

    def width(p):
        return p * 600 / maximum

    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="818" viewBox="0 0 1080 818" role="img" aria-labelledby="title desc">',
        f'<title id="title">{title}</title>',
        '<desc id="desc">False factual admissions by seed on the validation and two test sets. The dashed line is the ID ceiling. Below it are median Stage 1 margins for plain OOD-55 frames.</desc>',
        '<rect width="1080" height="818" fill="#f9fbfd"/>',
        '<g font-family="DejaVu Sans, sans-serif">',
    ]

    def label(x, y, s, size=15, color="#23344a", weight=400, anchor="start"):
        out.append(
            f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{anchor}">{s}</text>'
        )

    label(26, 39, title, 26, weight=700)
    label(
        27,
        66,
        "Stage 1 false factual rate on proposed negatives, including both assertions and retractions",
        16,
    )
    for j in range(6):
        x = x0 + 120 * j
        out.append(f'<path d="M{x},112 v338" stroke="#d5e0eb"/>')
        label(x, 101, f"{j * maximum / 5:g}%", 14, anchor="middle")
    for j, (seed, rows) in enumerate(data):
        y = 125 + j * 116
        label(24, y + 40, str(seed), 16, weight=700)
        for i, (key, v, n) in enumerate(rows):
            top = y + i * 30
            label(190, top + 14, key, 15, anchor="end")
            out.append(
                f'<rect x="{x0}" y="{top}" width="{width(100 * v / n):.2f}" height="17" fill="{colors[i]}"/>'
            )
            label(840, top + 14, f"{v}/{n}", 15)
            label(1049, top + 14, f"{100 * v / n:.2f}%", 16, colors[i], 700, "end")
        if j != 2:
            out.append(f'<path d="M22,{y + 96} h1030" stroke="#d5e0eb"/>')
    out.append(
        f'<path d="M{x0 + width(1.5):.2f},110 v343" stroke="#552a70" stroke-width="2" stroke-dasharray="5 5"/>'
    )
    out.append('<path d="M28,487 h39" stroke="#552a70" stroke-width="2" stroke-dasharray="5 5"/>')
    label(
        79,
        492,
        "1.5% validation ceiling. G1a separately limits false assertions on the held-out sets to 3%.",
        15,
    )
    out.append('<path d="M24,515 h1032" stroke="#ccd6e0"/>')
    label(26, 554, "Which plain facts reached Stage 2 on OOD-55?", 24, weight=700)
    label(
        27,
        582,
        "Held clauses, all seeds. The median Stage 1 margin is the combined score minus its locked threshold.",
        16,
    )
    rows = [r for r in trials["fresh"]["FRAME_FLOW"] if r["seed"] == 0 and r["kind"] == "plain"]
    check(len(rows) == 3, "fresh plain frames")
    bound = max(2, 2 * math.ceil(max(abs(r["median_margin"]) for r in rows) / 2))

    def xpos(v):
        return x0 + 300 + 300 * v / bound

    for v in [-bound, -bound / 2, 0, bound / 2, bound]:
        x = xpos(v)
        label(x, 620, f"{v:g}", 14, anchor="middle")
        stroke = "#23344a" if not v else "#d5e0eb"
        out.append(f'<path d="M{x},633 v134" stroke="{stroke}"/>')
    label(850, 620, "Median", 14)
    label(1048, 620, "Admitted", 14, anchor="end")
    for i, r in enumerate(rows):
        y = 643 + i * 46
        v = r["median_margin"]
        x = min(xpos(v), xpos(0))
        w = abs(xpos(v) - xpos(0))
        col = colors[2 if v < 0 else 1]
        label(190, y + 16, r["cue"], 17, weight=700, anchor="end")
        out.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="20" fill="{col}"/>')
        label(850, y + 16, f"{v:+.3f}", 16, col, 700)
        label(1048, y + 16, f"{r['passed']}/{r['n']}", 16, anchor="end")
    label(27, 795, "A negative margin blocks the proposal before temporal classification.", 15)
    out.append("</g></svg>")
    return "\n".join(out) + "\n"


def get_validation(shared, arm, seed):
    (r,) = [
        r for r in shared["VALIDATION"] if r["arm"] == arm and r["seed"] == seed and r["model"] == "instruct"
    ]
    return r
