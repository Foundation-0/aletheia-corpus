#!/usr/bin/env python3
"""Deterministic vector figures for the RMSNorm-resolvent / tangential-Kronecker paper.

Pure Python stdlib. Emits three publication-grade SVG figures into ./figures/.
All numbers are transcribed exactly from the archived live-probe results and the
zero-float rational verifier of the companion study; no data file is read at
run time, so the figures are self-contained. No matplotlib, no network, no
randomness, no timestamps: byte-identical output across runs and interpreter
modes. Every data access is guarded by an explicit check that raises SystemExit
with a message, so -O and -W error runs behave identically.
"""

import hashlib
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "figures")

# ---------------------------------------------------------------- exact data

# Matched-norm radial vs tangential held-out KL ratios (Experiment 1).
H1 = {
    "B": {"median": 9.223173099458069e-15, "predicted": 3.0133601719249453e-16,
          "median_signed": 9.223173099458069e-15, "n": 864},
    "I": {"median": 1.847537753385216e-14, "predicted": 3.825854393881035e-16,
          "median_signed": -1.847537753385216e-14, "n": 864},
}
KILL_GATE = 0.1

# Radial energy fraction of the actual 2-bit final-down-projection error at
# round-to-nearest (Experiment 2).
RADIAL_FRACTION_RTN = {"B": 0.0024819601604307985, "I": 0.002171216144784547}

# Held-out 2-bit KL (natural logs, 766 prose positions) and arithmetic hits
# (out of 142) per clipping objective (Experiment 3).
KL = {
    "RTN":         {"B": 0.6176480927428768, "I": 0.6361805560220443},
    "RAW":         {"B": 0.12690266537338027, "I": 0.13936572543918205},
    "ACT_DIAG":    {"B": 0.12332941442598487, "I": 0.12536718411021155},
    "KRON_SIGMA":  {"B": 0.12824336408429224, "I": 0.13035901154074356},
    "SHUF_0":      {"B": 0.12260251772888954, "I": 0.1363024194659843},
    "SHUF_1":      {"B": 0.1486606160378686, "I": 0.14886295368828217},
    "SHUF_2":      {"B": 0.12252214356823986, "I": 0.13260095113650022},
    "TANG_KRON":   {"B": 0.11644250747944472, "I": 0.11820994769142337},
}
ARITH = {  # correct out of 142
    "FP32":       {"B": 140, "I": 141},
    "RTN":        {"B": 116, "I": 133},
    "RAW":        {"B": 135, "I": 139},
    "ACT_DIAG":   {"B": 138, "I": 140},
    "KRON_SIGMA": {"B": 138, "I": 140},
    "TANG_KRON":  {"B": 140, "I": 141},
}

def need(cond, msg):
    if not cond:
        raise SystemExit("data check failed: %s" % msg)

for _m in ("B", "I"):
    need(_m in H1 and _m in RADIAL_FRACTION_RTN, "model %s present" % _m)
    for _k in KL:
        need(_m in KL[_k], "KL %s/%s" % (_k, _m))
    for _k in ARITH:
        need(_m in ARITH[_k], "arith %s/%s" % (_k, _m))
need(len(KL) == 8 and len(ARITH) == 6, "table sizes")

# ---------------------------------------------------------------- SVG framework

FONT = "Georgia,'DejaVu Serif','Liberation Serif',serif"
INK = "#1a1a1a"
MUTED = "#6b6b6b"
GRID = "#d9d9d9"
C_B = "#0072B2"   # Okabe-Ito blue
C_I = "#D55E00"   # Okabe-Ito vermillion
C_NULL_B = "#7fb2d9"
C_NULL_I = "#e8a183"
C_GATE = "#b00020"

def fmt(v):
    s = "%.2f" % float(v)
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    if s == "-0":
        s = "0"
    return s

def esc(s):
    return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))

class SVG:
    def __init__(self, w, h):
        self.w = w
        self.h = h
        self.el = []

    def add(self, s):
        self.el.append(s)

    def line(self, x1, y1, x2, y2, stroke=INK, sw=1.0, dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        self.add('<line x1="%s" y1="%s" x2="%s" y2="%s" stroke="%s" stroke-width="%s"%s/>'
                 % (fmt(x1), fmt(y1), fmt(x2), fmt(y2), stroke, fmt(sw), d))

    def rect(self, x, y, w, h, fill="none", stroke="none", sw=1.0, rx=0):
        self.add('<rect x="%s" y="%s" width="%s" height="%s" fill="%s" stroke="%s" stroke-width="%s" rx="%s"/>'
                 % (fmt(x), fmt(y), fmt(w), fmt(h), fill, stroke, fmt(sw), fmt(rx)))

    def circle(self, cx, cy, r, fill=INK, stroke="none", sw=1.0):
        self.add('<circle cx="%s" cy="%s" r="%s" fill="%s" stroke="%s" stroke-width="%s"/>'
                 % (fmt(cx), fmt(cy), fmt(r), fill, stroke, fmt(sw)))

    def poly(self, pts, stroke=INK, sw=1.0, fill="none", dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        p = " ".join("%s,%s" % (fmt(x), fmt(y)) for x, y in pts)
        self.add('<polyline points="%s" fill="%s" stroke="%s" stroke-width="%s"%s/>'
                 % (p, fill, stroke, fmt(sw), d))

    def polygon(self, pts, fill=INK, stroke="none", sw=1.0):
        p = " ".join("%s,%s" % (fmt(x), fmt(y)) for x, y in pts)
        self.add('<polygon points="%s" fill="%s" stroke="%s" stroke-width="%s"/>'
                 % (p, fill, stroke, fmt(sw)))

    def text(self, x, y, s, size=12, anchor="start", fill=INK, weight="normal",
             style="normal", rotate=None):
        tr = ' transform="rotate(%s %s %s)"' % (fmt(rotate), fmt(x), fmt(y)) if rotate is not None else ""
        self.add('<text x="%s" y="%s" font-family="%s" font-size="%s" fill="%s" text-anchor="%s" font-weight="%s" font-style="%s"%s>%s</text>'
                 % (fmt(x), fmt(y), FONT, fmt(size), fill, anchor, weight, style, tr, esc(s)))

    def arrow(self, x1, y1, x2, y2, stroke=INK, sw=1.4):
        self.line(x1, y1, x2, y2, stroke=stroke, sw=sw)
        ang = math.atan2(y2 - y1, x2 - x1)
        for da in (0.42, -0.42):
            self.line(x2, y2, x2 - 9 * math.cos(ang + da), y2 - 9 * math.sin(ang + da),
                      stroke=stroke, sw=sw)

    def marker(self, kind, cx, cy, r, fill, stroke="none", sw=1.0):
        if kind == "circle":
            self.circle(cx, cy, r, fill=fill, stroke=stroke, sw=sw)
        elif kind == "triangle":
            self.polygon([(cx, cy - r * 1.15), (cx - r * 1.1, cy + r * 0.85), (cx + r * 1.1, cy + r * 0.85)],
                         fill=fill, stroke=stroke, sw=sw)
        else:
            raise SystemExit("unknown marker %s" % kind)

    def save(self, name):
        if not os.path.isdir(OUT):
            os.makedirs(OUT)
        body = "\n".join(self.el)
        doc = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" '
               'viewBox="0 0 %d %d">\n<rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>\n%s\n</svg>\n'
               % (self.w, self.h, self.w, self.h, self.w, self.h, body))
        path = os.path.join(OUT, name)
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(doc)
        with open(path, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        return path, digest

# ---------------------------------------------------------------- figure 1

def fig1():
    s = SVG(980, 545)
    s.text(20, 28, "One operator, two geometries: radial cancellation versus Fisher isometry",
           size=15, weight="bold")

    def box(x, y, w, h, title):
        s.rect(x, y, w, h, fill="#fafaf8", stroke=INK, sw=1.1, rx=4)
        s.text(x + 12, y + 20, title, size=12, weight="bold")

    # Box A: RMSNorm resolvent
    ax, ay, aw, ah = 30, 50, 300, 260
    box(ax, ay, aw, ah, "Final RMSNorm readout")
    s.text(ax + 12, ay + 42, "R(x) = x/ρ(x),  ρ² = ε + ‖x‖²/d", size=10.5)
    s.text(ax + 12, ay + 62, "J_x = ρ⁻¹(I + xxᵀ/(dε))⁻¹", size=11, weight="bold")
    s.text(ax + 12, ay + 76, "rank-1 Woodbury–Tikhonov resolvent", size=9.5, fill=MUTED, style="italic")
    s.text(ax + 12, ay + 96, "spectrum  1/ρ (d−1 tang.) | ε/ρ³ (1 radial)", size=9.8)
    s.text(ax + 12, ay + 112, "ε→0: projector onto x⊥ on S^(d−1)", size=10)
    s.text(ax + 12, ay + 132, "radial KL × (ε/ρ²)² ≈ 3×10⁻¹⁶", size=10, weight="bold")
    # sphere glyph: radial arrow dies, tangential arrow survives
    cx, cy, r = ax + 150, ay + 200, 28
    s.circle(cx, cy, r, fill="none", stroke=INK, sw=1.0)
    s.circle(cx, cy, 2.2, fill=INK)
    s.arrow(cx, cy, cx + r, cy, stroke=C_GATE, sw=1.2)
    s.text(cx + r + 4, cy + 3, "radial → 0", size=9, fill=C_GATE)
    s.arrow(cx, cy, cx, cy - r, stroke=C_B, sw=1.6)
    s.text(cx, cy - r - 6, "tangential survives", size=9, fill=C_B, anchor="middle")

    # Box B: softmax Fisher / Hellinger
    bx, by, bw, bh = 355, 50, 300, 260
    box(bx, by, bw, bh, "Softmax–Fisher readout")
    s.text(bx + 12, by + 42, "p ∈ Δ^(V−1),  F_p = diag(p) − ppᵀ", size=10.5)
    s.text(bx + 12, by + 62, "F_p = diag(√p)(I−uuᵀ)diag(√p)", size=10.5)
    s.text(bx + 12, by + 76, "u = √p (exact congruence)", size=9.5, fill=MUTED, style="italic")
    s.text(bx + 12, by + 96, "Hellinger p↦√p: 4× isometry,", size=10)
    s.text(bx + 12, by + 112, "radius-2 sphere, curvature 1/4", size=10, weight="bold")
    s.text(bx + 12, by + 132, "Sylvester inertia (V−1, 0, 1)", size=10)
    s.text(bx + 12, by + 152, "does NOT cancel", size=11, weight="bold", fill=C_I)
    # Hellinger sphere glyph
    cx2, cy2, r2 = bx + 150, by + 205, 24
    s.circle(cx2, cy2, r2, fill="none", stroke=C_I, sw=1.2)
    s.circle(cx2, cy2, 2.2, fill=C_I)
    s.text(cx2, cy2 + r2 + 15, "radius 2, metric ×4", size=9, fill=C_I, anchor="middle")

    # Box C: surviving tangential metric
    cx3, cy3, cw, ch = 680, 50, 270, 260
    box(cx3, cy3, cw, ch, "Surviving tangential metric")
    s.text(cx3 + 12, cy3 + 42, "KL(p‖q) ≈ ½ eᵀJ_xᵀAᵀF_pAJ_x e", size=9.5)
    s.text(cx3 + 12, cy3 + 62, "input risk tr(ΔWᵀGΔWΣ_a)", size=10)
    s.text(cx3 + 12, cy3 + 78, "output metric: tangential", size=10)
    s.text(cx3 + 12, cy3 + 92, "Fisher–RMSNorm rows", size=10)
    s.text(cx3 + 12, cy3 + 116, "coupled clipping: TANG_KRON", size=10.5, weight="bold", fill=C_B)
    s.text(cx3 + 12, cy3 + 140, "diagonal input proxy reverses", size=9.5, fill=MUTED)
    s.text(cx3 + 12, cy3 + 154, "the true risk ranking", size=9.5, fill=MUTED)
    s.text(cx3 + 12, cy3 + 176, "per-block weight MSE", size=9.5, fill=MUTED)
    s.text(cx3 + 12, cy3 + 190, "does not track KL", size=9.5, fill=MUTED)

    # arrows into box C, routed below the boxes
    s.poly([(180, 310), (180, 326), (770, 326)], stroke=INK, sw=1.4)
    s.arrow(770, 326, 770, 312, stroke=INK, sw=1.4)
    s.text(475, 320, "radial cancels as ε→0", size=9.5, anchor="middle", fill=MUTED)
    s.poly([(505, 310), (505, 344), (880, 344)], stroke=INK, sw=1.4)
    s.arrow(880, 344, 880, 312, stroke=INK, sw=1.4)
    s.text(692, 338, "tangential survives (factor 4)", size=9.5, anchor="middle", fill=MUTED)

    # bottom band: verification note
    s.rect(30, 366, 920, 160, fill="#f4f4f2", stroke=GRID, sw=0.8, rx=4)
    s.text(44, 390, "Exact verification (zero-float rational arithmetic, 345 checks, byte-identical across three interpreter modes):", size=10.5, weight="bold")
    notes = [
        "Theorem 1 — resolvent identity, spectrum {1/ρ (d−1), ε/ρ³ (1)}, det J_x = ε/ρ^(d+2), ε→0 projector.",
        "Theorem 2 — Fisher congruence, inertia (V−1,0,1), Hellinger 4× isometry, curvature 1/4.",
        "Proposition 3 — 2^(−2b) exchange: improve iff S₁ > 4S₂; equal-sensitivity ratio 17/8; predicts all six",
        "measured Gate/Value allocation orderings (S_G < S_V < 4S_G on both checkpoints).",
        "Proposition 4 — two obstructions: diagonal-Σ_a proxy strictly reverses the true Kronecker risk ranking;",
        "per-block weight MSE does not explain the measured 4.87×/5.07× KL collapse.",
    ]
    for i, t in enumerate(notes):
        s.text(44, 412 + i * 17, t, size=9.8)
    return s.save("fig1_operator_bridge.svg")

# ---------------------------------------------------------------- figure 2

def fig2():
    s = SVG(980, 430)
    s.text(20, 28, "Radial errors are annihilated; the real 2-bit error is tangential",
           size=15, weight="bold")

    # Left panel: log-scale KL ratios
    lx, ly, lw, lh = 90, 60, 380, 280
    s.text(lx, ly - 14, "Matched-norm radial / tangential held-out KL ratio", size=11.5, weight="bold")
    s.rect(lx, ly, lw, lh, fill="none", stroke=INK, sw=1.0)
    lo, hi = -16.0, -1.0  # log10 range

    def gy(v):
        return ly + lh - (math.log10(v) - lo) / (hi - lo) * lh

    for e in (-16, -12, -8, -4, -1):
        yy = gy(10.0 ** e)
        s.line(lx, yy, lx + lw, yy, stroke=GRID, sw=0.7)
        s.line(lx - 4, yy, lx, yy, stroke=INK)
        sup = {16: "⁻¹⁶", 12: "⁻¹²", 8: "⁻⁸", 4: "⁻⁴", 1: "⁻¹"}[abs(e)]
        s.text(lx - 8, yy + 3.5, "10" + sup, size=9.5, anchor="end")
    # kill gate
    yg = gy(KILL_GATE)
    s.line(lx, yg, lx + lw, yg, stroke=C_GATE, sw=1.2, dash="5,3")
    s.text(lx + lw - 4, yg - 6, "kill gate 0.1", size=9.5, anchor="end", fill=C_GATE)
    # x categories
    xs = {"theory": lx + lw * 0.30, "measured": lx + lw * 0.72}
    for label, xx in (("theory (ε/ρ²)²", xs["theory"]), ("measured median", xs["measured"])):
        s.line(xx, ly + lh, xx, ly + lh + 4, stroke=INK)
        s.text(xx, ly + lh + 16, label, size=10, anchor="middle")
    s.text(lx + lw / 2, ly + lh + 34, "864 ratios per checkpoint (96 positions × 3 scales × 3 seeds)",
           size=9.5, anchor="middle", fill=MUTED)
    for m, col, kind, dx in (("B", C_B, "circle", -34), ("I", C_I, "triangle", 34)):
        d = H1[m]
        need(d["median"] > 0 and d["predicted"] > 0, "positive values for log plot")
        xt, xm = xs["theory"] + dx, xs["measured"] + dx
        s.marker(kind, xt, gy(d["predicted"]), 5.5 if kind == "circle" else 6.0, fill=col)
        s.marker(kind, xm, gy(d["median"]), 5.5 if kind == "circle" else 6.0, fill=col)
        s.text(xm, gy(d["median"]) + 16, "%.2e" % d["median_signed"], size=9,
               anchor="middle", fill=col)
        s.text(xt, gy(d["predicted"]) + 16, "%.2e" % d["predicted"], size=9,
               anchor="middle", fill=col)
    s.marker("circle", lx + 14, ly + 16, 5.5, fill=C_B)
    s.text(lx + 26, ly + 20, "B (Base)", size=10)
    s.marker("triangle", lx + 96, ly + 16, 6.0, fill=C_I)
    s.text(lx + 108, ly + 20, "I (Instruct)", size=10)
    s.text(lx + lw / 2, ly + lh + 52, "Instruct median is signed negative (−1.85e-14): float64 noise floor",
           size=9, anchor="middle", fill=MUTED, style="italic")

    # Right panel: tangential energy dominance at RTN
    rx, ry, rw = 560, 90, 310
    s.text(rx, ry - 24, "Energy of the actual 2-bit final down-projection error", size=11.5, weight="bold")
    s.text(rx, ry - 8, "at round-to-nearest (true scale)", size=10, fill=MUTED)
    for i, m in enumerate(("B", "I")):
        yy = ry + 30 + i * 90
        frac = RADIAL_FRACTION_RTN[m]
        need(0 < frac < 0.01, "radial fraction in expected range")
        tang = 1.0 - frac
        s.text(rx - 10, yy + 22, m, size=12, weight="bold", anchor="end")
        # tangential bar (full width) and radial sliver at true scale
        s.rect(rx, yy, rw * tang, 34, fill=C_B if m == "B" else C_I, stroke="none")
        s.rect(rx, yy, max(rw * frac, 1.0), 34, fill=C_GATE, stroke="none")
        s.rect(rx, yy, rw, 34, fill="none", stroke=INK, sw=1.0)
        s.text(rx + rw / 2, yy + 22, "%.2f%% tangential" % (100 * tang), size=12,
               anchor="middle", fill="#ffffff", weight="bold")
        s.text(rx + rw + 8, yy + 14, "radial %.4f" % frac, size=9.5, fill=C_GATE)
        s.text(rx + rw + 8, yy + 27, "(≈1 px sliver)", size=8.5, fill=MUTED)
    s.text(rx, ry + 230, "Held-out KL across the clipping sweep tracks the tangential", size=10)
    s.text(rx, ry + 246, "Fisher–RMSNorm risk (Pearson 0.998, both checkpoints);", size=10)
    s.text(rx, ry + 262, "total output ℓ² correlates at only 0.14 / 0.09.", size=10)
    return s.save("fig2_radial_vs_tangential.svg")

# ---------------------------------------------------------------- figure 3

def fig3():
    s = SVG(980, 500)
    s.text(20, 28, "Coupled tangential–Kronecker clipping wins on both checkpoints",
           size=15, weight="bold")

    # Left panel: held-out KL, horizontal grouped bars
    cats = ["RTN", "RAW", "ACT_DIAG", "KRON_SIGMA", "SHUF_0", "SHUF_1", "SHUF_2", "TANG_KRON"]
    labels = {"RTN": "RTN", "RAW": "RAW", "ACT_DIAG": "ACT_DIAG", "KRON_SIGMA": "KRON_SIGMA",
              "SHUF_0": "SHUFFLED null 0", "SHUF_1": "SHUFFLED null 1",
              "SHUF_2": "SHUFFLED null 2", "TANG_KRON": "TANG_KRON"}
    lx, ly, lw = 190, 60, 480
    row_h = 46
    lh = row_h * len(cats)
    vmax = 0.65

    def kx(v):
        return lx + v / vmax * lw

    s.text(lx, ly - 14, "Held-out 2-bit KL (nats, 766 prose positions)", size=11.5, weight="bold")
    for t in (0.0, 0.2, 0.4, 0.6):
        xx = kx(t)
        s.line(xx, ly, xx, ly + lh, stroke=GRID, sw=0.7)
        s.line(xx, ly + lh, xx, ly + lh + 4, stroke=INK)
        s.text(xx, ly + lh + 16, "%.1f" % t, size=9.5, anchor="middle")
    for i, c in enumerate(cats):
        yy = ly + i * row_h + 6
        is_null = c.startswith("SHUF")
        is_best = c == "TANG_KRON"
        s.text(lx - 8, yy + 20, labels[c], size=10,
               anchor="end", weight="bold" if is_best else "normal",
               fill=INK if not is_null else MUTED)
        for j, (m, col) in enumerate((("B", C_NULL_B if is_null else C_B),
                                      ("I", C_NULL_I if is_null else C_I))):
            v = KL[c][m]
            by = yy + j * 15
            bh = 12
            s.rect(lx, by, kx(v) - lx, bh, fill=col, stroke="none")
            s.text(kx(v) + 5, by + 10, "%.6f" % v, size=8.5,
                   fill=INK if is_best else MUTED, weight="bold" if is_best else "normal")
        if is_best:
            s.rect(lx - 2, yy - 2, lw + 4, row_h - 4, fill="none", stroke=C_B, sw=1.2, rx=3)
    s.text(lx + lw / 2, ly + lh + 34, "muted bars = shuffled-covariance nulls (same eigenvalues, destroyed alignment)",
           size=9, anchor="middle", fill=MUTED)
    s.marker("circle", lx + 10, ly + lh + 52, 5, fill=C_B)
    s.text(lx + 22, ly + lh + 56, "B (Base)", size=9.5)
    s.marker("triangle", lx + 90, ly + lh + 52, 5.5, fill=C_I)
    s.text(lx + 102, ly + lh + 56, "I (Instruct)", size=9.5)

    # Right panel: arithmetic recovery
    rx, ry, rw = 760, 60, 150
    acats = ["FP32", "RTN", "RAW", "ACT_DIAG", "KRON_SIGMA", "TANG_KRON"]
    s.text(rx, ry - 14, "Arithmetic recovery (of 142)", size=11.5, weight="bold")
    amin, amax = 110.0, 142.0
    alh = row_h * len(acats)

    def ax(v):
        return rx + (v - amin) / (amax - amin) * rw

    for t in (110, 120, 130, 140):
        xx = ax(t)
        s.line(xx, ry, xx, ry + alh, stroke=GRID, sw=0.7)
        s.line(xx, ry + alh, xx, ry + alh + 4, stroke=INK)
        s.text(xx, ry + alh + 16, str(t), size=9.5, anchor="middle")
    for i, c in enumerate(acats):
        yy = ry + i * row_h + 20
        s.text(rx - 8, yy + 4, c, size=9.5, anchor="end",
               weight="bold" if c == "TANG_KRON" else "normal")
        xb, xi = ax(ARITH[c]["B"]), ax(ARITH[c]["I"])
        s.line(xb, yy, xi, yy, stroke="#999999", sw=1.1)
        s.marker("circle", xb, yy, 4.5, fill=C_B)
        s.marker("triangle", xi, yy, 5.0, fill=C_I)
        lbl = "%d/%d" % (ARITH[c]["B"], ARITH[c]["I"])
        s.text(max(xb, xi) + 8, yy + 3.5, lbl, size=8.5, fill=MUTED)
    s.text(rx + rw / 2, ry + alh + 34, "TANG_KRON matches the FP32 counts", size=9,
           anchor="middle", fill=MUTED)
    s.text(rx + rw / 2, ry + alh + 48, "at 2 bits, zero custom loader", size=9,
           anchor="middle", fill=MUTED)
    return s.save("fig3_tang_kron_benchmark.svg")

# ---------------------------------------------------------------- main

def main():
    for fn in (fig1, fig2, fig3):
        path, digest = fn()
        print("%s  %s" % (digest, os.path.basename(path)))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
