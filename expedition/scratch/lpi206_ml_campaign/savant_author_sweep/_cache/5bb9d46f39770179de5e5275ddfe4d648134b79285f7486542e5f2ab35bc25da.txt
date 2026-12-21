"""
Dump the raw relational graphs exactly as the layouts receive them (richest level:
distance word + direction word), and render a few rows of each as a picture.
The label arrays are rebuilt with the same code paths the fits use.
"""
import csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from relational_geometry import state_graph
from coarse_relations import coarsen

WORD = ["near", "medium", "far"]
COMPASS = ["east", "north-east", "north", "north-west", "west", "south-west", "south", "south-east"]

# ---- months: every ordered pair carries both a 'later' and a 'before' phrase
MON = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
n = 12
w = lambda f: 0 if f <= 1 else (1 if f <= 3 else 2)
months = [(MON[i], f"{WORD[w((j - i) % n)]} later", f"{WORD[w((i - j) % n)]} before", MON[j])
          for i in range(n) for j in range(n) if i != j]

# ---- years: near / medium / far + before / after
yrs = np.arange(1700, 2001, 5)
STEP = np.abs(np.subtract.outer(np.arange(len(yrs)), np.arange(len(yrs)))).astype(float)
ybins, yvals = coarsen(STEP, [3.5, 12.5])
years = [(str(yrs[i]), f"{WORD[ybins[i, j]]} {'after' if j > i else 'before'}", str(yrs[j]))
         for i in range(len(yrs)) for j in range(len(yrs)) if i != j]

# ---- states: near / medium / far + 8-way compass word
names, A, true = state_graph()
Dkm = np.linalg.norm(true[:, None] - true[None], axis=2) * 111.0
sbins, svals = coarsen(Dkm, [700, 1800])
dx = true[None, :, 0] - true[:, None, 0]; dy = true[None, :, 1] - true[:, None, 1]
sector = np.round(np.arctan2(dy, dx) / (np.pi / 4)).astype(int) % 8
states = [(names[i], f"{WORD[sbins[i, j]]} {COMPASS[sector[i, j]]}", names[j])
          for i in range(48) for j in range(48) if i != j]

for fn, head, rows in [("data/raw_graph_months.csv", ["from", "relation_1", "relation_2", "to"], months),
                       ("data/raw_graph_years.csv", ["from", "relation", "to"], years),
                       ("data/raw_graph_states.csv", ["from", "relation", "to"], states)]:
    with open(fn, "w", newline="") as f:
        csv.writer(f).writerows([head] + rows)
    print(fn, len(rows), "rows,", len({r[1:-1] for r in rows}), "distinct relation labels")
print("lengths the three distance words stand for | months: 1, 2.5, 5 steps | years:",
      np.round(yvals * 5, 0), "years | states:", np.round(svals, 0), "km")

# ---------------------------------------------------------------- picture
FULL = dict(NY="New York", ME="Maine", CA="California", TX="Texas", FL="Florida", WA="Washington",
            OR="Oregon", IL="Illinois", CO="Colorado", GA="Georgia", MN="Minnesota", LA="Louisiana")
pick_m = [("Jan", "Feb"), ("Jan", "Mar"), ("Jan", "Jul"), ("Jan", "Nov"), ("Jan", "Dec"),
          ("Jul", "Jun"), ("Oct", "Feb"), ("Dec", "Jan")]
pick_y = [("1700", "1705"), ("1700", "1715"), ("1700", "1720"), ("1700", "1760"), ("1700", "1765"),
          ("1700", "2000"), ("2000", "1700"), ("1900", "1895")]
pick_s = [("NY", "ME"), ("ME", "NY"), ("NY", "CA"), ("TX", "FL"), ("WA", "OR"), ("MN", "LA"),
          ("CO", "GA"), ("FL", "WA")]
dm = {(r[0], r[3]): f"{r[1]}  +  {r[2]}" for r in months}
dy_ = {(r[0], r[2]): r[1] for r in years}
ds = {(r[0], r[2]): r[1] for r in states}
cards = [
    ("Calendar months", f"12 months · {len(months)} ordered pairs · 6 relation words",
     [(a, dm[a, b], b) for a, b in pick_m]),
    ("Historical years", f"61 years · {len(years):,} ordered pairs · 6 relation words",
     [(a, dy_[a, b], b) for a, b in pick_y]),
    ("US states", f"48 states · {len(states):,} ordered pairs · 24 relation words",
     [(FULL[a], ds[a, b], FULL[b]) for a, b in pick_s]),
]
for c in cards:
    print(c[0]); [print("   ", r) for r in c[2]]

INK, MUTED, RULE, REL = "#1a1a1a", "#6b6b6b", "#e3e3e3", "#1f7a6d"
fig = plt.figure(figsize=(16, 7.0), facecolor="white")
fig.text(0.03, 0.925, "The raw input: a list of relations in words", fontsize=23, weight="bold", color=INK)
fig.text(0.03, 0.872, "This is everything the layout is given. No coordinates, no miles, no angles, no positions on a line or a circle.",
         fontsize=14, color=MUTED)
xs = [0.03, 0.365, 0.665]
widths = [0.31, 0.275, 0.305]
cols = [(0.0, 0.15, 0.86), (0.0, 0.22, 0.78), (0.0, 0.33, 0.73)]
for x0, wd, (title, sub, rows), (c1, c2, c3) in zip(xs, widths, cards, cols):
    fig.text(x0, 0.775, title, fontsize=17, weight="bold", color=INK)
    fig.text(x0, 0.733, sub, fontsize=11.5, color=MUTED)
    y = 0.685
    fig.add_artist(plt.Line2D([x0, x0 + wd], [y, y], color=RULE, lw=1))
    for k, t in zip((c1, c2, c3), ("from", "relation", "to")):
        fig.text(x0 + k * wd, y - 0.033, t, fontsize=10, color=MUTED, family="DejaVu Sans Mono")
    y -= 0.05
    for a, r, b in rows:
        fig.add_artist(plt.Line2D([x0, x0 + wd], [y, y], color=RULE, lw=1))
        yy = y - 0.039
        fig.text(x0 + c1 * wd, yy, a, fontsize=13, color=INK, family="DejaVu Sans Mono")
        fig.text(x0 + c2 * wd, yy, r, fontsize=13, color=REL, family="DejaVu Sans Mono", weight="bold")
        fig.text(x0 + c3 * wd, yy, b, fontsize=13, color=INK, family="DejaVu Sans Mono")
        y -= 0.058
    fig.add_artist(plt.Line2D([x0, x0 + wd], [y, y], color=RULE, lw=1))
    fig.text(x0, y - 0.035, "…", fontsize=12, color=MUTED)
fig.text(0.03, 0.062, "Every relation word is an opaque token: the layout is not told that north is opposite south, that 'before' undoes 'later', "
         "or that labels such as '1850' are numbers.", fontsize=11.5, color=MUTED)
fig.text(0.03, 0.028, "The only numbers anywhere: each distance word stands for one typical length (three numbers per concept: near, medium, far).",
         fontsize=11.5, color=MUTED)
fig.savefig("figures/fig7_raw_graph.png", dpi=170, facecolor="white")
