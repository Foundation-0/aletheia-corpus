"""
One panel, three concepts, same progression of knowledge left to right:
  neighbours only -> + two steps apart -> all pairs, near/medium/far -> + direction word
No 'spread out' rule anywhere. Start = random positions in 10-D.
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.spatial import procrustes
from relational_geometry import state_graph, chain, ring
from coarse_relations import stress_layout, phrase_layout, pcs, coarsen

INK, MUTED, GRID, EDGE = "#1a1a1a", "#6b6b6b", "#e6e6e6", "#bdbdbd"
CM = plt.cm.viridis
COLS = ["Neighbours only", "+ two steps apart", "All pairs: near / medium / far",
        "Near / medium / far + direction word"]


def draw(ax, Y, A, labels, colors, ms, fs, metric, title):
    ii, jj = np.where(np.triu(A))
    for a, b in zip(ii, jj):
        ax.plot(Y[[a, b], 0], Y[[a, b], 1], color=EDGE, lw=0.7, zorder=1)
    ax.scatter(Y[:, 0], Y[:, 1], s=ms, c=colors, edgecolor="#3a3a3a", linewidth=0.4, zorder=2)
    c = Y.mean(0)
    flat = np.ptp(Y[:, 1]) < 0.05 * np.ptp(Y[:, 0])     # a straight line: label above it
    for p, t in zip(Y, labels):
        if t:
            v = (p - c) / (np.linalg.norm(p - c) + 1e-9)
            if flat:
                v = np.array([0.0, 1.0])
            ax.annotate(t, p, xytext=(3 + 1.05 * fs) * v, textcoords="offset points", ha="center",
                        va="center", fontsize=fs, color=INK)
    ax.margins(0.17)
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_color(GRID)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_title(title, fontsize=13, color=INK, loc="left", pad=7)
    ax.set_xlabel(metric, fontsize=11, color=MUTED, labelpad=7, loc="left", linespacing=1.35)


def median_run(runs, key):
    k = [key(X) for X in runs]
    return runs[int(np.argsort(k)[len(k) // 2])]


fig, axs = plt.subplots(3, 4, figsize=(16, 15.2))
log = {}

# ================================================================ MONTHS
names = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
n = 12
idx = np.arange(n)
fwd = (idx[None, :] - idx[:, None]) % n
HOP = np.minimum(fwd, n - fwd).astype(float)
A = ring(n)
col = CM(np.linspace(0, 0.97, n))
COARSE = np.select([HOP <= 1, HOP <= 3, HOP <= 6], [1.0, 2.5, 5.0]) * (HOP > 0)


def even_circle(X):
    Y, v, _ = pcs(X)
    Y = Y[:, :2]
    r = np.linalg.norm(Y, axis=1)
    th = np.arctan2(Y[:, 1], Y[:, 0])
    d = np.diff(np.r_[th, th[0]])
    step = np.arctan2(np.sin(d), np.cos(d))
    return bool(v[:2].sum() > 0.95 and r.std() / r.mean() < 0.05
                and np.abs(np.abs(step) - 2 * np.pi / n).max() < 0.15 and abs(step.sum()) > 6)


def jan_on_top(X):
    Y = pcs(X)[0][:, :2]
    th = np.pi / 2 - np.arctan2(Y[0, 1], Y[0, 0])
    Y = Y @ np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]).T
    if Y[1, 0] < 0:
        Y[:, 0] *= -1
    return Y


S = 20
for c, (W, D) in enumerate([((HOP == 1) * 1.0, HOP), (((HOP >= 1) & (HOP <= 2)) * 1.0, HOP),
                            ((HOP > 0) * 1.0, COARSE)]):
    runs = [stress_layout(W, D, sd) for sd in range(S)]
    ok = sum(even_circle(X) for X in runs)
    X = median_run(runs, lambda X: pcs(X)[1][:2].sum())
    draw(axs[0, c], jan_on_top(X), A, names, col, 70, 11,
         f"even circle in {ok} of {S} random starts\n ", COLS[c])
    log[f"months {c}"] = ok
# direction on a ring: every ordered pair carries BOTH words (Mar is 'medium later'
# than Jan and also 'far before' Jan), and each phrase is a free linear map, not a shift.
import months_direction as md
fits = [md.fit(sd) for sd in range(S)]
desc = [md.describe(X, Ms) for X, Ms in fits]
ok = sum(d["even"] for d in desc)
X, Ms = fits[0]; d0 = desc[0]
P = X @ d0["Vt"][:2].T                       # months in the layout plane
Tg = (X @ Ms[0].T) @ d0["Vt"][:2].T          # where 'near later' sends each month
th = np.pi / 2 - np.arctan2(P[0, 1], P[0, 0])
Q = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]).T
P, Tg = P @ Q, Tg @ Q
if P[1, 0] < 0:
    P[:, 0] *= -1; Tg[:, 0] *= -1
turn = [np.median([d["turns"][p][0] for d in desc]) for p in range(6)]
log["months dir"] = (ok, np.round(turn, 1), float(np.abs(Tg - np.roll(P, -1, 0)).max()))
ax = axs[0, 3]
draw(ax, P, np.zeros((n, n)), names, col, 70, 11,
     f"even circle in {ok} of {S} random starts\narrow = 'near later' applied to each month",
     COLS[3])
for i in range(n):
    ax.annotate("", xy=Tg[i], xytext=P[i], zorder=1,
                arrowprops=dict(arrowstyle="-|>", color="#8a8a8a", lw=1.0,
                                shrinkA=6, shrinkB=6, mutation_scale=11))
ax.text(0, 0, "each phrase is\nlearned as a turn\n\n"
        f"near later   {turn[0]:+.0f}°\nnear before  {turn[3]:+.0f}°\n"
        f"medium later   {turn[1]:+.0f}°\nmedium before  {turn[4]:+.0f}°",
        ha="center", va="center", fontsize=10.5, color=MUTED, linespacing=1.4)

# ================================================================ YEARS
yrs = np.arange(1700, 2001, 5)
n = len(yrs)
A = chain(n)
STEP = np.abs(np.subtract.outer(np.arange(n), np.arange(n))).astype(float)
lab = [str(y) if y % 100 == 0 else None for y in yrs]
col = CM(np.linspace(0, 0.97, n))
bins, vals = coarsen(STEP, [3.5, 12.5])
COARSE = vals[bins] * (STEP > 0)


def left_to_right(X):
    Y = pcs(X)[0][:, :2].copy()
    if Y[0, 0] > Y[-1, 0]:
        Y[:, 0] *= -1
    return Y


def ymetric(runs):
    p1 = np.median([pcs(X)[1][0] for X in runs])
    rho = np.median([abs(np.corrcoef(pcs(X)[0][:, 0], yrs)[0, 1]) for X in runs])
    return f"PC1 holds {100*p1:.0f}%\nPC1 vs true year |r| = {rho:.2f}", (p1, rho)


S = 10
for c, (W, D) in enumerate([((STEP == 1) * 1.0, STEP), (((STEP >= 1) & (STEP <= 2)) * 1.0, STEP),
                            ((STEP > 0) * 1.0, COARSE)]):
    runs = [stress_layout(W, D, sd) for sd in range(S)]
    m, raw = ymetric(runs)
    X = median_run(runs, lambda X: pcs(X)[1][0])
    draw(axs[1, c], left_to_right(X), A, lab, col, 26, 11, m, COLS[c])
    log[f"years {c}"] = raw
sign = np.sign(np.subtract.outer(np.arange(n), np.arange(n))).T
LAB = np.where(STEP > 0, bins * 2 + (sign > 0), -1).astype(int)
runs = [phrase_layout(LAB, np.repeat(vals, 2), sd)[0] for sd in range(S)]
m, raw = ymetric(runs)
Y = left_to_right(runs[0])
draw(axs[1, 3], Y, A, lab, col, 26, 11, m.replace("\n", " · order fully correct\n")
     if (np.diff(Y[:, 0]) > 0).all() else m, COLS[3])
log["years 3"] = raw

# ================================================================ STATES
names, A, true = state_graph()
n = len(names)
lon = (true[:, 0] - true[:, 0].min()) / np.ptp(true[:, 0])
col = CM(0.97 * lon)
H = np.where(A > 0, 1.0, np.inf); np.fill_diagonal(H, 0)
for k in range(n):
    H = np.minimum(H, H[:, [k]] + H[[k], :])
Dkm = np.linalg.norm(true[:, None] - true[None], axis=2) * 111.0
bins, vals = coarsen(Dkm, [700, 1800])
COARSE = vals[bins] * (Dkm > 0)
off = ~np.eye(n, dtype=bool)


def aligned(X):
    _, Z, d = procrustes(true, pcs(X)[0][:, :2])
    return Z, 1 - d


S = 10
for c, (W, D) in enumerate([(A, H), (((H >= 1) & (H <= 2)) * 1.0, H), (off * 1.0, COARSE)]):
    runs = [stress_layout(W, D, sd) for sd in range(S)]
    r2 = np.median([aligned(X)[1] for X in runs])
    p12 = np.median([pcs(X)[1][:2].sum() for X in runs])
    X = median_run(runs, lambda X: aligned(X)[1])
    draw(axs[2, c], aligned(X)[0], A, names, col, 34, 7.6,
         f"PC1+2 hold {100*p12:.0f}%\nR² = {r2:.2f} vs real map, after rotation/mirror", COLS[c])
    log[f"states {c}"] = (p12, r2)
dx = true[None, :, 0] - true[:, None, 0]; dy = true[None, :, 1] - true[:, None, 1]
sector = np.round(np.arctan2(dy, dx) / (np.pi / 4)).astype(int) % 8
LAB = np.where(off, bins * 8 + sector, -1)
used = np.unique(LAB[off])
res = []
for sd in range(S):
    X, R, _ = phrase_layout(LAB, np.repeat(vals, 8), sd)
    Yp, v, Vt = pcs(X)
    Y2, R2 = Yp[:, :2], R @ Vt[:2].T
    th = np.pi / 4 * (used % 8)
    T = np.c_[np.cos(th), np.sin(th)] * np.linalg.norm(R2[used], axis=1)[:, None]
    U, _, Wt = np.linalg.svd(R2[used].T @ T)     # turn the page so arrows match a compass
    Y2 = Y2 @ (U @ Wt)
    Tc = true - true.mean(0); Yc = Y2 - Y2.mean(0)
    sc = (Tc * Yc).sum() / (Yc ** 2).sum()
    res.append((Y2, v[:2].sum(), 1 - ((Tc - sc * Yc) ** 2).sum() / (Tc ** 2).sum()))
r2 = np.median([r[2] for r in res]); p12 = np.median([r[1] for r in res])
draw(axs[2, 3], res[0][0], A, names, col, 34, 7.6,
     f"PC1+2 hold {100*p12:.0f}%\nR² = {r2:.2f} vs real map, no fitted rotation", COLS[3])
log["states 3"] = (p12, r2)

# ---------------------------------------------------------------- row headers
fig.subplots_adjust(left=0.012, right=0.988, top=0.925, bottom=0.045, wspace=0.07, hspace=0.52)
heads = [
    ("Calendar months", "neighbour = next month · near / medium / far = 1 / 2–3 / 4–6 months apart · direction = every pair gets both words: Mar is 'medium later' and 'far before' Jan"),
    ("Historical years", "neighbour = 5 years apart · near / medium / far = ≤15 / ≤60 / more years apart · direction = before / after"),
    ("US states", "neighbour = shares a border · near / medium / far = <700 / <1800 / more km apart · direction = 8-way compass word"),
]
for r, (h, d) in enumerate(heads):
    y = axs[r, 0].get_position().y1 + 0.027
    fig.text(0.012, y + 0.021, h, fontsize=17, weight="bold", color=INK)
    fig.text(0.012, y, d, fontsize=12, color=MUTED)
fig.savefig("figures/fig6_progress_panel.png", dpi=170, facecolor="white")
for k, v in log.items():
    print(k, v)
