"""
Months again, this time with NO 'spread out' rule.
The only thing the layout knows is a list of pairwise relations
"month i and month j are d steps apart". We vary how far those relations reach.

Layout = plain stress minimisation in 10-D from a random start:
    minimise  sum over known pairs (|x_i - x_j| - d_ij)^2
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import minimize

INK, MUTED, GRID, EDGE, BLUE = "#1a1a1a", "#6b6b6b", "#e6e6e6", "#b9b9b9", "#2a78d6"
MONTHS = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
n, DIM, SEEDS = 12, 10, 40
idx = np.arange(n)
HOP = np.abs(idx[:, None] - idx[None, :])
HOP = np.minimum(HOP, n - HOP)                 # ring distance in steps, 0..6
iu = np.triu_indices(n, 1)


def layout(W, D, seed):
    """W: which pairs are known (0/1). D: what distance they are told."""
    rng = np.random.default_rng(seed)
    w, d = W[iu], D[iu]
    keep = w > 0
    a, b, d = iu[0][keep], iu[1][keep], d[keep]

    def f(x):
        X = x.reshape(n, DIM)
        diff = X[a] - X[b]
        L = np.linalg.norm(diff, axis=1) + 1e-12
        r = L - d
        g = np.zeros_like(X)
        c = (2 * r / L)[:, None] * diff
        np.add.at(g, a, c)
        np.add.at(g, b, -c)
        return (r ** 2).sum(), g.ravel()

    res = minimize(f, rng.normal(size=n * DIM) * 2, jac=True, method="L-BFGS-B",
                   options=dict(maxiter=5000, ftol=1e-14, gtol=1e-10))
    return res.x.reshape(n, DIM)


def score(X):
    Xc = X - X.mean(0)
    U, S, _ = np.linalg.svd(Xc, full_matrices=False)
    Y = U[:, :2] * S[:2]
    share = (S[:2] ** 2).sum() / (S ** 2).sum()
    r = np.linalg.norm(Y, axis=1)
    th = np.arctan2(Y[:, 1], Y[:, 0])
    d = np.diff(np.r_[th, th[0]])
    step = np.arctan2(np.sin(d), np.cos(d))      # turn from each month to the next
    # a clean circle: flat (share~1), constant radius, 12 equal turns of 30 deg
    is_circle = (share > 0.95) and (r.std() / r.mean() < 0.05) and \
                (np.abs(np.abs(step) - 2 * np.pi / n).max() < 0.15) and \
                (abs(step.sum()) > 6)
    return Y, share, r.std() / r.mean(), is_circle


def run(W, D):
    out = [score(layout(W, D, s)) for s in range(SEEDS)]
    shares = np.array([o[1] for o in out])
    circ = np.mean([o[3] for o in out])
    return out, shares, circ


COARSE = np.select([HOP <= 1, HOP <= 3, HOP <= 6], [1.0, 2.5, 5.0]) * (HOP > 0)
rng0 = np.random.default_rng(1)
rand_mask = np.zeros((n, n))
pairs = np.c_[iu]
pick = rng0.choice(len(pairs), size=len(pairs) // 2, replace=False)
rand_mask[pairs[pick, 0], pairs[pick, 1]] = 1
rand_mask = np.maximum(rand_mask, rand_mask.T)
rand_mask[HOP == 1] = 1

CASES = [
    ("Neighbours only", "knows: 1 step apart", (HOP == 1) * 1.0, HOP),
    ("+ two steps apart", "knows: 1 and 2 steps", ((HOP >= 1) & (HOP <= 2)) * 1.0, HOP),
    ("+ three steps apart", "knows: 1 to 3 steps", ((HOP >= 1) & (HOP <= 3)) * 1.0, HOP),
    ("All pairs", "knows: every distance, 1 to 6 steps", (HOP >= 1) * 1.0, HOP),
    ("Neighbours + 'opposite month is far'", "knows: 1 step, and Jan–Jul style pairs",
     ((HOP == 1) | (HOP == 6)) * 1.0, np.where(HOP == 6, 4.0, HOP)),
    ("All pairs, coarse labels only", "near / medium / far instead of step counts",
     (HOP >= 1) * 1.0, COARSE),
    ("Neighbours + a random half of the rest", "33 of 66 pairs known",
     rand_mask, HOP),
]

fig, axs = plt.subplots(2, 4, figsize=(15, 8.2))
summary = []
for ax, (title, sub, W, D) in zip(axs.ravel(), CASES):
    out, shares, circ = run(W, D)
    # show the run with the median PC1+2 share: the typical outcome
    k = int(np.argsort(shares)[len(shares) // 2])
    Y = out[k][0]
    for i in range(n):
        j = (i + 1) % n
        ax.plot(Y[[i, j], 0], Y[[i, j], 1], color=EDGE, lw=1, zorder=1)
    ax.scatter(Y[:, 0], Y[:, 1], s=46, c=BLUE, edgecolor="white", linewidth=1.2, zorder=2)
    c = Y.mean(0)
    for p, t in zip(Y, MONTHS):
        v = (p - c) / (np.linalg.norm(p - c) + 1e-9)
        ax.annotate(t, p, xytext=9 * v, textcoords="offset points", ha="center",
                    va="center", fontsize=8, color=INK)
    ax.margins(0.2)
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_color(GRID)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_title(title, fontsize=10.5, color=INK, loc="left", pad=28)
    ax.text(0, 1.075, sub, transform=ax.transAxes, fontsize=8.5, color=MUTED, va="bottom")
    ax.text(0, 1.02, f"PC1+2 hold {100*np.median(shares):.0f}% · even circle in "
            f"{int(round(circ*SEEDS))}/{SEEDS} random starts", transform=ax.transAxes,
            fontsize=8.5, color=MUTED, va="bottom")
    summary.append((title, int(W[iu].sum()), np.median(shares), shares.min(), circ, np.median([o[2] for o in out]), np.max([o[2] for o in out])))

ax = axs[1, 3]
ks = range(1, 7)
med, lo, hi, cc = [], [], [], []
for k in ks:
    _, sh, ci = run(((HOP >= 1) & (HOP <= k)) * 1.0, HOP)
    med.append(np.median(sh)); lo.append(sh.min()); hi.append(sh.max()); cc.append(ci)
ax.fill_between(ks, 100 * np.array(lo), 100 * np.array(hi), color=BLUE, alpha=0.15, lw=0)
ax.plot(ks, 100 * np.array(med), color=BLUE, lw=2, marker="o", ms=6,
        markeredgecolor="white")
ax.set_ylim(0, 105); ax.set_xticks(list(ks))
ax.set_xlabel("relations known out to this many steps", fontsize=9, color=MUTED)
ax.tick_params(colors=MUTED, labelsize=8.5, length=0)
ax.grid(axis="y", color=GRID, lw=0.8); ax.set_axisbelow(True)
for s in ax.spines.values():
    s.set_visible(False)
ax.set_title("How far do the relations need to reach?", fontsize=10.5, color=INK,
             loc="left", pad=28)
ax.text(0, 1.075, "% of variance in PC1+2", transform=ax.transAxes, fontsize=8.5,
        color=MUTED, va="bottom")
ax.text(0, 1.02, f"line = median, band = range over {SEEDS} random starts",
        transform=ax.transAxes, fontsize=8.5, color=MUTED, va="bottom")

fig.subplots_adjust(left=0.015, right=0.985, top=0.9, bottom=0.07, wspace=0.1, hspace=0.42)
fig.savefig("figures/fig3_far_relations.png", dpi=170, facecolor="white")

for s in summary:
    print(f"{s[0]:42s} pairs={s[1]:2d}  PC1+2 median={s[2]:.3f} min={s[3]:.3f}  circle rate={s[4]:.2f}  radius CV median={s[5]:.4f} max={s[6]:.4f}")
print("reach sweep  median:", np.round(med, 3), " min:", np.round(lo, 3), " circle rate:", cc)

# exact linear-algebra check for the all-pairs case (classical MDS on step counts)
J = np.eye(n) - 1 / n
ev = np.sort(np.linalg.eigvalsh(-0.5 * J @ (HOP ** 2) @ J))[::-1]
print("classical MDS eigenvalues:", np.round(ev, 3))
print("PC1+2 share of positive spectrum: %.3f" % (ev[:2].sum() / ev[ev > 0].sum()))
