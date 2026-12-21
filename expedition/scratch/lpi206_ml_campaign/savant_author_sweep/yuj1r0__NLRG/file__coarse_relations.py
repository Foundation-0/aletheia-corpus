"""
Years and US states from coarse pairwise relations, no 'spread out' rule.

Two kinds of knowledge:
  * coarse distance only : each pair is told one word: near / medium / far.
        layout = stress minimisation in 10-D from a random start.
  * coarse distance + direction : each pair is told e.g. "far, south-west"
        (states) or "medium, after" (years). Every such phrase is an OPAQUE
        token with its own free 10-D vector; the layout is NOT told that north
        is opposite south, that north-east lies between north and east, or
        that directions live in a plane. It only knows how long near/medium/far
        are. Fit:  x_j - x_i  ~  r[phrase(i,j)]   (alternating least squares).
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import minimize
from scipy.spatial import procrustes
from relational_geometry import state_graph, chain

INK, MUTED, GRID, EDGE, BLUE = "#1a1a1a", "#6b6b6b", "#e6e6e6", "#b9b9b9", "#2a78d6"
SEQ = plt.cm.viridis
DIM, SEEDS = 10, 20
WORDS = ["near", "medium", "far"]
COMPASS = ["E", "NE", "N", "NW", "W", "SW", "S", "SE"]


# ------------------------------------------------------------ fitting
def stress_layout(W, D, seed):
    n = len(W)
    iu = np.triu_indices(n, 1)
    keep = W[iu] > 0
    a, b, d = iu[0][keep], iu[1][keep], D[iu][keep]
    rng = np.random.default_rng(seed)

    def f(x):
        X = x.reshape(n, DIM)
        diff = X[a] - X[b]
        L = np.linalg.norm(diff, axis=1) + 1e-12
        r = L - d
        g = np.zeros_like(X)
        c = (2 * r / L)[:, None] * diff
        np.add.at(g, a, c); np.add.at(g, b, -c)
        return (r ** 2).sum(), g.ravel()

    x0 = rng.normal(size=n * DIM) * d.mean() / np.sqrt(DIM)
    res = minimize(f, x0, jac=True, method="L-BFGS-B",
                   options=dict(maxiter=20000, maxfun=40000, ftol=1e-15, gtol=1e-9))
    return res.x.reshape(n, DIM)


def phrase_layout(LAB, MAG, seed, iters=400):
    """LAB[i,j] = phrase id for the step from i to j (-1 on the diagonal).
    MAG[p] = length that phrase p's distance word stands for.
    Returns node positions X (n x DIM) and phrase vectors R (P x DIM)."""
    n, P = len(LAB), len(MAG)
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(n, DIM))
    ii, jj = np.where(LAB >= 0)
    lab = LAB[ii, jj]
    cnt = np.bincount(lab, minlength=P)[:, None].clip(1)
    for _ in range(iters):
        R = np.zeros((P, DIM))
        np.add.at(R, lab, X[jj] - X[ii])
        R /= cnt
        R *= (MAG / (np.linalg.norm(R, axis=1) + 1e-12))[:, None]
        Xn = np.zeros_like(X)
        np.add.at(Xn, jj, R[lab])       # everything pointing at j
        np.add.at(Xn, ii, -R[lab])      # everything pointing away from i
        X = Xn / (2 * n)
    resid = ((X[jj] - X[ii] - R[lab]) ** 2).sum() / ((X[jj] - X[ii]) ** 2).sum()
    return X, R, resid


def pcs(X):
    Xc = X - X.mean(0)
    U, S, Vt = np.linalg.svd(Xc, full_matrices=False)
    return U * S, S ** 2 / (S ** 2).sum(), Vt


def coarsen(D, edges):
    """Replace each distance by the typical distance of its near/medium/far bin."""
    b = np.digitize(D, edges)
    off = ~np.eye(len(D), dtype=bool)
    vals = np.array([D[off & (b == k)].mean() for k in range(len(edges) + 1)])
    return b, vals


def panel(ax, Y, A, labels, colors, title, subs, ms=30, fs=6.5, lw=0.7):
    ii, jj = np.where(np.triu(A))
    for a, b in zip(ii, jj):
        ax.plot(Y[[a, b], 0], Y[[a, b], 1], color=EDGE, lw=lw, zorder=1)
    ax.scatter(Y[:, 0], Y[:, 1], s=ms, c=colors, edgecolor="#3a3a3a", linewidth=0.4, zorder=2)
    c = Y.mean(0)
    for p, t in zip(Y, labels):
        if t:
            v = (p - c) / (np.linalg.norm(p - c) + 1e-9)
            ax.annotate(t, p, xytext=8 * v, textcoords="offset points", ha="center",
                        va="center", fontsize=fs, color=INK)
    ax.margins(0.16)
    frame(ax, title, subs)
    ax.set_aspect("equal", adjustable="datalim")


def frame(ax, title, subs):
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_color(GRID)
    ax.set_title(title, fontsize=10.5, color=INK, loc="left", pad=8 + 13 * len(subs))
    for k, s in enumerate(reversed(subs)):
        ax.text(0, 1.015 + 0.052 * k * ax._sub_scale, s, transform=ax.transAxes,
                fontsize=8.5, color=MUTED, va="bottom")


# ============================================================ YEARS
def years():
    yrs = np.arange(1700, 2001, 5)
    n = len(yrs)
    A = chain(n)
    STEP = np.abs(np.subtract.outer(np.arange(n), np.arange(n))).astype(float)
    lab = [str(y) if y % 100 == 0 else None for y in yrs]
    col = SEQ(np.linspace(0, 0.97, n))
    bins, vals = coarsen(STEP, [3.5, 12.5])       # near <=15y, medium <=60y, far beyond
    COARSE = vals[bins] * (STEP > 0)

    def summarise(runs):
        sh = np.array([pcs(X)[1] for X in runs])
        rho = [abs(np.corrcoef(pcs(X)[0][:, 0], yrs)[0, 1]) for X in runs]
        return np.median(sh[:, 0]), np.median(sh[:, :2].sum(1)), np.median(rho)

    out = {}
    fig, axs = plt.subplots(2, 3, figsize=(15, 9.6))
    for ax in axs.ravel():
        ax._sub_scale = 0.78
    bins6, vals6 = coarsen(STEP, [1.5, 3.5, 7.5, 15.5, 30.5])
    COARSE6 = vals6[bins6] * (STEP > 0)
    cases = [
        (axs[0, 0], "Neighbours only", "knows: 5 years apart", (STEP == 1) * 1.0, STEP),
        (axs[0, 1], "+ two steps apart", "knows: 5 and 10 years apart",
         ((STEP >= 1) & (STEP <= 2)) * 1.0, STEP),
        (axs[1, 0], "All pairs, near / medium / far",
         "near ≤15 y, medium ≤60 y, far = anything beyond", (STEP > 0) * 1.0, COARSE),
        (axs[1, 1], "All pairs, six distance words",
         "finer scale; the last word still means 'anything beyond 150 y'",
         (STEP > 0) * 1.0, COARSE6),
    ]
    for ax, t, s, W, D in cases:
        runs = [stress_layout(W, D, sd) for sd in range(SEEDS)]
        p1, p12, rho = summarise(runs)
        sh1 = [pcs(X)[1][0] for X in runs]
        X = runs[int(np.argsort(sh1)[len(sh1) // 2])]
        Y, v, _ = pcs(X)
        panel(ax, Y[:, :2], A, lab, col, t,
              [s, f"PC1 holds {100*p1:.0f}%, PC1+2 {100*p12:.0f}% · PC1 vs true year |r| = {rho:.2f}"],
              ms=14, fs=8)
        out[t] = (p1, p12, rho, v[:4])

    # how far must exact relations reach before the chain straightens?
    reach = [1, 2, 3, 5, 10, 20, 60]
    med, lo, hi = [], [], []
    for k in reach:
        sh = [pcs(stress_layout(((STEP >= 1) & (STEP <= k)) * 1.0, STEP, sd))[1][0]
              for sd in range(10)]
        med.append(np.median(sh)); lo.append(min(sh)); hi.append(max(sh))
    out["reach"] = dict(zip(reach, np.round(med, 3)))
    ax = axs[0, 2]
    xs = range(len(reach))
    ax.fill_between(xs, 100 * np.array(lo), 100 * np.array(hi), color=BLUE, alpha=0.15, lw=0)
    ax.plot(xs, 100 * np.array(med), color=BLUE, lw=2, marker="o", ms=6, markeredgecolor="white")
    ax.set_ylim(0, 105); ax.set_xticks(list(xs))
    ax.set_xticklabels([f"{5*k} y" for k in reach])
    ax.set_xlabel("exact relations known out to this many years apart", fontsize=9, color=MUTED)
    ax.tick_params(colors=MUTED, labelsize=8.5, length=0)
    ax.grid(axis="y", color=GRID, lw=0.8); ax.set_axisbelow(True)
    for sp in ax.spines.values():
        sp.set_visible(False)
    ax.set_title("How far do the relations need to reach?", fontsize=10.5, color=INK,
                 loc="left", pad=34)
    ax.text(0, 1.056, "% of variance in PC1 (100% = a straight time line)",
            transform=ax.transAxes, fontsize=8.5, color=MUTED, va="bottom")
    ax.text(0, 1.015, "line = median, band = range over 10 random starts",
            transform=ax.transAxes, fontsize=8.5, color=MUTED, va="bottom")

    # coarse distance + before/after, six opaque phrases
    sign = np.sign(np.subtract.outer(np.arange(n), np.arange(n))).T   # +1 if j after i
    LAB = np.where(STEP > 0, bins * 2 + (sign > 0), -1).astype(int)
    MAG = np.repeat(vals, 2)
    runs = [phrase_layout(LAB, MAG, sd) for sd in range(SEEDS)]
    p1, p12, rho = summarise([r[0] for r in runs])
    X, R, resid = runs[0]
    Y, v, Vt = pcs(X)
    Rp = R @ Vt[:2].T
    if Rp[1::2, 0].sum() < 0:           # drawing convention: "after" points right
        Y[:, 0] *= -1; Rp[:, 0] *= -1
    cosba = [float(R[2*k] @ R[2*k+1] / np.linalg.norm(R[2*k]) / np.linalg.norm(R[2*k+1]))
             for k in range(3)]
    panel(axs[1, 2], Y[:, :2], A, lab, col, "All pairs, near / medium / far + before / after",
          ["six opaque phrases such as 'far, after'",
           f"PC1 holds {100*p1:.0f}% · PC1 vs true year |r| = {rho:.3f}"], ms=14, fs=8)
    out["dir"] = dict(p1=p1, rho=rho, resid=resid, cos_before_after=np.round(cosba, 3),
                      order_ok=bool((np.diff(Y[:, 0]) > 0).all()))
    fig.subplots_adjust(left=0.012, right=0.988, top=0.92, bottom=0.03, wspace=0.07, hspace=0.3)
    fig.savefig("figures/fig4_years_coarse.png", dpi=170, facecolor="white")
    return out


# ============================================================ STATES
def states():
    names, A, true = state_graph()
    n = len(names)
    lon = (true[:, 0] - true[:, 0].min()) / np.ptp(true[:, 0])
    col = SEQ(0.97 * lon)
    KM = 111.0
    Dkm = np.linalg.norm(true[:, None] - true[None], axis=2) * KM
    bins, vals = coarsen(Dkm, [700, 1800])
    COARSE = vals[bins] * (Dkm > 0)
    dx = true[None, :, 0] - true[:, None, 0]      # step from i to j
    dy = true[None, :, 1] - true[:, None, 1]
    sector = (np.round(np.arctan2(dy, dx) / (np.pi / 4)).astype(int)) % 8
    off = ~np.eye(n, dtype=bool)

    def r2_free(Y):                    # rotation / mirror / scale allowed
        _, Z, d = procrustes(true, Y)
        return Z, 1 - d

    def r2_fixed(Y):                   # only shift + one overall scale allowed
        T = true - true.mean(0); Yc = Y - Y.mean(0)
        s = (T * Yc).sum() / (Yc ** 2).sum()
        return 1 - ((T - s * Yc) ** 2).sum() / (T ** 2).sum()

    def orient(X, R, used):
        """Drawing convention only: turn/flip the page so the learned direction
        arrows line up as well as possible with a compass. No state position
        is used for this."""
        Y, v, Vt = pcs(X)
        Y2, R2 = Y[:, :2], R @ Vt[:2].T
        th = np.pi / 4 * (used % 8)
        T = np.c_[np.cos(th), np.sin(th)] * np.linalg.norm(R2[used], axis=1)[:, None]
        U, _, Wt = np.linalg.svd(R2[used].T @ T)
        Q = U @ Wt
        return Y2 @ Q, R2 @ Q, v

    out = {}
    fig, axs = plt.subplots(2, 3, figsize=(15, 10.2))
    for ax in axs.ravel():
        ax._sub_scale = 0.78
    panel(axs[0, 0], true, A, names, col, "Reference: real state centroids",
          ["used to derive the coarse words and to score, nothing else"])

    # 1) borders only
    runs = [stress_layout(A, A, sd) for sd in range(SEEDS)]
    sc = [(pcs(X)[1][:2].sum(), r2_free(pcs(X)[0][:, :2])[1]) for X in runs]
    k = int(np.argsort([s[1] for s in sc])[SEEDS // 2])
    Z, r = r2_free(pcs(runs[k])[0][:, :2])
    panel(axs[0, 1], Z, A, names, col, "Borders only",
          ["knows: which states touch (105 pairs)",
           f"PC1+2 hold {100*np.median([s[0] for s in sc]):.0f}% · R² = "
           f"{np.median([s[1] for s in sc]):.2f} after rotation/mirror"])
    out["borders"] = np.round(np.median(sc, 0), 3)

    # 2) all pairs, coarse distance words, no direction
    runs = [stress_layout(off * 1.0, COARSE, sd) for sd in range(SEEDS)]
    sc = [(pcs(X)[1][:2].sum(), r2_free(pcs(X)[0][:, :2])[1]) for X in runs]
    k = int(np.argsort([s[1] for s in sc])[SEEDS // 2])
    Z, r = r2_free(pcs(runs[k])[0][:, :2])
    panel(axs[0, 2], Z, A, names, col, "All pairs, near / medium / far",
          ["near <700 km, medium <1800 km, far = anything beyond",
           f"PC1+2 hold {100*np.median([s[0] for s in sc]):.0f}% · R² = "
           f"{np.median([s[1] for s in sc]):.2f} after rotation/mirror"])
    out["coarse"] = (np.round(np.median(sc, 0), 3), np.round(np.min(sc, 0), 3))

    # 3) direction words only (8 opaque tokens, all the same length)
    LAB = np.where(off, sector, -1)
    runs = [phrase_layout(LAB, np.ones(8), sd) for sd in range(SEEDS)]
    res = []
    for X, R, resid in runs:
        Y2, R2, v = orient(X, R, np.arange(8))
        res.append((v[:2].sum(), r2_fixed(Y2)))
    X, R, resid = runs[0]
    Y2, R2, v = orient(X, R, np.arange(8))
    panel(axs[1, 0], Y2, A, names, col, "All pairs, direction word only",
          ["8 opaque tokens (N, NE, E, …), no distance at all",
           f"PC1+2 hold {100*np.median([r[0] for r in res]):.0f}% · R² = "
           f"{np.median([r[1] for r in res]):.2f}, no fitted rotation"])
    out["dir_only"] = (np.round(np.median(res, 0), 3), np.round(np.min(res, 0), 3))

    # 4) coarse distance + direction: 24 opaque phrases
    LAB = np.where(off, bins * 8 + sector, -1)
    MAG = np.repeat(vals, 8)
    runs = [phrase_layout(LAB, MAG, sd) for sd in range(SEEDS)]
    usedp = np.unique(LAB[off])
    res = []
    for X, R, resid in runs:
        Y2, R2, v = orient(X, R, usedp)
        res.append((v[:2].sum(), r2_fixed(Y2), resid))
    X, R, resid = runs[0]
    Y2, R2, v = orient(X, R, usedp)
    panel(axs[1, 1], Y2, A, names, col, "All pairs, near / medium / far + direction word",
          ["24 opaque phrases, e.g. 'far, south-west'",
           f"PC1+2 hold {100*np.median([r[0] for r in res]):.0f}% · R² = "
           f"{np.median([r[1] for r in res]):.2f}, no fitted rotation"])
    out["coarse_dir"] = (np.round(np.median(res, 0), 3), np.round(np.min(res, 0), 3))
    out["used_phrases"] = int(len(np.unique(LAB[off])))

    # 5) the learned phrase vectors
    ax = axs[1, 2]
    shade = {0: 0.0, 1: 0.45, 2: 0.8}
    used = np.unique(LAB[off])
    for p in used:
        b, s = divmod(p, 8)
        ax.annotate("", xy=R2[p], xytext=(0, 0),
                    arrowprops=dict(arrowstyle="-|>", color=SEQ(shade[b]), lw=1.6))
        if b == 2:
            ax.annotate(COMPASS[s], R2[p], xytext=9 * R2[p] / np.linalg.norm(R2[p]),
                        textcoords="offset points", ha="center", va="center",
                        fontsize=8.5, color=INK)
    m = np.abs(R2[used]).max() * 1.18
    ax.set_xlim(-m, m); ax.set_ylim(-m, m); ax.set_aspect("equal")
    ang = np.degrees(np.arctan2(R2[:, 1], R2[:, 0]))
    err = [abs((ang[p] - 45 * (p % 8) + 180) % 360 - 180) for p in used]
    inplane = np.linalg.norm(R2[used], axis=1) / np.linalg.norm(R[used], axis=1)
    frame(ax, "What the 24 phrase vectors turned into",
          ["purple = near, teal = medium, green = far (far arrows labelled)",
           f"median {np.median(err):.0f}° off the true compass bearing · "
           f"{100*np.median(inplane**2):.0f}% in the map plane"])
    out["rose"] = dict(median_err_deg=float(np.median(err)), max_err_deg=float(np.max(err)),
                       inplane=float(np.median(inplane ** 2)))
    fig.subplots_adjust(left=0.012, right=0.988, top=0.93, bottom=0.02, wspace=0.07, hspace=0.24)
    fig.savefig("figures/fig5_states_coarse.png", dpi=170, facecolor="white")
    return out


if __name__ == "__main__":
    for k, v in years().items():
        print("YEARS |", k, "|", v)
    for k, v in states().items():
        print("STATES |", k, "|", v)
