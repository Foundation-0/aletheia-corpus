"""
Do circles / horseshoes / maps fall out of bare relational graphs?

Input in every experiment is ONLY a graph: who is next to whom.
No coordinates, no embeddings, no neural network.

Three routes from graph -> geometry:
  A. "Bracelet": drop the nodes at random in 10-D, keep neighbours within one
     step of each other, and otherwise spread everything out as far as possible
     (maximum variance under locality constraints). Then look at PC1+PC2.
  B. "Toy corpus": write sentences by short random walks on the graph, count
     co-occurrences, PCA of the (PPMI) co-occurrence matrix. This is the
     statistics a language model would actually see.
  C. (states only) neighbours + a coarse 8-way compass direction per border.
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.spatial import procrustes

rng = np.random.default_rng(0)
INK, MUTED, GRID, EDGE = "#1a1a1a", "#6b6b6b", "#e6e6e6", "#b9b9b9"
SEQ = plt.cm.Blues


# ---------------------------------------------------------------- graphs
def ring(n):
    A = np.zeros((n, n))
    for i in range(n):
        A[i, (i + 1) % n] = A[(i + 1) % n, i] = 1
    return A


def chain(n):
    A = np.zeros((n, n))
    for i in range(n - 1):
        A[i, i + 1] = A[i + 1, i] = 1
    return A


BORDERS = {
    "AL": "FL GA MS TN", "AZ": "CA NV UT NM", "AR": "LA MS MO OK TN TX",
    "CA": "AZ NV OR", "CO": "KS NE NM OK UT WY", "CT": "MA NY RI",
    "DE": "MD NJ PA", "FL": "AL GA", "GA": "AL FL NC SC TN",
    "ID": "MT NV OR UT WA WY", "IL": "IN IA KY MO WI", "IN": "IL KY MI OH",
    "IA": "IL MN MO NE SD WI", "KS": "CO MO NE OK",
    "KY": "IL IN MO OH TN VA WV", "LA": "AR MS TX", "ME": "NH",
    "MD": "DE PA VA WV", "MA": "CT NH NY RI VT", "MI": "IN OH WI",
    "MN": "IA ND SD WI", "MS": "AL AR LA TN",
    "MO": "AR IL IA KS KY NE OK TN", "MT": "ID ND SD WY",
    "NE": "CO IA KS MO SD WY", "NV": "AZ CA ID OR UT", "NH": "ME MA VT",
    "NJ": "DE NY PA", "NM": "AZ CO OK TX", "NY": "CT MA NJ PA VT",
    "NC": "GA SC TN VA", "ND": "MN MT SD", "OH": "IN KY MI PA WV",
    "OK": "AR CO KS MO NM TX", "OR": "CA ID NV WA",
    "PA": "DE MD NJ NY OH WV", "RI": "CT MA", "SC": "GA NC",
    "SD": "IA MN MT NE ND WY", "TN": "AL AR GA KY MS MO NC VA",
    "TX": "AR LA NM OK", "UT": "AZ CO ID NV WY", "VT": "MA NH NY",
    "VA": "KY MD NC TN WV", "WA": "ID OR", "WV": "KY MD OH PA VA",
    "WI": "IL IA MI MN", "WY": "CO ID MT NE SD UT",
}
# approximate centroids (lat, lon): used ONLY to score results and to derive
# the coarse compass labels in route C. Never fed to routes A or B.
CENTROID = {
    "AL": (32.8, -86.8), "AZ": (34.2, -111.7), "AR": (34.9, -92.4),
    "CA": (37.2, -119.4), "CO": (39.0, -105.5), "CT": (41.6, -72.7),
    "DE": (39.0, -75.5), "FL": (28.6, -82.4), "GA": (32.7, -83.4),
    "ID": (44.4, -114.6), "IL": (40.0, -89.2), "IN": (39.9, -86.3),
    "IA": (42.1, -93.5), "KS": (38.5, -98.4), "KY": (37.5, -85.3),
    "LA": (31.1, -92.0), "ME": (45.4, -69.2), "MD": (39.0, -76.8),
    "MA": (42.3, -71.8), "MI": (44.3, -85.4), "MN": (46.3, -94.3),
    "MS": (32.7, -89.7), "MO": (38.4, -92.5), "MT": (47.0, -109.6),
    "NE": (41.5, -99.8), "NV": (39.3, -116.6), "NH": (43.7, -71.6),
    "NJ": (40.2, -74.7), "NM": (34.4, -106.1), "NY": (42.9, -75.5),
    "NC": (35.6, -79.4), "ND": (47.5, -100.5), "OH": (40.3, -82.8),
    "OK": (35.6, -97.5), "OR": (43.9, -120.6), "PA": (40.9, -77.8),
    "RI": (41.7, -71.6), "SC": (33.9, -80.9), "SD": (44.4, -100.2),
    "TN": (35.9, -86.4), "TX": (31.5, -99.3), "UT": (39.3, -111.7),
    "VT": (44.1, -72.7), "VA": (37.5, -78.8), "WA": (47.4, -120.5),
    "WV": (38.6, -80.6), "WI": (44.6, -89.9), "WY": (43.0, -107.5),
}


def state_graph():
    names = sorted(BORDERS)
    idx = {s: i for i, s in enumerate(names)}
    A = np.zeros((48, 48))
    for s, nb in BORDERS.items():
        for t in nb.split():
            A[idx[s], idx[t]] = 1
    assert (A == A.T).all(), "border list is not symmetric"
    true = np.array([[CENTROID[s][1] * np.cos(np.radians(39)), CENTROID[s][0]]
                     for s in names])
    return names, A, true


# ---------------------------------------------------------------- route A
def bracelet(A, dim=10, iters=20000, eta=0.004):
    """Random start in `dim`-D. Each step: push every node away from the
    centre (spread), then pull back any neighbour pair that is more than one
    step apart (locality). Returns start and end configurations."""
    n = len(A)
    ii, jj = np.where(np.triu(A))
    X0 = rng.normal(size=(n, dim))
    X = X0.copy()
    deg = A.sum(1)[:, None]
    for _ in range(iters):
        X = X + eta * (X - X.mean(0))
        for _ in range(6):
            d = X[ii] - X[jj]
            L = np.linalg.norm(d, axis=1, keepdims=True)
            c = 0.5 * np.clip(L - 1, 0, None) / L * d
            corr = np.zeros_like(X)
            np.add.at(corr, ii, -c)
            np.add.at(corr, jj, c)
            X = X + corr / np.sqrt(deg)
    return X0, X


def pca(X, k=3):
    Xc = X - X.mean(0)
    U, S, _ = np.linalg.svd(Xc, full_matrices=False)
    var = S ** 2 / (S ** 2).sum()
    return U[:, :k] * S[:k], var


# ---------------------------------------------------------------- route B
def toy_corpus_pca(A, n_sent=200000, length=4, k=3):
    """Sentences = short random walks. Co-occurrence = same sentence.
    Returns top PCs of the PPMI matrix."""
    n = len(A)
    P = A / A.sum(1, keepdims=True)
    cum = P.cumsum(1)
    C = np.zeros((n, n))
    cur = rng.integers(n, size=n_sent)
    walk = [cur]
    for _ in range(length - 1):
        u = rng.random(n_sent)[:, None]
        cur = (u > cum[cur]).sum(1)
        walk.append(cur)
    walk = np.array(walk)
    for a in range(length):
        for b in range(length):
            if a != b:
                np.add.at(C, (walk[a], walk[b]), 1)
    tot = C.sum()
    pmi = np.log((C + 1e-12) * tot / (C.sum(1, keepdims=True) * C.sum(0)))
    M = np.clip(pmi, 0, None)
    return pca(M, k), C


# ---------------------------------------------------------------- route C
def compass_layout(A, true):
    """Each border carries only an 8-way compass label, unit length."""
    n = len(A)
    ii, jj = np.where(np.triu(A))
    ang = np.arctan2(true[jj, 1] - true[ii, 1], true[jj, 0] - true[ii, 0])
    ang = np.round(ang / (np.pi / 4)) * (np.pi / 4)
    U = np.c_[np.cos(ang), np.sin(ang)]
    B = np.zeros((len(ii), n))
    B[np.arange(len(ii)), ii] = -1
    B[np.arange(len(ii)), jj] = 1
    X, *_ = np.linalg.lstsq(B, U, rcond=None)
    return X - X.mean(0)


def fit(true, Y):
    """Procrustes (rotation, reflection, scale allowed). Returns aligned Y, R2."""
    T, Z, disp = procrustes(true, Y)
    return Z, 1 - disp


# ---------------------------------------------------------------- plotting
def clean(ax, title=None, sub=None):
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_color(GRID)
    ax.set_aspect("equal", adjustable="datalim")
    if title:
        ax.set_title(title, fontsize=10.5, color=INK, loc="left", pad=16)
    if sub:
        ax.text(0, 1.02, sub, transform=ax.transAxes, fontsize=8.5,
                color=MUTED, va="bottom")


def draw(ax, Y, A, labels=None, colors=None, lw=1.0, ms=46, fs=8, closed=True):
    ii, jj = np.where(np.triu(A))
    for a, b in zip(ii, jj):
        ax.plot(Y[[a, b], 0], Y[[a, b], 1], color=EDGE, lw=lw, zorder=1)
    ax.scatter(Y[:, 0], Y[:, 1], s=ms, c=colors, edgecolor="white",
               linewidth=1.2, zorder=2)
    if labels is not None:
        c = Y.mean(0)
        for p, t in zip(Y, labels):
            if t is None:
                continue
            v = p - c
            v = v / (np.linalg.norm(v) + 1e-9)
            ax.annotate(t, p, xytext=7 * v, textcoords="offset points",
                        ha="center", va="center", fontsize=fs, color=INK)
    ax.margins(0.16)


def fig_time():
    months = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
    years = np.arange(1700, 2001, 5)
    out = {}
    fig = plt.figure(figsize=(15, 7.6))
    for r, (name, A, lab, col) in enumerate([
        ("Calendar months: a ring (each month knows only its two neighbours)",
         ring(12), months, ["#2a78d6"] * 12),
        ("Historical years: a chain (each year knows only the one before and after)",
         chain(len(years)),
         [str(y) if y % 100 == 0 else None for y in years],
         SEQ(np.linspace(0.3, 1, len(years)))),
    ]):
        X0, X = bracelet(A)
        Y0, v0 = pca(X0)
        Y, v = pca(X)
        (Yc, vc), C = toy_corpus_pca(A, length=4 if r == 0 else 12)
        out[r] = (v0, v, vc)

        ax = fig.add_subplot(2, 4, 4 * r + 1)
        ax.imshow(A, cmap="Greys", vmin=0, vmax=1.4)
        clean(ax, "Input: who is next to whom",
              f"{len(A)}×{len(A)} adjacency matrix, nothing else")
        ax.set_aspect("equal")

        ax = fig.add_subplot(2, 4, 4 * r + 2)
        draw(ax, Y0[:, :2], A, lab if r == 0 else None, col,
             ms=46 if r == 0 else 16, lw=0.7)
        clean(ax, "Random tangle in 10-D",
              f"PC1+2 hold {100 * v0[:2].sum():.0f}% of variance")

        ax = fig.add_subplot(2, 4, 4 * r + 3)
        draw(ax, Y[:, :2], A, lab, col, ms=46 if r == 0 else 16)
        clean(ax, "Neighbours stay close, rest spreads out",
              f"PC1+2 hold {100 * v[:2].sum():.1f}% of variance")

        ax = fig.add_subplot(2, 4, 4 * r + 4)
        draw(ax, Yc[:, :2], A, lab, col, ms=46 if r == 0 else 16)
        clean(ax, "Toy corpus → co-occurrence → PCA",
              f"PC1+2 hold {100 * vc[:2].sum():.0f}% of variance"
              + ("" if r == 0 else " (PC3 adds an S-shaped ripple)"))
        if r == 1:
            x = (np.arange(len(A)) + 0.5) / len(A)
            out["cos"] = [abs(np.corrcoef(Yc[:, k], np.cos((k + 1) * np.pi * x))[0, 1])
                          for k in range(3)]
        fig.text(0.012, 0.955 - 0.485 * r, name, fontsize=12.5, color=INK,
                 weight="bold")
    fig.subplots_adjust(left=0.012, right=0.99, top=0.86, bottom=0.03,
                        wspace=0.08, hspace=0.52)
    fig.savefig("figures/fig1_months_years.png", dpi=170, facecolor="white")
    return out


def fig_states():
    names, A, true = state_graph()
    lon = (true[:, 0] - true[:, 0].min()) / np.ptp(true[:, 0])
    col = SEQ(0.25 + 0.75 * lon)

    X0, X = bracelet(A)
    Y0, v0 = pca(X0)
    Y, v = pca(X)
    (Yc, vc), _ = toy_corpus_pca(A, length=5)
    Yd = compass_layout(A, true)

    Z0, r0 = fit(true, Y0[:, :2])
    Za, ra = fit(true, Y[:, :2])
    Zc, rc = fit(true, Yc[:, :2])
    T, Zd_, dd = procrustes(true, Yd)
    rd = 1 - dd
    # how much rotation did the compass version need? (should be ~none)
    Tc = (true - true.mean(0)); Dc = Yd - Yd.mean(0)
    Usv, _, Vt = np.linalg.svd(Dc.T @ Tc)
    Rm = Usv @ Vt
    rot = np.degrees(np.arctan2(Rm[0, 1], Rm[0, 0]))
    refl = np.linalg.det(Rm) < 0

    def probe(Yk):
        Tc_ = true - true.mean(0)
        F = np.c_[Yk, np.ones(len(Yk))]
        W, *_ = np.linalg.lstsq(F, Tc_, rcond=None)
        return 1 - ((Tc_ - F @ W) ** 2).sum() / (Tc_ ** 2).sum()
    (Yc6, _), _ = toy_corpus_pca(A, length=5, k=6)
    probes = {k: round(float(probe(Yc6[:, :k])), 3) for k in (2, 3, 4, 6)}

    fig, axs = plt.subplots(2, 3, figsize=(15, 9.6))
    panels = [
        (true, "Reference: real state centroids",
         "used only for scoring, never as input"),
        (Z0, "Random tangle in 10-D",
         f"PC1+2, best possible alignment: R² = {r0:.2f}"),
        (Za, "A. Borders only → neighbours close, rest spreads out",
         f"PC1+2 hold {100*v[:2].sum():.0f}% of variance · R² = {ra:.2f} after rotation/mirror"),
        (Zc, "B. Borders only → toy corpus → co-occurrence → PCA",
         f"PC1+2 hold {100*vc[:2].sum():.0f}% of variance · R² = {rc:.2f} after rotation/mirror"),
        (Yd, "C. Borders + coarse 8-way compass direction",
         f"no alignment applied · R² = {rd:.2f}"),
    ]
    for ax, (P, t, s) in zip(axs.ravel(), panels):
        draw(ax, P, A, names, col, lw=0.7, ms=34, fs=6.5)
        clean(ax, t, s)
    ax = axs[1, 2]
    ax.axis("off")
    fig.subplots_adjust(left=0.012, right=0.99, top=0.93, bottom=0.02,
                        wspace=0.06, hspace=0.2)
    sm = plt.cm.ScalarMappable(cmap=SEQ, norm=plt.Normalize(0, 1))
    cax = fig.add_axes([0.70, 0.40, 0.2, 0.012])
    cb = fig.colorbar(sm, cax=cax, orientation="horizontal")
    cb.set_ticks([0.05, 0.95]); cb.set_ticklabels(["west", "east"])
    cb.outline.set_visible(False); cax.tick_params(length=0, labelsize=9)
    cax.set_title("Dot colour = true longitude (for reading only)",
                  fontsize=9, color=MUTED, loc="left")
    fig.savefig("figures/fig2_states.png", dpi=170, facecolor="white")
    return dict(edges=int(A.sum() / 2), v0=v0[:3], vA=v[:4], vB=vc[:4],
                probes=probes, r0=r0, rA=ra, rB=rc, rC=rd, rot=rot, refl=refl)


if __name__ == "__main__":
    t = fig_time()
    print("years corpus PCs vs cos(k*pi*x), |corr|:", np.round(t["cos"], 3))
    for r, nm in enumerate(["months", "years"]):
        v0, v, vc = t[r]
        print(nm, "| random PC1+2 %.3f | bracelet PCs" % v0[:2].sum(),
              np.round(v[:4], 4), "| corpus PCs", np.round(vc[:4], 3))
    print(fig_states())
