from pathlib import Path
import csv
import numpy as np
import matplotlib as mpl

mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import PercentFormatter

D = Path(__file__).resolve().parents[1] / "runs"
D.mkdir(exist_ok=True)
with (D.parent / "results/go.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 1818
opl = ["Pachi 500", "GNU Go 10", "KataGo S65M"]
tints = ["#2359C5", "#CE5B17"]
ink = "#192740"
muted = "#4E5D73"
light = "#DCE2EB"
base = "#A51973"
mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["Arial", "DejaVu Sans"],
        "mathtext.fontset": "dejavusans",
        "svg.fonttype": "none",
        "axes.unicode_minus": False,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.9,
        "axes.edgecolor": "#9DAABA",
        "axes.labelcolor": ink,
        "ytick.color": muted,
        "xtick.color": muted,
        "text.color": ink,
        "legend.frameon": False,
        "lines.solid_capstyle": "round",
        "lines.solid_joinstyle": "round",
    }
)


def source(op, a):
    sub = [v for v in rows if v["opponent"] == op and v["author"] == f"{a} Astra"]
    dev = [v for v in sub if v["evaluation"] == "development"]
    assert [int(v["round"]) for v in dev] == list(range(301)) and all(
        int(v["games"]) == 32 for v in dev
    )
    (last,) = [
        v for v in sub if v["evaluation"] == "held_out" and int(v["round"]) == 300
    ]
    assert int(last["games"]) == 512
    raw = np.array([int(v["wins"]) for v in dev])
    smooth = np.array(
        [np.mean(raw[max(1, i - 9) : i + 1]) if i else raw[0] for i in range(301)]
    )
    return raw, smooth * 100 / 32, int(last["wins"])


def plot(name, all_ops=False):
    W = 13.4 if all_ops else 10.0
    H = 5.32 if all_ops else 5.92
    fig = plt.figure(figsize=(W, H), facecolor="white")
    title = (
        "19×19 Go with win-rate feedback only"
        if all_ops
        else "19×19 Go against Pachi 500"
    )
    fig.text(0.043, 0.932, title, ha="left", va="center", weight="bold", size=18.5)
    handles = [
        Line2D([], [], color=tints[i], lw=2.7, label=f"Program by {k} Astra")
        for i, k in enumerate(["6.3", "6.2"])
    ]
    if not all_ops:
        handles.append(
            Line2D(
                [],
                [],
                color=base,
                lw=1.9,
                ls=(0, (4, 2.65)),
                label="Direct play (no tools)",
            )
        )
    if all_ops:
        handles.append(
            Line2D(
                [],
                [],
                color=ink,
                marker="D",
                markersize=5.7,
                linestyle="",
                label="Held-out test",
            )
        )
    fig.legend(
        handles=handles,
        loc="center left",
        bbox_to_anchor=(0.043, 0.847),
        ncol=len(handles),
        columnspacing=1.6,
        handletextpad=0.62,
        fontsize=12.2,
        handlelength=1.8,
        borderaxespad=0,
        borderpad=0,
    )
    L = 0.88 if all_ops else 0.96
    gap = 0.34
    end = 0.23
    cols = 3 if all_ops else 1
    axw = (W - L - gap * (cols - 1) - end) / cols
    y0 = 0.215 if all_ops else 0.211
    y1 = 0.712 if all_ops else 0.767
    panels = []
    for i, op in enumerate(opl[:cols]):
        x0 = (L + i * (axw + gap)) / W
        ax = fig.add_axes([x0, y0, axw / W, y1 - y0])
        if all_ops:
            ax.set_title(
                op if i != 2 else op + " (1 visit)",
                fontsize=13.2,
                pad=10,
                fontweight="bold",
                color=ink,
            )
        top = 396 if all_ops else 362
        sep = 313 if all_ops else 309
        ax.set_xlim(0, top)
        ax.set_ylim(0, 100)
        ax.set_xticks(np.arange(0, 301, 100 if all_ops else 50))
        ax.set_yticks(np.arange(0, 101, 20))
        ax.yaxis.set_major_formatter(PercentFormatter(100, 0))
        ax.tick_params(
            axis="both", labelsize=11 if all_ops else 11.7, length=0, pad=5.7
        )
        if i == 0:
            ax.set_ylabel("Win rate", fontsize=12.8, labelpad=7)
        else:
            ax.tick_params(axis="y", labelleft=False)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color=light, linewidth=0.78)
        ax.vlines(
            [100, 200, 300] if all_ops else np.arange(50, 301, 50),
            0,
            100,
            color="#E8ECF1",
            linewidth=0.69,
            zorder=0,
        )
        ax.axvspan(sep, top, facecolor="#F4F7FA", zorder=-2)
        ax.axvline(sep, color=light, lw=0.73, zorder=0)
        if not all_ops:
            ax.hlines(
                18.75,
                0,
                300,
                zorder=2.5,
                color=base,
                linestyles=(0, (4, 2.65)),
                linewidth=1.85,
            )
            ax.annotate(
                "6.3 Astra playing directly  ·  18.75% (6/32)",
                xy=(35, 18.75),
                xytext=(0, 5.4),
                textcoords="offset points",
                ha="left",
                va="bottom",
                color=base,
                fontsize=11.95,
                weight="bold",
                zorder=6,
                bbox=dict(boxstyle="round,pad=.17", fc="white", ec="none", alpha=0.91),
            )
            ax.text(
                (sep + top) / 2,
                93,
                "Held-out test",
                va="center",
                ha="center",
                color=muted,
                weight="bold",
                fontsize=11.6,
            )
        rawitems = []
        for k, (a, c) in enumerate(zip(["6.3", "6.2"], tints)):
            raw, smooth, wins = source(op, a)
            last = wins * 100 / 512
            rawitems.append(raw.tolist())
            x = np.arange(301)
            ax.plot(
                x,
                raw * 100 / 32,
                c=c,
                alpha=0.22 if all_ops else 0.24,
                lw=0.88 if all_ops else 1,
                zorder=2,
            )
            ax.plot(x, smooth, c=c, alpha=1, lw=2.1 if all_ops else 2.44, zorder=3 + k)
            if all_ops:
                ax.plot(
                    329,
                    last,
                    marker="D",
                    color=c,
                    markeredgecolor="white",
                    markeredgewidth=0.8,
                    markersize=6.6,
                    clip_on=False,
                    zorder=5,
                )
                ax.text(
                    341,
                    max(last, 3),
                    f"{last:.1f}%",
                    va="center",
                    ha="left",
                    size=10.8,
                    weight="bold",
                    color=c,
                    clip_on=False,
                )
            else:
                ax.plot(
                    318.5,
                    last,
                    marker="D",
                    color=c,
                    markeredgecolor="white",
                    markeredgewidth=1,
                    markersize=8.0,
                    clip_on=False,
                    zorder=5,
                )
                ax.text(
                    325,
                    last,
                    f"{last:.1f}%",
                    va="center",
                    ha="left",
                    size=14.4,
                    weight="bold",
                    color=c,
                    clip_on=False,
                )
                ax.text(
                    325,
                    last - 7.0,
                    f"{wins}/512",
                    va="center",
                    ha="left",
                    size=11.1,
                    color=muted,
                    clip_on=False,
                )
        panels.append(
            dict(
                label=op,
                x0=x0,
                x1=x0 + axw / W * 300 / top,
                top=1 - y1,
                bottom=1 - y0,
                raw=rawitems,
            )
        )
        ax.set_xlabel("Iteration", fontsize=12.8, labelpad=6)
        ax.xaxis.set_label_coords(150 / top, -0.15 if all_ops else -0.135)
    note = "Faint lines show individual rounds (32 games). Solid lines show the trailing 10-round mean."
    if all_ops:
        note = "Faint lines show individual rounds (32 games). Solid lines show the trailing 10-round mean. Diamonds show 512-game tests."
    fig.text(
        0.043, 0.05, note, fontsize=11.2 if all_ops else 11.55, va="center", color=muted
    )
    fig.savefig(D / (name + ".png"), dpi=220, facecolor="white")
    plt.close(fig)


plot("go19-pachi")
plot("all-opponents", all_ops=True)


def plot_elo():
    with (D.parent / "results/go-elo.csv").open() as f:
        rows = list(csv.DictReader(f))
    ratings = {
        (r["opponent"], r["author"], r["evaluation"], r["round"]): float(
            r["elo"] or "nan"
        )
        for r in rows
    }
    opponents = {
        row["opponent"]: int(row["opponent_elo"])
        for row in rows
        if row["evaluation"] in ("calibration", "direct") and row["opponent_elo"]
    }
    opponents["6.3 direct"] = int(ratings["All three", "6.3 Astra", "direct", ""])
    colors = {
        "Leela Zero #57": "#7342a7",
        "KataGo S65M": "#007465",
        "Leela Zero #43": "#926307",
        "Pachi 500": "#b03b40",
        "GNU Go 10": "#066c94",
        "6.3 direct": base,
    }
    fig = plt.figure(figsize=(10, 6.35), facecolor="white")
    ax = fig.add_axes([0.104, 0.195, 0.672, 0.625])
    ax.set(
        xlim=(0, 300),
        ylim=(0, 2000),
        xticks=range(0, 301, 50),
        yticks=range(0, 2001, 400),
    )
    ax.tick_params(labelsize=11.7, length=0, pad=6)
    ax.set_ylabel("Estimated Elo", fontsize=12.8, labelpad=7)
    ax.set_xlabel("Iteration", fontsize=12.8)
    ax.grid(color=light, linewidth=0.7)
    players = ("6.3 Astra", "6.2 Astra")
    for player, c in zip(players, tints):
        y = [ratings["All three", player, "trailing_10", str(t)] for t in range(301)]
        final = int(ratings["All three", player, "held_out", "300"])
        ax.plot(
            range(301), y, c=c, lw=2.4, label=f"{player} policy  {final:,}", zorder=3
        )
    for name, score in opponents.items():
        color = colors[name]
        teacher = name == "6.3 direct"
        ax.axhline(
            score,
            color=color,
            alpha=1 if teacher else 0.68,
            lw=1.8 if teacher else 1,
            ls=(0, (4, 3)),
            label=f"6.3 Astra direct  {score}" if teacher else None,
        )
        ax.plot(300, score, "o", color=color, ms=5, clip_on=False, zorder=4)
        # Stagger the two closest labels without moving the reference lines.
        y = score + {"Pachi 500": 44, "GNU Go 10": -44}.get(name, 0)
        ax.text(
            306,
            y,
            name.replace("Leela Zero", "Leela"),
            va="center",
            color=color,
            size=11.3,
        )
        ax.text(
            386,
            y,
            f"{score:,}",
            ha="right",
            va="center",
            weight="bold",
            color=color,
            size=11.3,
        )
    fig.text(
        0.043,
        0.927,
        "19×19 Go against Pachi, GNU Go and KataGo",
        size=18.5,
        weight="bold",
    )
    fig.text(
        0.043,
        0.869,
        "Curves use the last 10 iterations. The legend shows held-out ratings for both policies and 6.3 Astra’s direct rating.",
        color=muted,
        size=11.6,
    )
    fig.legend(
        loc="center",
        bbox_to_anchor=(0.5, 0.052),
        ncol=3,
        fontsize=12.1,
        labelcolor="linecolor",
    )
    fig.savefig(D / "go19-elo.png", dpi=220, facecolor="white")
    plt.close(fig)


plot_elo()
