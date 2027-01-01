"""Offline paired comparisons. Units are percentages except for depth and time."""

import json
from pathlib import Path
import numpy as np

P = Path(__file__).resolve().parent / "predictions"
LABELS = dict(np.load(P / "labels.npz"))
REPS = 4000


def pack(task, stem, ids):
    t = dict(np.load(P / task / (stem + ".npz")))
    np.testing.assert_array_equal(ids, t.pop("ids"))
    return t


def interval(a, b, g=None, fashion=False):
    d = (a.astype(float) - b) * 100
    if fashion:
        terms = [d[g == i] for i in range(10)]
        se = sum(u.var(ddof=1) * len(u) for u in terms) ** 0.5 / len(d)
        return dict(
            difference=d.mean(), interval95=d.mean() + se * np.array([-1.96, 1.96])
        )
    _, u = np.unique(g, return_inverse=True)
    n = int(u.max() + 1)
    rng = np.random.default_rng(100)
    j = rng.integers(n, size=(REPS, n))
    t = np.bincount(u, weights=d)[j].sum(1) / np.bincount(u)[j].sum(1)
    return dict(difference=d.mean(), interval95=np.percentile(t, [2.5, 97.5]))


def classes(k):
    ids = LABELS[k + "_id"]
    if k == "fashion":
        data = pack(k, "clothes", ids) | pack(k, "control", ids)
        y = g = LABELS["fashion_y"]
        pairs = [
            ("whole_hard3", "cnn"),
            ("whole_hard3", "hog_hard"),
            ("whole_hard", "whole_base"),
            ("whole_hard3", "whole_hard"),
        ]
        v = pack(k, "reference", ids)["top5"]
        np.testing.assert_array_equal(v[:, 0], data["whole_hard3"].argmax(1))
    else:
        data = pack(k, "pred", ids)
        data.pop("support")
        y, g = LABELS["omni_trial_class"], LABELS["omni_alphabet"]
        pairs = [
            ("whole_supervised", "cnn"),
            ("whole_supervised", "whole_hard"),
            ("whole_hard", "hog_hard"),
            ("whole_hard", "whole_base"),
            ("whole_supervised", "hog_supervised"),
        ]
    data["cnn"] = pack(k, "cnn", ids)["scores"]
    hits = {n: x.argmax(-1).ravel() == y for n, x in data.items()}
    groups = {
        str(j): {n: x[g == j].mean() * 100 for n, x in hits.items()}
        for j in np.unique(g)
    }

    def pair(u, v):
        a, b = hits[u], hits[v]
        s = interval(a, b, g, k == "fashion")
        if k == "omni":
            s["by_episode"] = interval(a, b, np.repeat(np.arange(20), 20))
        return dict(
            only_first=int((a & ~b).sum()), only_second=int((~a & b).sum()), **s
        )

    return dict(
        n=len(y),
        by_group=groups,
        methods={
            n: dict(hits=x.sum(), accuracy=100 * x.mean()) for n, x in hits.items()
        },
        paired={u + "-" + v: pair(u, v) for u, v in pairs},
    )


def ious(x):
    tp = np.diagonal(x, axis1=-2, axis2=-1)
    return 100 * tp / (x.sum(-1) + x.sum(-2) - tp).clip(1)


def lateral(n, r, ix):
    out = {}
    for k in ["order", "both"]:
        key = n + "." + k
        if key + "Flip" not in r:
            continue
        hits, count = r[key][ix].astype(float).T
        other, den = r[key + "Flip"][ix].astype(float).T
        np.testing.assert_array_equal(count, den)
        use = count > 0
        out[k] = 50 * ((hits + other)[use] / count[use]).mean()
        out["lateral_cases"] = use.sum()
    return out


def street(split):
    which = P / ("camvid" if split == "test" else "holdback/camvid")
    r = dict(np.load(which / "metrics.npz"))
    keys = r.pop("ids")
    r.update(pack("camvid", split + "-pixel-metrics", keys))
    ix, vid = np.unique([x.split("_")[0] for x in keys], return_inverse=True)
    names = [k.split(".")[0] for k in r if k.endswith(".conf")]

    def analyze(mask):
        method = {}
        draws = {}
        # Fixed-size blocks of 10 consecutive video frames, resample within video.
        rng = np.random.default_rng(30)
        weights = np.zeros((REPS, len(keys)), "d")
        for j in np.unique(vid[mask]):
            rows = np.flatnonzero(mask & (vid == j))
            rows = rows[
                np.argsort([int(k.split("_")[-1].lstrip("f")) for k in keys[rows]])
            ]
            block = np.arange(len(rows)) // 10
            n = int(block.max() + 1)
            weights[:, rows] = rng.multinomial(n, [1.0 / n] * n, size=REPS)[:, block]
        for n in names:
            c = r[n + ".conf"]
            conf = c[mask].sum(0)
            per = ious(conf)
            method[n] = dict(
                miou=per.mean(),
                per_class=per,
                pixel_acc=100 * np.trace(conf) / conf.sum(),
                **lateral(n, r, mask),
            )
            many = np.einsum("bi,ijk->bjk", weights, c.reshape(len(c), 11, 11))
            draws[n] = ious(many).mean(1)
        pairs = (
            [
                ("local", t)
                for t in [
                    "whole",
                    "pooled",
                    "local_swap",
                    "local_hog",
                    "cnn_grid",
                    "cnn",
                    "prior",
                ]
            ]
            + [("compressed", t) for t in ["weighted", "local", "cnn_grid", "cnn"]]
            + [("weighted", "ordinary"), ("cnn", "cnn_grid")]
        )
        paired = {
            u + "-" + v: dict(
                difference=method[u]["miou"] - method[v]["miou"],
                block_interval95=np.percentile(draws[u] - draws[v], [2.5, 97.5]),
            )
            for u, v in pairs
        }
        return dict(n=mask.sum(), methods=method, paired=paired)

    masks = dict(all=np.ones(len(vid), bool))
    if len(ix) > 1:
        masks.update({k: vid == i for i, k in enumerate(ix)})
    return {g: analyze(m) for g, m in masks.items()}


def room():
    typ = LABELS["nyu_types"]
    r = pack("nyu", "metrics", LABELS["nyu_id"])
    names = [n.split(".")[0] for n in r if n.endswith(".rmse")]

    def summary(ix):
        metrics = ["rmse", "mae", "absrel", "delta"]

        def one(n):
            a = r[n + ".rmse"][ix]
            out = {k: r[n + "." + k][ix].mean() for k in metrics}
            return dict(**out, pooled_rmse=np.sqrt(np.mean(a * a)), **lateral(n, r, ix))

        return dict(n=int(ix.sum()), methods={n: one(n) for n in names})

    pairs = [
        ("local", s)
        for s in ["cnn", "whole", "local_hog", "local_swap", "pooled", "prior"]
    ] + [("oriented", s) for s in ["one", "local", "cnn_grid", "cnn"]]
    paired = {}
    for u, v in pairs:
        a, b = (r[t + ".rmse"] for t in (u, v))

        def comparison(x, y):
            return dict(
                delta_m=(x - y).mean(),
                first_better=int((x < y).sum()),
                second_better=int((y < x).sum()),
            )

        by = [np.array([w[typ == k].mean() for k in np.unique(typ)]) for w in (a, b)]
        paired[u + "-" + v] = dict(images=comparison(a, b), scene_types=comparison(*by))
    return dict(
        all=summary(np.ones(len(typ), bool)),
        by_scene_type={k: summary(typ == k) for k in np.unique(typ)},
        paired=paired,
    )


def timing():
    r = np.load(P / "camvid/timing.npz")
    return {
        n: dict(
            p50_ms=np.median(v),
            p95_ms=np.percentile(v, 95),
            n=len(v),
            differing_pixels=d.sum(),
        )
        for n, v, d in zip(
            ["local", "compressed", "cnn"], r["milliseconds"].T, r["changed_pixels"].T
        )
    }


def summary():
    return dict(
        fashion=classes("fashion"),
        omni=classes("omni"),
        nyu=room(),
        camvid=street("test"),
        exploratory_val=street("val"),
        timing=timing(),
    )


def render(data):
    return json.dumps(
        data,
        ensure_ascii=False,
        allow_nan=False,
        indent=2,
        default=lambda x: x.tolist(),
    )


if __name__ == "__main__":
    print(render(summary()))
