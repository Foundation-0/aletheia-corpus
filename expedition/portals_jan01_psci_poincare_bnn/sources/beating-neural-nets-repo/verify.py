"""Reconstruct the article's main results with only the Python standard library."""

import csv
import gzip
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path
from statistics import mean, quantiles

from go.elo import ENGINES, LEELA, PLAYERS, report

ROOT = Path(__file__).resolve().parent


def rows(path):
    path = ROOT / path
    with gzip.open(path, "rt") if path.suffix == ".gz" else path.open() as file:
        yield from csv.DictReader(file)


def comparisons(table, a, b, expected, column=None):
    counts = Counter()
    for row in table:
        diff = float(row[a]) - float(row[b])
        result = "higher" if diff > 0 else "lower" if diff < 0 else "equal"
        if column:
            assert result == row[column], row
        counts[result] += 1
    print(a, "vs", b, dict(counts))
    assert (counts["higher"], counts["equal"], counts["lower"]) == expected


def check_mean(values, reported):
    actual = round(mean(values), len(reported.partition(".")[2]))
    assert actual == float(reported), (actual, reported)
    return actual


def environment():
    games = defaultdict(dict)
    for row in rows("results/atari-openings.csv"):
        starts = games[row["game"], row["input"]]
        wait = int(row["noops"])
        assert wait not in starts and int(row["seed"]) >= 0, row
        starts[wait] = int(row["score"])
    assert Counter(kind for _, kind in games) == {"NoFrameskip": 104, "Raw": 8}
    assert all(starts.keys() == set(range(31)) for starts in games.values())

    atari = list(rows("results/atari57.csv"))
    assert len({r["game"] for r in atari}) == 57
    for row in atari:
        check_mean(
            games[row["game"], "NoFrameskip"].values(), row["heuristic_noop_mean"]
        )
    assert round(mean(games["MontezumaRevenge", "Raw"].values())) == 413929
    comparisons(
        atari, "heuristic_noop_mean", "lbg_native_best", (53, 2, 2), "heuristic_vs_lbg"
    )
    comparisons(atari, "heuristic_noop_mean", "agent57_mean", (19, 1, 37))

    mujoco = list(rows("results/mujoco11.csv"))
    runs = defaultdict(dict)
    for row in rows("results/mujoco-episodes.csv"):
        scores = runs[row["task"]]
        seed = int(row["seed"])
        assert seed not in scores, row
        scores[seed] = float(row["score"])
    assert len(runs) == len(mujoco) == 11
    assert runs.keys() == {row["task"] for row in mujoco}
    for row in mujoco:
        scores = runs[row["task"]]
        assert scores.keys() == set(range(60_040_000, 60_040_256)), row
        check_mean(scores.values(), row["heuristic_mean_256"])
    comparisons(
        mujoco,
        "heuristic_mean_256",
        "nn_mean_256",
        (7, 1, 3),
        "heuristic_vs_nn",
    )
    hc = list(rows("results/halfcheetah.csv"))
    assert [int(d["seed"]) for d in hc] == list(range(100, 105))
    check_mean((float(r["lbg_asym_pd_cpg"]) for r in hc), "4785.30")
    score = check_mean((float(r["envpool_1_4_0"]) for r in hc), "14921.29")
    print("HalfCheetah, five starts", f"{score:,.2f}")


def p95(times):
    return quantiles(times, n=100, method="inclusive")[94]


def vision():
    tv = {r["image"]: r for r in rows("results/torchvision.csv.gz")}
    assert len(tv) == 50000
    for name, value in [("alexnet", 17.38), ("resnet18", 20.98)]:
        latency = p95([float(row[name + "_ms"]) for row in tv.values()])
        assert round(latency, 2) == value
        print(name, f"{latency:.2f} ms p95")
    reference = {}
    for version, expected in [
        ("6.2", (29648, 39727, 21.54)),
        ("6.3", (32997, 41948, 20.77)),
    ]:
        folder = ROOT / "imagenet" / version / "evaluation"
        classes = {int(r["class_id"]): r["wnid"] for r in rows(folder / "classes.csv")}
        assert len(classes) == len(set(classes.values())) == 1000
        for split, n in [("valid", 50000), ("v2", 10000)]:
            inputs, times = {}, []
            top1 = top5 = 0
            for r in rows(folder / (split + ".csv.gz")):
                y = int(r["true_class"])
                pred = [int(r[f"pred{i}"]) for i in range(1, 6)]
                assert len(set(pred)) == 5 and set(pred) <= classes.keys()
                inputs[r["filename"]] = (r["sha256"], classes[y])
                top1 += y == pred[0]
                top5 += y in pred
                times.append(int(r["latency_ns"]) / 1e6)
            assert len(times) == len(inputs) == n and min(times) > 0
            assert reference.setdefault(split, inputs) == inputs
            latency = p95(times)
            if split == "valid":
                assert inputs.keys() == tv.keys()
                assert (top1, top5, round(latency, 2)) == expected
            print(
                "ImageNet" if split == "valid" else "ImageNetV2",
                version,
                f"{top1}/{n} ({100 * top1 / n:.3f}%) top-1, {top5}/{n} ({100 * top5 / n:.3f}%) top-5, {latency:.2f} ms p95",
            )
    cv = json.loads((ROOT / "four-cv-tasks/results/all.json").read_bytes())
    for name, group, metric, model, digits, expected in [
        ("fashion", None, "accuracy", "whole_hard", 2, (93.61, 94.77)),
        ("omni", None, "accuracy", "whole_supervised", 2, (90, 93.25)),
        ("camvid", "Seq05VD", "miou", "local", 1, (45.1, 55.2, 47.1)),
        ("nyu", "all", "rmse", "oriented", 2, (0.83, 0.71, 0.72)),
    ]:
        result = cv[name][group] if group else cv[name]
        methods = [model, "cnn"] + (["cnn_grid"] if group else [])
        values = tuple(round(result["methods"][k][metric], digits) for k in methods)
        assert values == expected
        print(name, result["n"], metric, dict(zip(methods, values)))


def cifar100():
    for source in rows("cifar100/sources.csv"):
        content = (ROOT / "cifar100" / source["file"]).read_bytes()
        assert len(content) == int(source["bytes"])
        assert hashlib.sha256(content).hexdigest() == source["sha256"]

    predictions = list(rows("cifar100/predictions.csv.gz"))
    assert len(predictions) == 15000
    for split, n, counts in [
        ("val", 5000, [3259, 3507, 3502, 3754, 4058]),
        ("test", 10000, [6675, 6999, 7064, 7554, 8115]),
    ]:
        subset = [r for r in predictions if r["split"] == split]
        assert len(subset) == len({int(r["row0"]) for r in subset}) == n
        labels = Counter(int(r["true_class"]) for r in subset)
        assert labels == dict.fromkeys(range(100), n // 100)
        for script, expected in zip(
            ("tiny.py", "single.py", "70.py", "75.py", "81.py"), counts, strict=True
        ):
            correct = sum(r[script] == r["true_class"] for r in subset)
            assert correct == expected
            print("CIFAR-100", split, script, f"{correct}/{n} ({correct / n:.2%})")


def go():
    summary = {}
    peers = {"Pachi 500": "pachi", "GNU Go 10": "gnu", "KataGo S65M": "kata"}
    direct = list(rows("results/go-direct.csv"))
    assert Counter(r["opponent"] for r in direct) == Counter(peers.keys())
    for r in direct:
        assert (
            r["author"] == "6.3 Astra" and 0 <= int(r["wins"]) <= int(r["games"]) == 32
        )
    for r in rows("results/go.csv"):
        key = (
            r["author"].removesuffix(" Astra"),
            r["evaluation"],
            int(r["round"]),
            peers[r["opponent"]],
        )
        assert key not in summary
        summary[key] = int(r["wins"]), int(r["games"])
    assert len(summary) == 1818
    for version, selected in [("6.2", 127), ("6.3", 300)]:
        d = ROOT / "go" / version
        lineage = list(rows(d / "lineage.csv"))
        assert [int(r["round"]) for r in lineage] == list(range(301))
        dev = defaultdict(list)
        dev_seeds = set()
        for r in rows(d / "development.csv.gz"):
            dev[int(r["round"]), r["opponent"]].append(int(r["wins"]))
            dev_seeds.add(r["seed"])
        assert len(dev) == 903
        for (i, peer), wins in dev.items():
            assert (
                (sum(wins), len(wins))
                == (int(lineage[i][peer]), 32)
                == summary[version, "development", i, peer]
            )
        starts = set()
        for stage, i in [("cold", 0), ("endpoint", 300)]:
            archive = list(rows(d / (stage + ".csv.gz")))
            panel = {(r["rival"], r["seed"], r["side"]) for r in archive}
            assert len(panel) == len(archive) == 1536
            assert all(
                (p, seed, "BW"[side == "B"]) in panel and seed not in dev_seeds
                for p, seed, side in panel
            )
            if i == 0:
                starts = panel
            assert starts == panel
            for peer in peers.values():
                results = Counter(r["result"] for r in archive if r["rival"] == peer)
                assert (results["win"], sum(results.values())) == summary[
                    version, "held_out", i, peer
                ]
                print(
                    "Go",
                    version,
                    stage,
                    peer,
                    f"{results['win']}/512",
                    f"{results['win'] / 512:.1%}",
                )
        for sub, filename, column, i in [
            ("start", "solution.h", "source_sha256", 0),
            ("selected", "solution.h", "source_sha256", selected),
            ("selected", "policy.bin", "weights_sha256", selected),
        ]:
            file = d / sub / filename
            content = file.read_bytes()
            expected = lineage[i][column]
            if content.startswith(b"version https://git-lfs.github.com/spec/v1"):
                assert f"oid sha256:{expected}" in content.decode().splitlines()
            else:
                assert hashlib.sha256(content).hexdigest() == expected


def go_elo():
    pairs = defaultdict(set)
    for row in rows("go/leela.csv.gz"):
        name = row["player"], row["opponent"]
        seed = int(row["seed"]), row["side"]
        assert seed not in pairs[name]
        pairs[name].add(seed)
        assert row["result"] in ("win", "loss", "unresolved")
    assert set(pairs) == {(p, n) for p in (*ENGINES, *PLAYERS) for n in LEELA}
    for (player, net), games in pairs.items():
        assert all((seed, side) in games for seed, _ in games for side in "BW")
        assert len(games) == (256 if player in ("Pachi 500", "GNU Go 10") else 64)
        if player == "6.3 Astra":
            assert games == pairs["6.2 Astra", net]
    with (ROOT / "results/go-elo.csv").open() as f:
        for row, expected in zip(csv.reader(f), report(), strict=True):
            assert row == list(map(str, expected)), row


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so checks are enabled")
    environment()
    vision()
    cifar100()
    go()
    go_elo()
