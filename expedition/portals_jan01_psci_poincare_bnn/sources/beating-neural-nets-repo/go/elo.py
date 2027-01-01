"""Compute performance Elo from the recorded games. No training or engines needed."""

import csv
import gzip
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Go AI Ratings, Leela Zero 0.17 at 100 playouts. See REPRODUCE.md.
LEELA = {"Leela Zero #43": 1418, "Leela Zero #57": 1837}
ENGINES = ("Pachi 500", "GNU Go 10", "KataGo S65M")
PLAYERS = ("6.3 Astra", "6.2 Astra")


def performance(wins, games, ratings):
    """Find the Elo that predicts the observed score against equal-sized panels."""
    if wins == 0 or wins == games:
        return None
    lo, hi = -5000, 5000
    for _ in range(50):
        mid = (lo + hi) / 2
        expected = sum(1 / (1 + 10 ** ((r - mid) / 400)) for r in ratings)
        if expected / len(ratings) < wins / games:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def report():
    yield (
        "author",
        "opponent",
        "evaluation",
        "round",
        "wins",
        "games",
        "opponent_elo",
        "elo",
    )
    ratings = LEELA.copy()

    def panel(player, opponents, label, scores, stage, step=""):
        # Keep full precision for calibration. Round only the exported estimates.
        assert len({scores[name][1] for name in opponents}) == 1
        for name in (*opponents, label):
            group = opponents if name == label else (name,)
            wins = sum(scores[k][0] for k in group)
            games = sum(scores[k][1] for k in group)
            elo = performance(wins, games, [ratings[k] for k in group])
            if stage == "calibration" and name == label:
                ratings[player] = elo
            ref = round(ratings[name]) if name in ratings else ""
            yield (
                player,
                name,
                stage,
                step,
                wins,
                games,
                ref,
                "" if elo is None else round(elo),
            )

    tests = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    with gzip.open(ROOT / "go/leela.csv.gz", "rt") as f:
        for row in csv.DictReader(f):
            tally = tests[row["player"]][row["opponent"]]
            tally[0] += row["result"] == "win"
            tally[1] += 1
    for player in (*ENGINES, *PLAYERS):
        stage = "calibration" if player in ENGINES else "supplemental"
        yield from panel(player, LEELA, "Leela Zero", tests[player], stage)

    with (ROOT / "results/go-direct.csv").open() as f:
        direct = {
            r["opponent"]: (int(r["wins"]), int(r["games"])) for r in csv.DictReader(f)
        }
    yield from panel("6.3 Astra", ENGINES, "All three", direct, "direct")

    with (ROOT / "results/go.csv").open() as f:
        games = {
            (r["author"], r["evaluation"], int(r["round"]), r["opponent"]): (
                int(r["wins"]),
                int(r["games"]),
            )
            for r in csv.DictReader(f)
        }
    for player in PLAYERS:
        for step in range(301):
            # Pool games before inverting. Round zero is never part of a later window.
            window = range(max(1, step - 9), step + 1) if step else [0]
            scores = {}
            for engine in ENGINES:
                pairs = [games[player, "development", i, engine] for i in window]
                scores[engine] = tuple(map(sum, zip(*pairs)))
            yield from panel(player, ENGINES, "All three", scores, "trailing_10", step)
        for step in (0, 300):
            scores = {k: games[player, "held_out", step, k] for k in ENGINES}
            yield from panel(player, ENGINES, "All three", scores, "held_out", step)


if __name__ == "__main__":
    csv.writer(sys.stdout, lineterminator="\n").writerows(report())
