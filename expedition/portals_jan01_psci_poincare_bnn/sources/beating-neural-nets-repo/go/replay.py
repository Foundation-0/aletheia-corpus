"""Replay the archived games. No engines, network access or weights required."""

import csv
import gzip
from collections import Counter
from pathlib import Path

from arena import judge, score
from referee import Board, KOMI

ROOT = Path(__file__).resolve().parent


def recount(path):
    tally = Counter()
    with gzip.open(path, "rt") as f:
        for row in csv.DictReader(f):
            board = Board()
            for move in map(int, row["moves"].split()):
                board.play(move)
            if row["agreement"] == "unfinished":
                assert row["result"] == "unresolved" and not row["diff"]
            else:
                b, w = board.area()
                diff = b - w - KOMI
                assert diff == float(row["diff"])
                results = [
                    ("B+" if x > 0 else "W+") + str(abs(x))
                    for x in (diff, float(row["peer_diff"]))
                ]
                scored = judge(dict(side=row["side"], scores=results), board)
                assert scored["agreement"] == row["agreement"]
                assert scored["result"] == row["result"]
            tally[row["rival"], row["result"]] += 1
    for peer in ("pachi", "gnu", "kata"):
        w, loss, other = [tally[peer, r] for r in ("win", "loss", "unresolved")]
        assert w + loss + other == 512
        print(path.parent.name, path.name, peer, f"{w}/512 wins, {other} unresolved")


def recount_leela():
    tally = Counter()
    with gzip.open(ROOT / "leela.csv.gz", "rt") as f:
        for row in csv.DictReader(f):
            board = Board()
            for move in map(int, row["moves"].split()):
                board.play(move)
            if row["end"] == "resign":
                assert board.passes < 2 and "BW"[board.ply % 2] != row["side"]
                result = "win"
            elif row["end"] == "unfinished":
                assert board.passes < 2
                result = "unresolved"
            else:
                assert row["end"] == "passes" and board.passes == 2
                b, w = board.area()
                diff = b - w - KOMI
                assert all(
                    score(row[k]) * diff > 0 for k in ("player_score", "opponent_score")
                )
                result = "win" if (diff > 0) == (row["side"] == "B") else "loss"
            assert result == row["result"]
            tally[row["player"], row["opponent"], result] += 1
    for player, net in sorted({(p, n) for p, n, _ in tally}):
        w, loss, other = (tally[player, net, k] for k in ("win", "loss", "unresolved"))
        print(player, net, f"{w}/{w + loss + other} wins, {other} unresolved")


if __name__ == "__main__":
    for version in ("6.2", "6.3"):
        for stage in ("cold", "endpoint"):
            recount(ROOT / version / f"{stage}.csv.gz")
    recount_leela()
