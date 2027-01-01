"""Operator only. Evaluate one new Go candidate and return three win rates."""

import argparse
import json
from pathlib import Path

import arena
from match import check_network, play_pairs, seed_panels


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("version", choices=["6.2", "6.3"])
    p.add_argument("round", help="0 to 300, or final for the frozen candidate")
    p.add_argument("player", type=Path)
    p.add_argument("--policy", type=Path)
    p.add_argument("--network", type=Path, default=Path(arena.NET))
    args = p.parse_args()
    if args.round != "final" and args.round not in map(str, range(301)):
        p.error("Choose a round from 0 to 300 or final")

    check_network(p, args.network)
    panels = seed_panels(args.version, args.round)
    rates = {}
    for peer, seeds in panels.items():
        games = play_pairs(
            peer, seeds, args.network, args.player.resolve(), args.policy
        )
        rates[peer] = sum(row["result"] == "win" for row in games) / (2 * len(seeds))
    print(json.dumps(rates))


if __name__ == "__main__":
    main()
