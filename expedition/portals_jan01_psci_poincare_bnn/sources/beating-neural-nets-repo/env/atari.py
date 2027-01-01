"""Score individual Atari games on the 31 starts used in the article."""

import argparse
import csv
from itertools import count
from pathlib import Path
from statistics import mean

import ale_py
import gymnasium as gym
from envpool.atari.heuristic import GAMES
from gymnasium import wrappers

gym.register_envs(ale_py)
LIMIT = 108_000
RESULTS = Path(__file__).resolve().parents[1] / "results"
with (RESULTS / "atari-openings.csv").open() as f:
    SEEDS = {
        (r["game"].lower(), r["input"] == "Raw", int(r["noops"])): int(r["seed"])
        for r in csv.DictReader(f)
    }
IDS = {
    name.lower(): name
    for name in gym.registry
    if name.startswith("ALE/") or name.endswith("NoFrameskip-v4")
}
TASKS = {cls.task.removesuffix("-v5").lower(): cls for cls in GAMES}


class Opening(gym.Wrapper):
    """Count the wait, any points from it, and the ROM's own reset frames."""

    def reset(self, **kwargs):
        obs, info = super().reset(**kwargs)
        self.points = 0.0
        for _ in range(self.noops):
            obs, reward, end, cap, info = self.step(0)
            self.points += reward
            if end or cap:
                raise ValueError("Game ended during the opening")
        return obs, info

    def step(self, action):
        obs, reward, end, cap, info = self.env.step(action)
        return obs, reward, end, cap or info["episode_frame_number"] >= LIMIT, info


def score(game, noops, *, raw=False):
    player = TASKS[game.lower()](raw=raw)
    choose = player.start()
    with gym.make(
        IDS.get(game.lower() + "noframeskip-v4", IDS["ale/" + player.task.lower()]),
        frameskip=1,
        repeat_action_probability=0.0,
        max_num_frames_per_episode=0,
        max_episode_steps=-1,
        full_action_space=True,
        **{k: v for k, v in player.env_options.items() if k in ("mode", "difficulty")},
    ) as env:
        names = env.unwrapped.get_action_meanings()
        buttons = [names.index(ale_py.Action(b).name) for b in player.actions]
        opening = Opening(env)
        opening.noops = noops
        game_env = opening
        if not raw:
            game_env = wrappers.FrameStackObservation(
                wrappers.AtariPreprocessing(opening, noop_max=0), 4
            )
        obs, _ = game_env.reset(seed=SEEDS[game.lower(), raw, noops])
        total = opening.points
        for step in count():
            action = choose(obs.transpose(2, 0, 1) if raw else obs, step)
            obs, reward, end, cap, _ = game_env.step(buttons[action])
            total += reward
            if end or cap:
                return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", help="e.g. Breakout, Pong, or all57")
    parser.add_argument("--raw", action="store_true", help="act on every RGB frame")
    parser.add_argument("--noops", type=int, choices=range(31), help="one opening only")
    args = parser.parse_args()
    games = [args.game]
    if args.game == "all57":
        if args.raw:
            parser.error("--raw requires a single game with an RGB policy")
        with (RESULTS / "atari57.csv").open() as f:
            games = [row["game"] for row in csv.DictReader(f)]
    starts = range(31) if args.noops is None else [args.noops]
    for game in games:
        if game.lower() not in TASKS:
            parser.error(f"Unknown game {game}")
        if args.raw and not TASKS[game.lower()].supports_raw:
            parser.error(f"No RGB policy for {game}")
        scores = []
        for start in starts:
            scores.append(score(game, start, raw=args.raw))
            print(game, start, scores[-1], flush=True)
        print(game, "mean", mean(scores), flush=True)


if __name__ == "__main__":
    main()
