"""Evaluate the fixed policies on the EnvPool 1.4.0 v5 starts in the article."""

import argparse
import csv
import hashlib
from pathlib import Path
from statistics import mean

ROOT = Path(__file__).resolve().parents[1]

# These five revisions each contain two distinct policies differing only in
# filename case. Pin the LFS objects updated in the cited Minari commits.
SB3_PINS = {
    "de5978d34b0118341df2b0a30232c5d2bfcb148e": (
        "ant-v5-SAC-medium.zip",
        "dea0e6dbb847776ac9e91dc8b7df5ba975742924eb55831d2da08a0abc786ca2",
    ),
    "bff2655df9e6bfcafa9edb1aa88cf1541f9ee3af": (
        "hopper-v5-SAC-expert.zip",
        "fe8756a08c8865fecbd7e6533f2243696b558a4cf3387455d313353a7623b49e",
    ),
    "3e103602f3fba3500ee6f21d762c0ff3e94892ff": (
        "pusher-v5-SAC-expert.zip",
        "6a2a51ddc1f2539aaa779bb7390c3022a0e42effc096962ee2bdaa1fb74f37b3",
    ),
    "ad8fadfbe3ab40ce9c1bae5b33641041056b3090": (
        "reacher-v5-SAC-expert.zip",
        "eb678ab475d09542a027b34d603a60fa9f855af80e7ac8a2b9039f00fe428468",
    ),
    "2b0ab400beed313a86d84bd82a6e120aa89a61e3": (
        "walker2d-v5-SAC-expert.zip",
        "1aa916f8baa4d1ff8a2f03e76acef5d44cdba60a4ab0b4337dda2aa55135c0a6",
    ),
}


def comparison(row):
    import torch
    from huggingface_hub import HfApi, hf_hub_download
    from sb3_contrib import TQC
    from stable_baselines3 import SAC

    repo, revision = row["checkpoint_url"].split("huggingface.co/")[1].split("/tree/")
    pin = SB3_PINS.get(revision)
    archives = [
        item
        for item in HfApi().list_repo_files(repo, revision=revision)
        if item.endswith(".zip") and (pin is None or item == pin[0])
    ]
    if len(archives) != 1:
        raise ValueError(
            f"Expected one SB3 archive at {row['checkpoint_url']}, got {archives}"
        )
    path = hf_hub_download(repo, archives[0], revision=revision)
    if pin and hashlib.sha256(Path(path).read_bytes()).hexdigest() != pin[1]:
        raise ValueError(f"Unexpected SB3 archive contents for {archives[0]} at {revision}")
    cls = TQC if row["nn_method"] == "TQC" else SAC
    torch.set_num_threads(1)
    policy = cls.load(path, device="cpu")

    def act(obs, step):
        if row["task"] == "HumanoidStandup-v5":
            obs = obs[:, :45]
        return policy.predict(obs, deterministic=True)[0]

    return act


def main():
    with (ROOT / "results/mujoco11.csv").open() as f:
        tasks = {row["task"]: row for row in csv.DictReader(f)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "task",
        choices=["all11", *tasks],
        metavar="TASK",
        help="all11 or one of " + ", ".join(tasks),
    )
    parser.add_argument("--episodes", type=int, default=256)
    parser.add_argument(
        "--nn",
        action="store_true",
        help="Also load the pinned Farama Minari SB3 checkpoints",
    )
    args = parser.parse_args()
    if not 1 <= args.episodes <= 256:
        parser.error("--episodes must be between 1 and 256")
    from envpool.mujoco.gym import heuristic

    with (ROOT / "results/mujoco-episodes.csv").open() as f:
        recorded = {
            (r["task"], int(r["seed"])): (
                float(r["score"]),
                int(r["steps"]),
                r["outcome"],
            )
            for r in csv.DictReader(f)
        }
    seeds = range(60_040_000, 60_040_000 + args.episodes)
    selected = tasks if args.task == "all11" else [args.task]
    for name in selected:
        task = getattr(heuristic, name.removesuffix("-v5"))()
        hl = task.evaluate(seeds)
        assert [r.seed for r in hl] == list(seeds)
        matches = sum(
            (r.score, r.steps, r.outcome) == recorded[name, r.seed] for r in hl
        )
        nn = task.evaluate(seeds, policy=comparison(tasks[name])) if args.nn else None
        if nn:
            assert [r.seed for r in nn] == [r.seed for r in hl]
        print(
            name,
            "n",
            len(hl),
            "HL",
            mean(r.score for r in hl),
            f"({matches}/{len(hl)} exact replays)",
            "NN",
            mean(r.score for r in nn) if nn else "omitted",
            flush=True,
        )


if __name__ == "__main__":
    main()
