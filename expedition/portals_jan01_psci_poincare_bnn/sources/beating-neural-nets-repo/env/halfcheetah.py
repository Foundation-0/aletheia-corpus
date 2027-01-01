"""Compare two fixed policies on the five LBG starts, without online planning."""

import csv
from pathlib import Path

import gymnasium as gym
import numpy as np
from envpool.mujoco.gym.heuristic import HalfCheetah

import lbg_halfcheetah as old


def episode(controller, seed):
    env = gym.make("HalfCheetah-v5")
    try:
        obs, _ = env.reset(seed=seed)
        total = 0.0
        for step in range(1000):
            action = controller(obs[None, :], step)[0]
            assert action.shape == (6,) and np.max(np.abs(action)) <= 1
            obs, r, ended, timeout, _ = env.step(action.astype(np.float32))
            total += float(r)
            if ended or timeout:
                break
        assert step == 999 and timeout
        return total
    finally:
        env.close()


def main():
    new = HalfCheetah()
    rows = [
        (s, old.rollout("asym-pd-cpg", s), episode(new, s)) for s in range(100, 105)
    ]
    print("Old and new means", np.mean(rows, axis=0)[1:])
    Path("runs").mkdir(exist_ok=True)
    with Path("runs/halfcheetah.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["seed", "lbg_asym_pd_cpg", "envpool_1_4_0"])
        writer.writerows(rows)


if __name__ == "__main__":
    main()
