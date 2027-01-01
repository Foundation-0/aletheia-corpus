"""Evaluate one-look pen spinning on a fixed-wrist hand in CPU MuJoCo."""

import argparse
from contextlib import nullcontext
from pathlib import Path
from runpy import run_path
from time import monotonic, sleep
from zipfile import is_zipfile

import mujoco
import numpy as np

HERE = Path(__file__).resolve().parent
CONTROL_HZ = 50
TICKS = 60 * CONTROL_HZ


def axis(quat):
    """World direction of the pen's long axis."""
    w, x, y, z = quat.T
    return np.stack(
        (1 - 2 * (y * y + z * z), 2 * (x * y + w * z), 2 * (x * z - w * y)), -1
    )


def drop(m, d, seed):
    rng = np.random.default_rng(seed)
    mujoco.mj_resetData(m, d)
    d.qpos[:22] = 0
    d.qpos[22:25] = rng.uniform([-0.115, -0.015, 0.35], [-0.085, 0.015, 0.65])
    yaw, pitch = rng.uniform([-180.0, -10.0], [180.0, 10.0])
    a, b = np.deg2rad([yaw, -pitch]) * 0.5
    u, v, x, z = np.cos(a), np.sin(a), np.cos(b), np.sin(b)
    d.qpos[25:] = u * x, -v * z, u * z, v * x
    mujoco.mj_forward(m, d)

    # One noisy camera reading in the palm frame, before the first action.
    def wobble(limit):
        q, rot = np.empty(4), np.empty(9)
        vec = rng.normal(size=3)
        mujoco.mju_axisAngle2Quat(
            q, vec / np.linalg.norm(vec), rng.uniform(-limit, limit)
        )
        mujoco.mju_quat2Mat(rot, q)
        return rot.reshape(3, 3)

    palm = d.xmat[1].reshape(3, 3)
    shift = rng.uniform(-0.008, 0.008, 3)
    bias = wobble(0.05)
    pos = (d.qpos[22:25] - d.xpos[1]) @ palm + shift + rng.uniform(-0.002, 0.002, 3)
    direction = wobble(0.015) @ bias @ (axis(d.qpos[25:]) @ palm)
    return [*(np.tanh(pos * 4) * 0.25), *direction]


def evaluate(m, d, friction, player, seed, window):
    static, dynamic, speed = friction
    diff = static - dynamic
    m.dof_frictionloss[:22] = static
    eye = drop(m, d, seed)
    intro, loop = run_path(str(player))["play"](eye)
    targets = np.array([*intro, *loop], dtype=float)
    if (
        not len(loop)
        or targets.shape != (len(intro) + len(loop), 22)
        or not np.isfinite(targets).all()
    ):
        raise ValueError(
            "play(eye) must return an intro and a nonempty loop of 22 finite angles per tick"
        )

    (pen,) = np.flatnonzero(m.geom_bodyid == m.nbody - 1)
    r, half = m.geom_size[pen, :2]
    touched = False
    substeps = round(1 / (CONTROL_HZ * m.opt.timestep))
    trajectory = np.empty((TICKS * substeps + 1, 7))
    trajectory[0] = d.qpos[22:]
    start = monotonic()
    for tick in range(TICKS):
        if window:
            if not window.is_running():
                return None
            sleep(max(0, start + tick / CONTROL_HZ - monotonic()))
            window.sync()
        i = tick if tick < len(intro) else len(intro) + (tick - len(intro)) % len(loop)
        d.ctrl[::2] = targets[i]
        for j in range(substeps):
            m.dof_frictionloss[:22] = dynamic + diff * np.exp(
                -((d.qvel[:22] / speed) ** 2)
            )
            mujoco.mj_step(m, d)
            if d.warning.number.any():
                return False, 0.0
            if not touched:
                c = d.contact
                hand = (m.geom_bodyid[c.geom] != 0).all(axis=1)
                touched = (hand & (c.geom == pen).any(axis=1) & (c.dist <= 0)).any()
            trajectory[substeps * tick + j + 1] = d.qpos[22:]

    if not np.isfinite(trajectory).all():
        return False, 0.0
    x, y, z = axis(trajectory[:, 3:]).T
    bottom = trajectory[:, 2] - r * np.sqrt(np.maximum(0, 1 - z * z)) - half * abs(z)
    # Stop credit at the first floor contact. Reverse motion cancels forward motion.
    hits = np.flatnonzero(bottom <= 0)
    end = hits[0] if len(hits) else len(trajectory)
    line = x[:end] + 1j * y[:end]
    turns = abs((line[:-1].conj() * line[1:]).imag.sum()) / (2 * np.pi)
    return bool(touched and not len(hits) and turns >= 10), turns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", nargs="?", type=Path, default=HERE / "365b.py")
    parser.add_argument(
        "--seed", type=int, default=845230, help="first of consecutive drop seeds"
    )
    parser.add_argument("--trials", type=int, default=128)
    parser.add_argument(
        "--thick", action="store_true", help="use the 17.6 mm pen instead of 16 mm"
    )
    parser.add_argument("--view", action="store_true", help="watch in real time")
    args = parser.parse_args()
    if args.seed < 0 or args.trials < 1:
        parser.error("Use a nonnegative seed and a positive trial count")

    path = HERE / "scene.npz"
    if not is_zipfile(path):
        parser.error("Fetch the scene with git lfs pull -I unitree/scene.npz")
    with np.load(path) as scene:
        model = scene["mjb_thick" if args.thick else "mjb"]
        m = mujoco.MjModel.from_binary_path("hand.mjb", {"hand.mjb": model.tobytes()})
        friction = scene["static"], scene["dynamic"], scene["speed"].item()
    d = mujoco.MjData(m)
    handle = nullcontext()
    if args.view:
        from mujoco import viewer

        drop(m, d, args.seed)
        handle = viewer.launch_passive(m, d)
    wins = 0
    with handle as window:
        if window:
            window.cam.lookat[:] = [-0.07, 0, 0.19]
            window.cam.distance = 0.66
            window.cam.azimuth, window.cam.elevation = 27.0, -54.0
        for seed in range(args.seed, args.seed + args.trials):
            result = evaluate(m, d, friction, args.policy, seed, window)
            if result is None:
                return
            passed, turns = result
            print(
                f"{seed}  {turns:6.2f} effective turns  {'PASS' if passed else 'FAIL'}",
                flush=True,
            )
            wins += passed
    print(f"Passed {wins}/{args.trials} ({wins / args.trials:.1%})")


if __name__ == "__main__":
    main()
