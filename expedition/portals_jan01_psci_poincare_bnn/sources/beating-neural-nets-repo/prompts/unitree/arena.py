"""Batch physics with no task score. Use `with world(n) as sim` on one GPU.

sim.reset() returns the release reading. sim.step(target) advances 20 ms.
sim.q, sim.v and sim.flags are live tensor views. Clone to keep a record.
Set CUDA_VISIBLE_DEVICES before starting a process.
"""

from contextlib import contextmanager
from math import pi
from pathlib import Path

import mujoco
import mujoco_warp as mjw
from mujoco_warp._src import collision_convex
import numpy as np
import torch
import warp as wp

PLANT = Path(__file__).resolve().parent / "plant"


def release(n, device):
    u, v, h, a, b = torch.rand((5, n), device=device, dtype=torch.float32)
    center = torch.stack((-0.115 + 0.03 * u, -0.015 + 0.03 * v, 0.35 + 0.30 * h), 1)
    yaw, pitch = (a - 0.5) * (2 * pi), (b - 0.5) * (pi / 9)
    x, y, z = yaw.cos() * pitch.cos(), yaw.sin() * pitch.cos(), pitch.sin()
    half = 0.5 * torch.atan2(y, x)
    tip = -0.5 * torch.atan2(z, torch.hypot(x, y))
    c, s = half.cos(), half.sin()
    d, t = tip.cos(), tip.sin()
    quat = torch.stack((c * d, -s * t, c * t, s * d), 1)
    return torch.cat((center.new_zeros(n, 22), center, quat), 1)


def shaft(q):
    """World-space unit vector along the pen."""
    w, x, y, z = q[..., 25:].unbind(-1)
    return torch.stack(
        (1 - 2 * (y * y + z * z), 2 * (x * y + w * z), 2 * (x * z - w * y)), -1
    )


def _rotate_randomly(v, bound):
    w, z, a = (2 * torch.rand_like(v) - 1).unbind(-1)
    az = a * pi
    r = (1 - z.square()).clamp_min(0).sqrt()
    axis = torch.stack((r * az.cos(), r * az.sin(), z), -1)
    angle = w[..., None] * bound
    normal = torch.linalg.cross(axis, v)
    return (
        v + angle.sin() * normal + (1 - angle.cos()) * torch.linalg.cross(axis, normal)
    )


class _Camera:
    def __init__(self, model, q):
        d = mujoco.MjData(model)
        mujoco.mj_forward(model, d)
        (palm,) = (
            i
            for i in range(model.nbody)
            if model.body(i).name.endswith("right_palm_link")
        )
        self.origin = q.new_tensor(d.xpos[palm])
        self.basis = q.new_tensor(d.xmat[palm]).reshape(3, 3)

    def __call__(self, q):
        p = (q[..., 22:25] - self.origin) @ self.basis
        v = shaft(q) @ self.basis
        for pos, rot in ((0.008, 0.05), (0.002, 0.015)):
            p.add_((2 * torch.rand_like(p) - 1) * pos)
            v = _rotate_randomly(v, rot)
        return torch.cat((0.25 * torch.tanh(p / 0.25), v), -1)


class _World:
    def __init__(self, n, plant, iterations):
        self.n, self.samples = n, 0
        m = self.cpu = mujoco.MjModel.from_binary_path(str(plant / "scene.mjb"))
        collision_convex.MJ_MAX_EPAHORIZON = 96
        self.model = mjw.put_model(m, batch_sizes={"dof_frictionloss": n})
        if iterations is not None:
            self.model.opt.iterations = iterations
        self.model.opt.warn_overflow &= ~int(mjw.OverflowType.ITERATIONS)
        d = self.data = mjw.make_data(m, n, nconmax=192, nccdmax=64, njmax=512)
        self.q, self.v = wp.to_torch(d.qpos), wp.to_torch(d.qvel)
        self.ctrl = wp.to_torch(d.ctrl)
        self.warm = wp.to_torch(d.qacc_warmstart)
        self.camera = _Camera(m, self.q)
        self.low, self.high = self.q.new_tensor(m.jnt_range[:22]).T
        self.overflow = wp.to_torch(d.overflow)
        self.flags = torch.zeros_like(self.overflow)
        with np.load(plant / "friction.npz") as f:
            self.base = self.q.new_tensor(f["kinetic"])
            self.span = self.q.new_tensor(f["static"]) - self.base
            speed = float(f["speed"])
        friction = wp.to_torch(self.model.dof_frictionloss)[:, :22]

        def tick():
            friction.copy_(self.v[:, :22]).div_(speed).square_().neg_().exp_()
            friction.mul_(self.span).add_(self.base)
            mjw.step(self.model, d)
            self.flags.bitwise_or_(self.overflow)

        self.reset()
        tick()
        with wp.ScopedCapture() as cap:
            for _ in range(4):
                tick()
        self.graph = cap.graph
        self.reset()

    def reset(self, q=None):
        self.q.copy_(release(self.n, self.q.device) if q is None else q)
        for x in (self.v, self.warm, self.ctrl, self.overflow, self.flags):
            x.zero_()
        return self.camera(self.q)

    def step(self, target):
        self.ctrl[:, ::2].copy_(target)
        wp.capture_launch(self.graph)
        self.samples += self.n
        return self.q


@contextmanager
def world(n, plant=PLANT, iterations=None):
    """Default solver settings match the scene. iterations overrides them for development."""
    wp.init()
    device = wp.device_from_torch(torch.device("cuda", torch.cuda.current_device()))
    parent = torch.cuda.current_stream()
    stream = torch.cuda.Stream()
    stream.wait_stream(parent)
    try:
        with (
            wp.ScopedDevice(device),
            torch.cuda.stream(stream),
            wp.ScopedStream(wp.stream_from_torch(stream)),
        ):
            yield _World(n, Path(plant), iterations)
    finally:
        parent.wait_stream(stream)
