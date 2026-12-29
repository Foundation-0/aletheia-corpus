"""Bind optional learned levels while preserving the base loader on disk."""

import sys
from pathlib import Path
import torch
from safetensors import safe_open


def load(folder):
    folder = Path(folder)
    sys.path.insert(0, str(folder))
    import gemma4_lut4 as rt

    with safe_open(folder / "model.safetensors", framework="pt") as f:
        levels = tuple(f.get_tensor("lut4.levels").tolist())
    default = rt.GAUSSIAN
    try:
        rt.GAUSSIAN = levels
        m = rt.load_packed(folder, "cuda")
    finally:
        rt.GAUSSIAN = default
    modules = sorted(
        (n, p)
        for n, p in m.named_modules()
        if isinstance(p, rt.PackedLinear) and p.signs is not None
    )
    if len(modules) != 95:
        raise ValueError("table count")
    side = folder / "centroids.f16"
    if side.exists():
        tables = (
            torch.frombuffer(bytearray(side.read_bytes()), dtype=torch.half)
            .reshape(95, 16)
            .cuda()
        )
        for (_, p), c in zip(modules, tables, strict=True):
            p.levels = c
    if side.exists() or levels != default:
        # The fused short path contains fixed Gaussian constants. Use the existing
        # expansion kernel for learned tables, also at one to four tokens.
        class Learned(rt.PackedLinear):
            def forward(self, x):
                if x.numel() <= 4 * self.in_features:
                    return torch.nn.functional.linear(
                        x, self.rows(0, self.out_features, x.dtype)
                    )
                return super().forward(x)

        for _, p in modules:
            p.__class__ = Learned
    return m
