"""Optional offline CPU comparison with direct dense penalty matrices."""

import os, sys
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("HF_HUB_CACHE", ".")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
import ridge


def dense(gram, cross, a, eta):
    g = len(cross)
    tau = gram.sum()
    ones = torch.ones_like(cross)
    if eta is None:
        if a is None:
            return torch.zeros_like(cross)
        return ones * (cross.sum() / (tau * (1 + a)))
    ident = torch.eye(g, dtype=gram.dtype)
    mean = torch.outer(ones, ones) / g
    q = gram + tau / g * (eta * (ident - mean) + (a or 0) * mean)
    if a is not None:
        return torch.linalg.solve(q, cross)
    # Lagrange multiplier for the fixed zero-mean solution.
    system = gram.new_zeros((g + 1, g + 1))
    system[:g, :g] = q
    system[g, :g] = system[:g, g] = ones
    return torch.linalg.solve(system, torch.cat([cross, cross.new_zeros(1)]))[:g]


def main():
    torch.manual_seed(31)
    peak = 0
    for g in [48, 192]:
        z = torch.randn(2 * g, g, dtype=torch.double)
        y = torch.randn(2 * g, dtype=torch.double)
        gram = z.T @ z
        cross = z.T @ y
        observed = ridge.solve(gram[None], cross[None])[0]
        expected = torch.stack([dense(gram, cross, a, e) for a, e in ridge.grid(g)], 1)
        torch.testing.assert_close(observed, expected, rtol=1e-10, atol=1e-12)
        peak = max(peak, float((observed - expected).abs().max()))
    print("24 dense solutions, maximum absolute difference", peak)


if __name__ == "__main__":
    main()
