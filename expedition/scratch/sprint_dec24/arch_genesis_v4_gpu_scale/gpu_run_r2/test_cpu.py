"""CPU cross-checks of the R2 ordering, integer fast path and mask verifier."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from cdqi_1m_sparse import exact_peaks
from cdqi_1m_protocol import require
from wd import Index, fast_peaks, pca_order, check_exact

torch.set_num_threads(1)
torch.manual_seed(123)
for n in (64, 1024):
    q = torch.randn(4, 32)
    keys = torch.randn(4, n, 32)
    vals = torch.randn_like(keys)
    bias = torch.randn(4, n)
    anchor = torch.randn(4)
    idx = Index(keys, vals, bias)
    require(torch.equal(Index(keys, -vals, bias * 1000).order, idx.order), "metadata dependence")
    mask, upper, lower, pivot = idx.screen(q, anchor)
    require(check_exact(idx, q, anchor, mask, upper, lower, pivot)["violations"] == 0, "valid screen")
    require(check_exact(idx, q, anchor, ~mask, upper, lower, pivot)["violations"] > 0, "corrupt mask")
    for h in range(4):
        for scale in (1.0, 2.0**-60, 2.0**22):
            a = q[h].clone()
            a[0] *= scale
            args = (a, idx.k[h], idx.bias[h])
            require(fast_peaks(*args) == exact_peaks(*args), "dyadic mismatch")
    # Rank-one, dominant coordinate away from the first.
    line = torch.zeros_like(keys)
    line[:, :, 11] = torch.rand(4, n)
    perm = pca_order(line)
    proj = line[:, :, 11].gather(1, perm).view(4, -1, 16)
    require(bool((proj.amax(2)[:, :-1] <= proj.amin(2)[:, 1:]).all()), "principal split")
print("PASS")
