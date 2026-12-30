"""Extra, post-registration coverage of nibble ordering and non-basis activations."""

from pathlib import Path
import sys, random
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import rt, torch, start, check
from test_relabel import nearest


@torch.no_grad()
def run(board):
    p = rt.Packed(16, 256, 6017, "cpu")
    q = rt.Packed(16, 256, 6017, "cuda")
    torch.manual_seed(6017)
    codes = torch.arange(256, dtype=torch.uint8).repeat(8).view(16, 128)
    scale = torch.tensor([[1, 0, 2**-24, 2**-14]] * 16, dtype=torch.float16)
    p.scales.copy_(scale)
    q.scales.copy_(scale)
    ix = torch.stack([codes & 15, codes >> 4], -1).reshape(16, 256)
    # Select distinct Walsh characters for both nibbles and different groups.
    basis = torch.zeros(4, 256, dtype=torch.bfloat16)
    positions = [1, 18, 128, 247]
    oracle = []
    for i, k in enumerate(positions):
        basis[i, k] = 0.125
        a = k // 64
        row = []
        for j in range(16):
            tot = 0
            for col, code in enumerate(ix[j, 64 * a : 64 * a + 64].tolist()):
                prod = F(rt.GAUSSIAN[code]) * F(float(scale[j, a]))
                tot += (-1) ** ((col & k).bit_count()) * nearest(prod, 11, -14)
            row.append(float(nearest(tot * int(p.signs[k]) / 8, 8, -126) / 8))
        oracle.append(row)
    expected = torch.tensor(oracle, dtype=torch.bfloat16)
    x = torch.randn(4, 256, dtype=torch.bfloat16)
    rng = random.Random(6017)
    errors = [0, 0, 0, 0]
    max_cpu = 0.0
    unpaired = 0
    ids = list(range(16))
    for j, perm in enumerate([ids] + [rng.sample(ids, 16) for _ in range(24)]):
        p.lut[perm] = torch.tensor(rt.GAUSSIAN, dtype=torch.half)
        v = torch.tensor(perm, dtype=torch.uint8)[ix.long()]
        p.packed.copy_(v[:, ::2] | (v[:, 1::2] << 4))
        q.packed.copy_(p.packed)
        q.lut.copy_(p.lut)
        cpu = p(basis)
        y = q(basis.cuda()).cpu()
        r = p(x)
        s = q(x.cuda()).cpu()
        if j == 0:
            ref = r
            gpu = s
        for n, (u, w) in enumerate(
            [(cpu, expected), (y, expected), (r, ref), (s, gpu)]
        ):
            errors[n] += int((u.view(torch.int16) != w.view(torch.int16)).sum())
        if j == 0:
            max_cpu = float((r.float() - s.float()).abs().max())
            unpaired = int((r != s).sum())
    return dict(
        cases=25,
        bits_compared=25 * 64 * 4,
        errors=errors,
        general_cpu_vs_fused_max=max_cpu,
        general_cpu_vs_fused_unequal=unpaired,
    )


if __name__ == "__main__":
    start("mixed", run)
