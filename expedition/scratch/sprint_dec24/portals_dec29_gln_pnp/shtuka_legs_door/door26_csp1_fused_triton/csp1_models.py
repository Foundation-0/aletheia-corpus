"""Parameter-matched Door 26 models, sharing the original Door 23 primitives."""
import math
from pathlib import Path
import sys

import torch
from torch import nn
from torch.nn.attention import SDPBackend, sdpa_kernel
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parent
D23 = ROOT.parent / 'door23_shtuka_stage2_real_lm_mqar'
sys.path.insert(0, str(D23))
from shtuka_stage2_models import (Attention, Bank, Dense, D, DEPTH, HEADS, LOCAL,
                                  VOCAB, WINDOW, calibrate, count, gauge, unit)
from triton_csp1_scan import csp1_scan, diag_scan

PURE, HYBRID, ROPE, DIAG, UNIT = ARMS = (
    'CSp1_LogDet_Pure', 'CSp1_LogDet_Hybrid', 'Control_RoPE_Transformer',
    'Control_DiagLinearSSM', 'Control_UnitarySU2')
GATED = (PURE, HYBRID)
QUAT = (*GATED, UNIT)
TARGET = 139584
SPEED = (128, 512, 1024, 2048)


def width(arm, group):
    return 192 + 81*group - 64*(arm == HYBRID) - 5*(arm in GATED)


class Transport(Bank):
    """Door 23 uses h_t = h_{t-1} q_t + v_t. Scan its conjugate.

    Fold conjugation into the two small weight matrices. The incoming
    calibration is identical to Door 23 and never sees a sequence statistic.
    """
    def __init__(self, gated):
        super().__init__(HEADS, calibrated=True)
        self.register_buffer('sign', torch.tensor([1., -1., -1., -1.]).repeat(HEADS),
                             persistent=False)
        self.alpha = nn.Linear(D, HEADS) if gated else None
        if gated:
            nn.init.constant_(self.alpha.bias, 2.)

    def forward(self, x):
        q, v, r = self.incoming.weight.chunk(3)
        s = self.sign[:, None]
        weight = torch.cat((calibrate(q)*s, v*s, r))
        q, v, r = F.linear(x, weight).chunk(3, -1)
        a = unit(q.unflatten(-1, (HEADS, 4)))
        if self.alpha is not None:
            a = a * self.alpha(x).sigmoid().unsqueeze(-1)
        h = csp1_scan(a, v.unflatten(-1, (HEADS, 4))).flatten(-2)
        scale = torch.arange(1, x.size(1)+1, device=x.device, dtype=x.dtype).rsqrt()
        return F.linear(h * scale[None, :, None] * r.sigmoid(), self.outgoing.weight*self.sign)


class Block(nn.Module):
    def __init__(self, arm, group):
        super().__init__()
        self.arm = arm
        self.norm1, self.norm2 = nn.RMSNorm(D, eps=1e-5), nn.RMSNorm(D, eps=1e-5)
        if arm in QUAT:
            self.banks = nn.ModuleList([Transport(arm in GATED)])
        if arm in (HYBRID, ROPE):
            self.attention = Attention(arm == HYBRID)
        if arm == DIAG:
            self.inp, self.out = Dense(D, 3*D), Dense(D, D)
        f = width(arm, group)
        self.up, self.down = Dense(D, 2*f), Dense(f, D)

    def forward(self, x):
        t = self.norm1(x)
        if self.arm == ROPE:
            mix = self.attention(t)
        elif self.arm == DIAG:
            a, b, r = self.inp(t).chunk(3, -1)
            mix = self.out(diag_scan(a.sigmoid(), b) * r.sigmoid())
        else:
            mix = self.banks[0](t)
            if self.arm == HYBRID:
                mix = mix + self.attention(t)
        x = x + mix
        u, v = self.up(self.norm2(x)).chunk(2, -1)
        return x + self.down(F.silu(u)*v)


class Model(nn.Module):
    """Same two-block core for bytes and words. Only adapters and FF budgets differ."""
    def __init__(self, arm, group=False):
        super().__init__()
        if arm not in ARMS:
            raise ValueError('unknown arm')
        self.arm, self.group = arm, group
        self.embed = Dense(4, D) if group else nn.Embedding(VOCAB, D)
        self.blocks = nn.ModuleList(Block(arm, group) for _ in range(DEPTH))
        self.norm = nn.RMSNorm(D, eps=1e-5)
        self.output = Dense(D, 24 if group else VOCAB)

    def forward(self, inputs):
        x = self.embed(inputs)
        if self.arm == ROPE and x.is_cuda:
            # No quadratic math-SDPA fallback in the timed control.
            with sdpa_kernel([SDPBackend.EFFICIENT_ATTENTION, SDPBackend.FLASH_ATTENTION]):
                for block in self.blocks:
                    x = block(x)
        else:
            for block in self.blocks:
                x = block(x)
        if self.group:
            x = x[:, -1]
        return self.output(self.norm(x))


def fresh(arm, seed, device='cpu', group=False):
    torch.random.default_generator.manual_seed(seed)
    return Model(arm, group).to(device)


def audit(arm, n):
    """Logical byte forward FLOPs for one sequence. See preregistration for conventions."""
    gated, quat = arm in GATED, arm in QUAT
    f = width(arm, False)
    at = D if arm == ROPE else LOCAL if arm == HYBRID else 0
    pairs = n*n if arm == ROPE else math.ceil(n/WINDOW)*WINDOW*(2*WINDOW-1)
    projections = 4*D + 3*f + gated*HEADS + (4*LOCAL if arm == HYBRID else 0)
    # One affine update at each token. Physical parallel scans do additional work.
    recurrence = 32*HEADS if quat else 2*D if arm == DIAG else 0
    work = dict(
        logits=2*n*D*VOCAB,
        projections=DEPTH*2*n*D*projections,
        attention=DEPTH*(4*at + 5*(at//16))*pairs,
        scan=DEPTH*n*recurrence,
        gauge=DEPTH*HEADS*(64*D+16+30+64) if quat else 0,
        rotations=DEPTH*6*n*D if arm == ROPE else 0,
        normalization=(2*DEPTH+1)*n*(4*D+3),
        residual_swiglu=DEPTH*n*(2*D + 3*f + (D if arm == HYBRID else 0)),
        gates=DEPTH*n*((24*HEADS+4*D+1+6*gated*HEADS) if quat else 3*D if arm == DIAG else 0),
    )
    return dict(modeled_forward_flops=sum(work.values()), components=work)


def architecture_table():
    result = {}
    for arm in ARMS:
        result[arm] = dict(parameters=count(Model(arm)), group_parameters=count(Model(arm, True)),
                           ff=width(arm, False), group_ff=width(arm, True),
                           lengths={str(n):audit(arm, n) for n in SPEED})
    sizes = [r[k] for r in result.values() for k in ('parameters', 'group_parameters')]
    if max(abs(p-TARGET) for p in sizes) > TARGET*.005 or max(sizes)/min(sizes) > 1.005:
        raise ValueError('parameter matching failed')
    return result
