"""Row-vector LogDet whitening, sparse frozen transport and learnable SU(2) heads."""
import math

import torch
from torch import nn


def descriptor(factor, eps=1e-3):
    """Strictly positive descriptor. Transport the regularizer with A."""
    if eps <= 0:
        raise ValueError("positive regularization required")
    return factor @ factor.mT + eps * torch.eye(
        factor.size(-2), dtype=factor.dtype, device=factor.device)


def whitening(a):
    """A = C C^T, W = C^-T. X W gives the isometric row coordinates."""
    c = torch.linalg.cholesky(a)
    identity = torch.eye(c.size(-1), device=c.device, dtype=c.dtype)
    return torch.linalg.solve_triangular(c.mT, identity.expand_as(c), upper=True)


def logdet_metric(a):
    """Unique stationary point of tr(A H) - log det H for SPD A."""
    w = whitening(a)
    return w @ w.mT


def unit_quaternion(q):
    """Normalize one head at a time. The zero vector maps to the identity."""
    length = torch.linalg.vector_norm(q, dim=-1, keepdim=True)
    zero = length == 0
    identity = torch.zeros_like(q)
    identity[..., 0] = 1
    return torch.where(zero, identity, q / length.masked_fill(zero, 1))


def rotor(q):
    """Right action x -> x q for unit q, in scalar-first real coordinates."""
    w, i, j, k = q.unbind(-1)
    return torch.stack((w, i, j, k, -i, w, -k, j, -j, k, w, -i, -k, -j, i, w),
                       dim=-1).unflatten(-1, (4, 4))


def relative_transport(value, source, target):
    """Frozen value path only, before any stochastic mixing or projection."""
    return (value.unsqueeze(-2) @ (source.mT @ target)).squeeze(-2)


def schedule(length, stride=4):
    if stride <= 0 or length < 1:
        raise ValueError("positive length and stride required")
    return tuple(range(1, length + 1, stride))


def apply_legs(z, gates, *, reverse=False, trace=False):
    """Shared gates [K,H,4,4] on rows [B,4H]. Trace includes the initial state."""
    if z.ndim != 2 or gates.ndim != 4 or gates.shape[1:] != (z.size(1)//4, 4, 4):
        raise ValueError("incompatible state and tape")
    state = z.unflatten(-1, (-1, 4)).transpose(0, 1)
    states = [state] if trace else None
    tape = gates.unbind(0)
    if reverse:
        tape = reversed(tape)
    for gate in tape:
        state = torch.bmm(state, gate.mT if reverse else gate)
        if trace:
            states.append(state)
    if trace:
        return torch.stack(states).transpose(1, 2).flatten(2)
    return state.transpose(0, 1).reshape_as(z)


def rollout(x, a, gates, length, legs=None, *, frame=None, trace=False):
    """Whiten once, skip silent bands and return the payload in the working frame.

    With trace=True the row at physical step t has index bisect_right(legs, t).
    A supplied orthogonal frame maps the reference basis to the local basis.
    """
    legs = schedule(length) if legs is None else tuple(legs)
    if (length < 1 or len(legs) != len(gates)
            or any(not 1 <= t <= length for t in legs)
            or any(i >= j for i, j in zip(legs, legs[1:]))):
        raise ValueError("expected one gate per strictly increasing leg")
    z = x if a is None else x @ whitening(a)
    if frame is not None:
        z = z @ frame.mT
    y = apply_legs(z, gates, trace=trace)
    return y if frame is None else y @ frame


def pair_reduce(values, combine):
    """Ordered tree. At lengths divisible by four, levels 1-2 compile each leg."""
    if values.size(1) == 0:
        raise ValueError("nonempty sequence required")
    while values.size(1) > 1:
        n = values.size(1)
        merged = combine(values[:, :n-1:2], values[:, 1::2])
        values = torch.cat((merged, values[:, -1:]), dim=1) if n % 2 else merged
    return values[:, 0]


class HeadBank(nn.Module):
    """Each bank owns its statistics and projection. No old parameter is resized."""
    def __init__(self, heads, classes, born=False):
        super().__init__()
        if heads < 1:
            raise ValueError("empty bank")
        self.heads = heads
        self.incoming = nn.Parameter(torch.eye(4).expand(heads, 4, 4)
                                     + 0.12 * torch.randn(heads, 4, 4))
        self.outgoing = nn.Linear(4*heads, classes, bias=False)
        if born:
            nn.init.zeros_(self.outgoing.weight)

    def actions(self, tokens):
        # The metric is local to a head and independent of batch/sequence statistics.
        weight = self.incoming
        w = whitening(descriptor(weight.mT))
        projection = (weight @ w).transpose(0, 1).reshape(4, -1)
        return unit_quaternion((tokens @ projection).unflatten(-1, (self.heads, 4)))

    def features(self, tokens):
        matrices = rotor(self.actions(tokens))
        product = pair_reduce(matrices, torch.matmul)
        # Transport the unit scalar value from frame I to the word frame.
        return product[..., 0, :]

    def forward(self, tokens):
        return self.outgoing(self.features(tokens).flatten(1))


class ShtukaLogDetSU2Block(nn.Module):
    """Trainable word readout and the direct frozen-value rollout interface."""
    rollout = staticmethod(rollout)

    def __init__(self, heads=4, classes=24):
        super().__init__()
        self.banks = nn.ModuleList([HeadBank(heads, classes)])
        self.bias = nn.Parameter(torch.zeros(classes))

    @property
    def heads(self):
        return sum(bank.heads for bank in self.banks)

    def forward(self, tokens):
        logits = self.banks[0](tokens) + self.bias
        for bank in self.banks[1:]:
            logits = logits + bank(tokens)
        return logits

    def expand_width_zero_shock(self, new_heads):
        """Append O(1) incoming features and zero outgoing weights. Return new bank."""
        if new_heads <= self.heads:
            raise ValueError("expansion must increase width")
        bank = HeadBank(new_heads - self.heads, self.bias.numel(), born=True)
        self.banks.append(bank.to(self.bias).train(self.training))
        return bank

    @staticmethod
    def set_birth_lr(optimizer, step, total, birth, peak, differential):
        """Use with add_param_group({'params': bank.parameters(), 'born': True})."""
        for group in optimizer.param_groups:
            start = birth if differential and group.get("born", False) else 0
            phase = (step - start) / (total - start)
            group["lr"] = peak * (1 + math.cos(math.pi * phase)) / 2
