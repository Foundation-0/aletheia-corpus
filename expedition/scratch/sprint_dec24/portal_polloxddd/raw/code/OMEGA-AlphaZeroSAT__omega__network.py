"""A sparse, weight-shared policy/value model for the AlphaZeroSAT interface."""

import torch
from torch import nn

from . import DEFAULT_CHUNK
from .cnf import CNF

NEG_INF = 1e32
WIDTH = 16
ROUNDS = 2
CHUNK = DEFAULT_CHUNK


def _aggregate(src, src_ids, dst_ids, degree, chunk):
    """Mean neighbor messages. Bound transient gathered features by chunk * width."""
    result = src.new_zeros((degree.numel(), src.shape[-1]))
    for i in range(0, src_ids.numel(), chunk):
        sl = slice(i, i + chunk)
        result.index_add_(0, dst_ids[sl], src.index_select(0, src_ids[sl]))
    return result.div_(degree.clamp_min(1).unsqueeze(1))


def _pool(state, degree, batch):
    """Exclude padded nodes, including unused DIMACS variables."""
    if batch == 1 and state.shape[0] > 4096:
        # A long FP32 dot product biases the value of repeated components.
        # Accumulate in bounded FP64 blocks without a full FP64 graph copy.
        acc = torch.zeros((1, state.shape[-1]), dtype=torch.float64, device=state.device)
        for i in range(0, state.shape[0], CHUNK):
            sl = slice(i, i + CHUNK)
            block = state[sl] * (degree[sl] > 0).unsqueeze(1)
            acc = acc + block.sum(dim=0, dtype=torch.float64)
        count = (degree > 0).sum().clamp_min(1)
        return (acc / count).to(state.dtype)
    valid = (degree > 0).to(state.dtype).view(batch, 1, -1)
    h = state.view(batch, valid.shape[-1], state.shape[-1])
    return torch.bmm(valid, h).squeeze(1) / valid.sum(-1).clamp_min(1)


def _update(cell, state, messages, chunk, *, paired=False):
    """Update complete nodes in blocks, retaining the original graph for gradients."""

    def compute(sl):
        rows = state[sl]
        if paired:
            other = rows.view(-1, 2, WIDTH).flip(1).flatten(0, 1)
            features = (rows, other, messages[sl])
        else:
            features = (rows, messages[sl])
        return cell(torch.cat(features, dim=1))

    if torch.is_grad_enabled() or state.shape[0] <= chunk:
        return compute(slice(None))
    if paired:
        chunk = max(2, chunk - chunk % 2)
    # All graph-wide messages have already been collected. Each update
    # depends only on its block, including both signs of every variable.
    for i in range(0, state.shape[0], chunk):
        sl = slice(i, i + chunk)
        state[sl] = compute(sl)
    return state


class SparseAZNet(nn.Module):
    """Literal/clause message passing with the original interleaved action order.

    max_clause and max_var are accepted for the legacy MODELS factory only.
    They never enter a parameter shape. No formula is split into subproblems.
    """

    def __init__(self, max_clause=None, max_var=None, *, chunk=CHUNK):
        super().__init__()
        if chunk <= 0:
            raise ValueError("chunk must be positive")
        self.chunk = chunk
        h = WIDTH
        self.literal_in = nn.Sequential(nn.Linear(2, h), nn.SiLU(inplace=True))
        self.clause_in = nn.Sequential(nn.Linear(1, h), nn.SiLU(inplace=True))
        self.clause_update = nn.Sequential(nn.Linear(2 * h, h), nn.SiLU())
        self.literal_update = nn.Sequential(nn.Linear(3 * h, h), nn.SiLU())
        self.policy = nn.Linear(h, 1)
        self.value = nn.Sequential(nn.Linear(2 * h, h), nn.SiLU(), nn.Linear(h, 1), nn.Tanh())

    @property
    def trainable_parameters(self):
        return sum(p.numel() for p in self.parameters() if p.requires_grad)

    def _edges(self, x):
        if isinstance(x, CNF):
            device = self.policy.weight.device
            signed = torch.as_tensor(x.literals, device=device)
            literal = ((signed.abs() - 1) * 2 + (signed < 0)).long()
            sizes = torch.as_tensor(x.offsets, device=device).diff()
            clause = torch.arange(x.nclauses, device=device).repeat_interleave(
                sizes, output_size=x.occurrences
            )
            return 1, x.nvars, literal, clause, sizes.float()

        # Only the original, small self-play environment uses NHWC tensors.
        if x.ndim != 4 or x.shape[-1] != 2 or x.shape[0] == 0:
            raise ValueError("expected a CNF or a nonempty [B, clauses, variables, 2] tensor")
        b, m, n, _ = x.shape
        sample, row, var, sign = x.nonzero(as_tuple=True)
        literal = (sample * n + var) * 2 + sign
        clause = sample * m + row
        return b, n, literal, clause, torch.bincount(clause, minlength=b * m).float()

    def forward(self, x):
        b, n, li, ci, cd = self._edges(x)
        ld = torch.bincount(li, minlength=2 * b * n).float()
        # Adjacent rows are opposite signs of the same variable.
        d = ld.log1p().view(-1, 2)
        features = torch.stack((d, d.flip(1)), dim=2).flatten(0, 1)
        lstate = self.literal_in(features)
        cstate = self.clause_in(cd.log1p().unsqueeze(1))
        del d, features
        block = self.chunk
        for _ in range(ROUNDS):
            cm = _aggregate(lstate, li, ci, cd, block)
            cstate = _update(self.clause_update, cstate, cm, block)
            del cm
            lm = _aggregate(cstate, ci, li, ld, block)
            lstate = _update(self.literal_update, lstate, lm, block, paired=True)
            del lm
        logits = self.policy(lstate).view(b, 2 * n)
        logits = logits.masked_fill(ld.view(b, 2 * n) == 0, -NEG_INF)
        pooled = torch.cat((_pool(lstate, ld, b), _pool(cstate, cd, b)), dim=1)
        return logits, self.value(pooled).squeeze(1)
