"""Pure PyTorch LoRA, Frobenius projection, and exact-base weight patching."""
from itertools import combinations
import math

import torch
from torch import nn
from torch.nn import functional as functional

from common_e import CFG, DOMAINS, require

PROJECTIONS = (("self_attn", ("q_proj", "k_proj", "v_proj", "o_proj")),
               ("mlp", ("gate_proj", "up_proj", "down_proj")))


class LoRALinear(nn.Module):
    def __init__(self, base, rank, alpha):
        super().__init__()
        self.base = base
        base.requires_grad_(False)
        self.scale = alpha / rank
        self.a = nn.Parameter(torch.empty(rank, base.in_features, device=base.weight.device))
        self.b = nn.Parameter(torch.zeros(base.out_features, rank, device=base.weight.device))
        nn.init.kaiming_uniform_(self.a, a=math.sqrt(5))

    def forward(self, inputs):
        update = functional.linear(functional.linear(inputs.to(self.a.dtype), self.a), self.b)
        return self.base(inputs) + (self.scale * update).to(inputs.dtype)

    def delta(self):
        return self.scale * (self.b @ self.a)


def modules(model):
    for layer_index, layer in enumerate(model.model.layers):
        for branch_index, (branch, projections) in enumerate(PROJECTIONS):
            parent = getattr(layer, branch)
            for projection in projections:
                yield layer_index, branch_index, parent, projection


def install(model, rank, alpha):
    model.requires_grad_(False)
    named = {}
    for layer, branch, parent, name in modules(model):
        original = getattr(parent, name)
        require(isinstance(original, nn.Linear), "expected vanilla linear projection")
        adapter = LoRALinear(original, rank, alpha)
        setattr(parent, name, adapter)
        named[f"{layer}.{branch}.{name}"] = adapter
    return named


def uninstall(model):
    for _, _, parent, name in modules(model):
        adapter = getattr(parent, name)
        require(isinstance(adapter, LoRALinear), "adapter layout drift")
        setattr(parent, name, adapter.base)


def mixing(gram):
    """Rows express norm-preserving orthogonal vectors in the raw basis."""
    require(gram.ndim == 2 and gram.shape[0] == gram.shape[1], "invalid Gram matrix")
    require(torch.isfinite(gram).all().item(), "nonfinite Gram matrix")
    coeff = torch.eye(len(gram), dtype=gram.dtype, device=gram.device)
    unit = []
    for index, row in enumerate(coeff.unbind()):
        norm_squared = gram[index, index]
        require(norm_squared >= 0, "negative raw norm")
        if norm_squared == 0:
            continue
        residual = row.clone()
        for _ in range(2):
            for previous in unit:
                residual = residual - (residual @ gram @ previous) * previous
        remaining = residual @ gram @ residual
        require(remaining > 1e-12 * norm_squared, "linearly dependent nonzero specialist deltas")
        orth = residual / remaining.sqrt()
        unit.append(orth)
        coeff[index] = orth * norm_squared.sqrt()
    check = coeff @ gram @ coeff.T
    off_diagonal = check - torch.diag(check.diag())
    require(off_diagonal.abs().max().item() <= 1e-5
            and torch.allclose(check.diag(), gram.diag(), rtol=1e-9, atol=1e-10),
            "projection failed Frobenius contract")
    return coeff


def dense_projection(deltas):
    flat = torch.stack([delta.flatten().double() for delta in deltas])
    result = mixing(flat @ flat.T) @ flat
    return result.reshape((len(deltas), *deltas[0].shape))


def factor_gram(factors):
    a = [left.double() for left, _ in factors]
    b = [right.double() for _, right in factors]
    values = torch.empty((len(a), len(a)), dtype=torch.float64, device="cpu")
    diagonal = [(i, i) for i in range(len(a))]
    for i, j in [*diagonal, *combinations(range(len(a)), 2)]:
        values[i, j] = values[j, i] = ((b[i].T @ b[j]) * (a[i] @ a[j].T)).sum().cpu()
    return values


class Patcher:
    def __init__(self, model, adapters):
        self.entries = []
        self.scale = CFG["train"]["alpha"] / CFG["train"]["rank"]
        self.current = None
        self.representation = None
        for layer, branch, parent, name in modules(model):
            key = f"{layer}.{branch}.{name}"
            weight = getattr(parent, name).weight
            cpu_factors = [(state[key + ".a"], state[key + ".b"]) for state in adapters]
            gram = factor_gram(cpu_factors[:len(DOMAINS)]) * self.scale**2
            coeff = mixing(gram)
            factors = [(a.to(weight.device, dtype=torch.float32), b.to(weight.device, dtype=torch.float32))
                       for a, b in cpu_factors]
            a = torch.cat([left for left, _ in factors])
            b = torch.cat([right for _, right in factors], dim=1)
            self.entries.append((layer // 4 * 2 + branch, weight, weight.detach().clone(), a, b, coeff))

    @torch.no_grad()
    def apply(self, representation, gains):
        # Unconditional rebuild from W0 for changed band/branches avoids BF16 drift.
        for group, weight, original, left, right, coeff in self.entries:
            start = group * len(DOMAINS)
            selected = tuple(gains[start:start + len(DOMAINS)])
            if self.representation == representation and selected == self.current[start:start + len(DOMAINS)]:
                continue
            if representation == "teacher":
                weight.copy_(original)
                continue
            if representation == "joint":
                factors = (0.0, 0.0, 0.0, 1.0)
            elif representation == "orth":
                factors = (*tuple((torch.tensor(selected, dtype=coeff.dtype) @ coeff).tolist()), 0.0)
            else:
                require(representation == "raw", "unexpected delta representation")
                factors = (*selected, 0.0)
            if not any(factors):
                weight.copy_(original)
                continue
            rank = left.shape[0] // len(factors)
            scalars = torch.tensor(factors, device=left.device, dtype=left.dtype).repeat_interleave(rank)
            weight.copy_(torch.addmm(original.float(), right * scalars, left, alpha=self.scale))
        self.current = tuple(gains)
        self.representation = representation
