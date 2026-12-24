import torch as t
from torch import nn
from torch.nn import functional as F
from torch.nn.attention import SDPBackend, sdpa_kernel

from ops import boundary, decay, delta, ridge


def flash(q, k, v, scale=None):
    with sdpa_kernel(SDPBackend.FLASH_ATTENTION):
        return F.scaled_dot_product_attention(
            q.bfloat16(), k.bfloat16(), v.bfloat16(), is_causal=True, scale=scale
        ).float()


def local(q, k, v, mask):
    # One query tile per 128 rows with 512 preceding rows, including left padding.
    b, h, n, d = q.shape

    def blocks(x):
        return (
            F.pad(x.bfloat16(), (0, 0, 512, 0))
            .unfold(2, 640, 128)
            .transpose(-1, -2)
            .reshape(b * h * n // 128, 1, 640, d)
        )

    qb = q.bfloat16().reshape(b * h * n // 128, 1, 128, d)
    out = F.scaled_dot_product_attention(qb, blocks(k), blocks(v), attn_mask=mask)
    return out.reshape(b, h, n, d).float()


class MLP(nn.Module):
    def __init__(self, width=192, inner=896):
        super().__init__()
        self.ff = nn.Sequential(
            nn.LayerNorm(width),
            nn.Linear(width, inner),
            nn.GELU(),
            nn.Linear(inner, width),
        )

    def forward(self, x):
        return x + self.ff(x)


def rotate(x, rot):
    a, b = x.chunk(2, dim=-1)
    c, s = rot
    return t.cat([c * a - s * b, s * a + c * b], dim=-1)


def window_mask(n, batch):
    query = t.arange(n).view(-1, 128, 1)
    key = t.arange(640)[None, None, :] + 128 * t.arange(n // 128)[:, None, None] - 512
    valid = (key >= 0) & (key <= query) & (query - key < 512)
    return (
        t.zeros_like(valid, dtype=t.bfloat16)
        .masked_fill_(~valid, -t.inf)
        .repeat(batch * 3, 1, 1)
        .unsqueeze(1)
    )


def heads(x):
    return x.unflatten(-1, (3, 64)).transpose(1, 2).float()


class Projection(nn.Module):
    """LM uses standard QKV. MQAR uses tied content addresses and residual-stream values."""

    def __init__(self, recall):
        super().__init__()
        self.norm = nn.LayerNorm(192)
        self.linear = nn.Linear(192, 192 if recall else 576, bias=False)
        if recall:
            self.addr = nn.Linear(192, 192, bias=False)

    def forward(self, x, address, write):
        projected = self.linear(self.norm(x))
        if address is None:
            q, k, v = map(heads, projected.chunk(3, -1))
            return F.normalize(q, dim=-1), F.normalize(k, dim=-1), v
        q = F.normalize(heads(self.addr(address)), dim=-1)
        return q, q * write, heads(projected)


class Block(nn.Module):
    def __init__(self, kind, recall):
        super().__init__()
        self.kind = kind
        self.qkv = Projection(recall)
        self.proj = nn.Sequential(nn.LayerNorm(192), nn.Linear(192, 192, bias=False))
        if kind == "hybrid":
            self.memory = Projection(recall)
            self.gate = nn.Parameter(t.zeros(1, 3, 1, 1))
        width = (
            (800 if recall else 608) if kind == "hybrid" else (992 if recall else 896)
        )
        self.ff = MLP(inner=width)

    def forward(self, x, rot, mask, gamma, address, write):
        q, k, v = self.qkv(x, address, write)
        if self.kind == "hybrid":
            branch = self.memory(x, address, write)
        with t.autocast("cuda", enabled=False):
            if self.kind in ("window", "hybrid", "gamma", "original") or (
                self.kind == "delta" and address is None
            ):
                q, k = rotate(q, rot), rotate(k, rot)
            if self.kind in ("window", "hybrid"):
                out = local(q * 8, k * 8, v, mask)
                if self.kind == "hybrid":
                    out = out + self.gate * boundary(
                        *branch, gamma, lam=0.01 if address is None else 0.0001
                    )
            elif self.kind == "delta":
                out = delta(q, k, v)
            elif self.kind in ("repaired", "gamma", "nope", "original"):
                out = ridge(
                    q, k, v, gamma=gamma if self.kind in ("repaired", "gamma") else 0.98
                )
            else:
                raise ValueError(self.kind)
        return self.ff(x + self.proj(out.transpose(1, 2).flatten(2)))


class LM(nn.Module):
    def __init__(self, kind, n, batch, recall=False):
        super().__init__()
        self.emb = nn.Embedding(256, 192)
        self.blocks = nn.ModuleList([Block(kind, recall) for _ in range(3)])
        self.head = nn.Sequential(nn.LayerNorm(192), nn.Linear(192, 256, bias=False))
        phase = t.outer(t.arange(n), 10000.0 ** (-t.arange(32) / 32))
        self.register_buffer("rot", t.stack([phase.cos(), phase.sin()]))
        self.register_buffer("gamma", decay("cpu"))
        self.register_buffer(
            "mask", window_mask(n, batch) if kind in ("window", "hybrid") else None
        )
        if recall:
            self.register_buffer("definitions", t.linspace(0, 511, 48).round().long())
            self.register_buffer("queries", t.linspace(2049, 4095, 48).round().long())
            write = t.ones(1, 1, n, 1)
            write[:, :, self.queries] = 0
            self.register_buffer("write", write)
        self.params = sum(p.numel() for p in self.parameters())
        assert abs(self.params / 1579968 - 1) < 0.01

    def forward(self, x, keys=None, queries=None):
        z = self.emb(x)
        address = write = None
        if keys is not None:
            # Definition values enter only at write sites, never at queries.
            # All code bytes are real writes. Query slots contain only an address.
            address = z.clone()
            address[:, self.definitions] = keys.repeat(1, 1, 3)
            address[:, self.queries] = queries.repeat(1, 1, 3)
            z = z.index_fill(1, self.queries, 0.0)
            write = self.write
        for block in self.blocks:
            z = block(z, self.rot, self.mask, self.gamma, address, write)
        if keys is not None:
            z = z.index_select(1, self.queries)
        return self.head(z).float()

    def gates(self):
        return [
            b.gate.detach().flatten().tolist()
            for b in self.blocks
            if hasattr(b, "gate")
        ]
