"""One HF L4 process. Mixer scans, local attention, optimizer and byte tiling adapted from Strike 1b."""

import hashlib
import json
import math
import os
import random
import time
import traceback
import zipfile
from pathlib import Path

import torch as t
from torch import nn
from torch.nn import functional as F

assert os.environ.get("QUAD_CLOUD") == "1" and os.environ.get("WEIGHTS") == "0"
SEEDS = (17, 29, 43)


def sync():
    t.cuda.synchronize()
    return time.perf_counter()


def emit(event, **data):
    print(
        "QX "
        + json.dumps(dict(event=event, **data), separators=(",", ":"), allow_nan=False),
        flush=True,
    )


def corpus(base):
    out = {}
    for name, path, count, ref in [
        (
            "train",
            base,
            154,
            "377f643c8c1eed09591a6991ce0017b7e73a6accd5c33c3b6827bbbeeaf9ec1b",
        ),
        (
            "test",
            base / "email",
            20,
            "f119becbb5de0f350bc964691bfc2e65f43a5ed0e78f4aa95e39bbb3a3360ad1",
        ),
    ]:
        docs = [f.read_bytes() for f in sorted(path.glob("*.py"))]
        digest = hashlib.sha256(b"\n".join(docs)).hexdigest()
        if len(docs) != count or digest != ref:
            raise ValueError((path, len(docs), digest))
        out[name] = (
            docs,
            dict(
                path=str(path / "*.py"),
                files=count,
                sha256=digest,
                bytes=sum(map(len, docs)),
            ),
        )
    return out


def T(x):
    return x.transpose(-1, -2)


def eye(x, n=None):
    return t.eye(n or x.size(-1), dtype=x.dtype, device=x.device)


def factor(a):
    return t.linalg.cholesky_ex(a).L


def discounted(x, gamma):
    # Prefix along chunk axis. Doubling avoids inverse powers of gamma.
    if not t.is_tensor(gamma) and gamma == 1:
        return x.cumsum(-3)
    s = 1
    while s < x.size(-3):
        x = t.cat(
            [x[..., :s, :, :], x[..., s:, :, :] + gamma**s * x[..., :-s, :, :]], -3
        )
        s *= 2
    return x


def prior(x, gamma):
    return t.cat(
        [t.zeros_like(x[..., :1, :, :]), discounted(x, gamma)[..., :-1, :, :] * gamma],
        -3,
    )


def whiten_right(x, l):
    return T(t.linalg.solve_triangular(l, T(x), upper=False))


def innovations(q, k, v, l, w, leak=False):
    # l l' = A_prior. Each column j after the triangular solves uses only
    # observations through j. The top-left block of chol(G) is chol(G_prefix).
    u = whiten_right(k, l)
    h = factor(eye(k, k.size(-2)) + u @ T(u))
    r = t.linalg.solve_triangular(h, v - k @ w, upper=False)
    z = whiten_right(whiten_right(q, l) @ T(u), h)
    return q @ w + (z if leak else z.tril()) @ r


def ridge(q, k, v, C=64, gamma=1.0, lam=0.01, leak=False):
    shape = (*q.shape[:-1], v.size(-1))
    q, k, v = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    reg = lam * eye(k)
    a = prior(T(k) @ k + reg, gamma) + reg
    b = prior(T(k) @ v, gamma)
    l = factor(a)
    w = t.cholesky_solve(b, l)
    return innovations(q, k, v, l, w, leak).reshape(shape)


def delta_blocks(k, v, beta):
    # Solve for the writes e_i = beta*(v_i - k_i S_in - sum_{j<i} k_i k_j' e_j)
    c = k.size(-2)
    m = (beta * (k @ T(k))).tril(-1) + eye(k, c)
    a, b = t.linalg.solve_triangular(
        m, beta * t.cat((k, v), -1), upper=False, unitriangular=True
    ).split([k.size(-1), v.size(-1)], -1)
    return a, b


def delta(q, k, v, C=64, beta=1.0):
    shape = (*q.shape[:-1], v.size(-1))
    q, k, v = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    a, b = delta_blocks(k, v, beta)
    # Parallel prefix of affine maps S -> M S + D.
    m = eye(k) - T(k) @ a
    d = T(k) @ b
    s = 1
    while s < k.size(-3):
        right = m[..., s:, :, :]
        d = t.cat((d[..., :s, :, :], d[..., s:, :, :] + right @ d[..., :-s, :, :]), -3)
        m = t.cat((m[..., :s, :, :], right @ m[..., :-s, :, :]), -3)
        s *= 2
    state = t.cat((t.zeros_like(d[..., :1, :, :]), d[..., :-1, :, :]), -3)
    return (q @ state + (q @ T(k)).tril() @ (b - a @ state)).reshape(shape)


GAMMA = (0.25, 0.70, 0.96)


def decay(device, dtype=t.float32):
    return t.tensor(GAMMA, device=device, dtype=dtype).view(1, 3, 1, 1, 1)


class SymmetricSolve(t.autograd.Function):
    """For SPD A only. dW=A^-1(dB-dA W), with symmetric dA."""

    @staticmethod
    def forward(ctx, a, b):
        l = factor(a)
        w = t.cholesky_solve(b, l)
        ctx.save_for_backward(l, w)
        return w

    @staticmethod
    def backward(ctx, dy):
        l, w = ctx.saved_tensors
        db = t.cholesky_solve(dy, l)
        da = -db @ T(w)
        return (da + T(da)) * 0.5, db


def boundary(q, k, v, gamma, lam=0.01, C=128, mixed=False):
    """Only preceding chunks. Strike 1 prior adds lambda I at each chunk start.
    Discard final unused write. No token-level innovation or current-chunk K/V path.
    """
    qb, kb, vb = [x.unflatten(-2, (-1, C)) for x in (q, k, v)]
    kb, vb = kb[:, :, :-1], vb[:, :, :-1]
    reg = lam * eye(k)
    gram = T(kb) @ kb
    cross = (T(kb.bfloat16()) @ vb.bfloat16()).float() if mixed else T(kb) @ vb
    ab = gamma * discounted(t.cat((gram + reg, cross), -1), gamma)
    a, b = ab.split((k.size(-1), v.size(-1)), -1)
    w = SymmetricSolve.apply(a + reg, b.contiguous())
    qry = qb[:, :, 1:]
    read = (qry.bfloat16() @ w.bfloat16()).float() if mixed else qry @ w
    return t.nn.functional.pad(read.flatten(2, 3), (0, 0, C, 0))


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


def phase(positions, d):
    f = 10000.0 ** (
        -t.arange(d // 2, device=positions.device, dtype=positions.dtype) / (d // 2)
    )
    p = t.outer(positions, f)
    return t.stack([p.cos(), p.sin()])


def lift(unit, alpha, basis=None):
    # Right-acting maps for row vectors. In a moved basis, P1=O^T, P2=O^T S.
    projected = unit if basis is None else unit @ basis.mT
    return F.normalize(
        t.cat([unit, alpha * projected * projected.roll(1, -1)], -1), dim=-1
    )


class Projection(nn.Module):
    def __init__(self, d):
        super().__init__()
        self.d = d
        self.norm = nn.LayerNorm(192)
        self.linear = nn.Linear(192, 6 * d + 192, bias=False)
        if d == 32:
            self.alpha = nn.Parameter(t.full((1, 3, 1, 1), math.sqrt(d)))

    def forward(self, x, rot):
        pieces = self.linear(self.norm(x)).split([3 * self.d, 3 * self.d, 192], -1)
        q, k, v = [z.unflatten(-1, (3, -1)).transpose(1, 2).float() for z in pieces]

        def address(z):
            z = rotate(F.normalize(z, dim=-1), rot)
            return lift(z, self.alpha) if self.d == 32 else z

        return address(q), address(k), v


class Block(nn.Module):
    def __init__(self, kind):
        super().__init__()
        self.kind = kind
        self.qkv = Projection(32 if kind == "quad" else 64)
        self.proj = nn.Sequential(nn.LayerNorm(192), nn.Linear(192, 192, bias=False))
        if kind == "hybrid":
            self.memory = Projection(32)
            self.gate = nn.Parameter(t.zeros(1, 3, 1, 1))
        self.ff = MLP(inner={"quad": 992, "hybrid": 704}.get(kind, 896))

    def forward(self, x, rot, compact, mask, gamma):
        q, k, v = self.qkv(x, compact if self.kind == "quad" else rot)
        if self.kind == "hybrid":
            branch = self.memory(x, compact)
        with t.autocast("cuda", enabled=False):
            if self.kind in ("hybrid", "window"):
                out = local(q * 8, k * 8, v, mask)
                if self.kind == "hybrid":
                    out = out + self.gate * boundary(*branch, gamma)
            elif self.kind == "delta":
                out = delta(q, k, v)
            elif self.kind in ("lin", "quad"):
                out = ridge(q, k, v, gamma=gamma)
            else:
                raise ValueError(self.kind)
        return self.ff(x + self.proj(out.transpose(1, 2).flatten(2)))


class LM(nn.Module):
    def __init__(self, kind, n, batch):
        super().__init__()
        self.emb = nn.Embedding(256, 192)
        self.blocks = nn.ModuleList([Block(kind) for _ in range(3)])
        self.head = nn.Sequential(nn.LayerNorm(192), nn.Linear(192, 256, bias=False))
        for d, name in [(64, "rot"), (32, "compact")]:
            self.register_buffer(name, phase(t.arange(n, dtype=t.float32), d))
        self.register_buffer("gamma", decay("cpu"))
        self.register_buffer(
            "mask", window_mask(n, batch) if kind in ("window", "hybrid") else None
        )
        self.params = sum(p.numel() for p in self.parameters())
        assert abs(self.params / 1579968 - 1) < 0.001

    def forward(self, x):
        z = self.emb(x)
        for block in self.blocks:
            z = block(z, self.rot, self.compact, self.mask, self.gamma)
        return self.head(z).float()

    def gates(self):
        return {
            name: p.detach().flatten().tolist()
            for name, p in self.named_parameters()
            if name.endswith(("gate", "alpha"))
        }


def encode(docs, n, b, device="cuda"):
    rows = []
    for doc in docs:
        for i in range(0, len(doc), n):
            row = (doc[i - 1 : i] if i else b"\0") + doc[i : i + n]
            ids = t.frombuffer(bytearray(row), dtype=t.uint8).long()
            rows.append(F.pad(ids, (0, n + 1 - len(ids)), value=-100))
    data = t.stack(rows)
    assert int((data[:, 1:] != -100).sum()) == sum(map(len, docs))
    return F.pad(data, (0, 0, 0, -len(data) % b), value=-100).to(device)


@t.no_grad()
def evaluate(model, data, b):
    model.eval()
    n = data.shape[1] - 1
    sums = t.zeros(n, dtype=t.double, device=data.device)
    counts = t.zeros_like(sums)
    for ids in data.split(b):
        with t.autocast("cuda", t.bfloat16, enabled=data.is_cuda):
            logits = model(ids[:, :-1].clamp_min(0))
            loss = F.cross_entropy(logits.transpose(1, 2), ids[:, 1:], reduction="none")
        sums += loss.double().sum(0)
        counts += (ids[:, 1:] != -100).sum(0)
    result = {}
    spans = [(0, n), (512, n), (0, 512), (512, 2048)]
    if n == 4096:
        spans.append((2048, n))
    for lo, hi in spans:
        bits = float(sums[lo:hi].sum()) / math.log(2)
        size = int(counts[lo:hi].sum())
        result[f"{lo}:{hi}"] = dict(bits=bits, bytes=size, bpb=bits / size)
    return result


@t.no_grad()
def mutation(model, data, b):
    x = data[:b, :-1].clamp_min(0)
    cuts = [1, 31, 63, 64, 65, 127, 128, 129, 511, 512, 513, 1023, 1537, 2047]
    if x.size(1) > 2048:
        cuts.extend([2048, 2049, 3072, 4095])
    with t.autocast("cuda", t.bfloat16, enabled=data.is_cuda):
        original = model(x)
        diffs = []
        for i in cuts:
            u = x.clone()
            u[:, i:] = (u[:, i:] + 113) % 256
            changed = model(u)
            diffs.append((original[:, :i] - changed[:, :i]).abs().max())
            assert not t.equal(original[:, i:], changed[:, i:])
    return dict(cuts=cuts, max_abs=t.stack(diffs).tolist())


def fit(train, test, kind, seed, n):
    b = 8192 // n
    t.manual_seed(seed)
    model = LM(kind, n, b).cuda()
    initial = model.gates()
    opt = t.optim.AdamW(
        model.parameters(), lr=0.001, betas=(0.9, 0.98), weight_decay=0.05, fused=True
    )
    order = t.randperm(len(train), generator=t.Generator().manual_seed(seed))
    digest = hashlib.sha256(order.numpy().tobytes()).hexdigest()
    epoch = train.index_select(0, order.cuda()).view(-1, b, n + 1)
    history = []
    start = sync()
    for step, ids in enumerate(epoch):
        progress = step / len(epoch)
        lr = (
            0.0012
            * min(1, (step + 1) / 30)
            * (0.2 + 0.8 * math.cos(progress * math.pi / 2) ** 2)
        )
        opt.param_groups[0]["lr"] = lr
        opt.zero_grad(set_to_none=True)
        with t.autocast("cuda", t.bfloat16):
            logits = model(ids[:, :-1].clamp_min(0))
            loss = F.cross_entropy(logits.flatten(0, 1), ids[:, 1:].flatten())
        loss.backward()
        norm = t.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        if step % 150 == 0 or step == len(epoch) - 1:
            history.append([step + 1, loss.item() / math.log(2), float(norm)])
            assert math.isfinite(loss.item() + float(norm)), history
    seconds = sync() - start
    result = evaluate(model, test, b)
    prefix = mutation(model, test, b)
    emit(
        "lm",
        seed=seed,
        L=n,
        kind=kind,
        batch=b,
        parameters=model.params,
        steps=len(epoch),
        order_hash=digest,
        train_s=seconds,
        history=history,
        evaluation=result,
        initial=initial,
        gates=model.gates(),
        prefix=prefix,
    )


def rank_mod(matrix, p=1000003):
    # A nonzero minor modulo p certifies a nonzero integer minor.
    rows = [[v % p for v in row] for row in matrix]
    r = 0
    for col in range(len(rows[0])):
        j = next((j for j in range(r, len(rows)) if rows[j][col]), None)
        if j is None:
            continue
        rows[r], rows[j] = rows[j], rows[r]
        inv = pow(rows[r][col], -1, p)
        for j in range(r + 1, len(rows)):
            if rows[j][col]:
                scale = rows[j][col] * inv % p
                rows[j] = [(a - scale * b) % p for a, b in zip(rows[j], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def exact():
    # Orthogonal integer frames: normalized k is x/sqrt(128).
    # Column and positive row rescaling preserves row rank, including final normalization.
    rng = random.Random(17)
    results = []
    for n in (2, 8):
        for attempt in range(40):
            perm = rng.sample(range(64), 64)
            h = [[(-1) ** ((i & j).bit_count()) for j in perm] for i in range(2 * n)]
            x = [[a + b for a, b in zip(u, v)] for u in h[:n] for v in h[n:]]
            assert all(sum(a * a for a in row) == 128 for row in x)
            z = [row + [a * row[i - 1] for i, a in enumerate(row)] for row in x]
            if rank_mod(z) == n * n:
                break

        def alt(rows):
            return [
                a - b - c + d
                for a, b, c, d in zip(rows[0], rows[1], rows[n], rows[n + 1])
            ]

        results.append(
            dict(
                n=n,
                coordinate_permutation=perm,
                modulus=1000003,
                linear_rank=rank_mod(x),
                lift_rank=rank_mod(z),
                linear_alt_rank=int(any(alt(x))),
                lift_alt_rank=int(any(alt(z))),
                target_alternating_sum=alt(
                    [[(-1) ** (i ^ j)] for i in range(n) for j in range(n)]
                )[0],
                normalized_lift_alt_nonzero_by_independence=rank_mod(z) == n * n,
            )
        )
    return results


@t.no_grad()
def audit():
    # Direct token-by-token reference independent of the parallel scan and innovations.
    t.manual_seed(43)
    q, k, v = [t.randn(1, 3, 24, 8, device="cuda", dtype=t.double) for _ in range(3)]
    q, k = [lift(F.normalize(x, dim=-1), math.sqrt(8)) for x in (q, k)]
    g = decay("cuda", k.dtype)
    a = b = 0
    ref = []
    for i in range(24):
        if i % 8 == 0:
            a = g.squeeze(2) * a + 0.01 * eye(k)
            b = g.squeeze(2) * b
        ki, vi = k[:, :, i : i + 1], v[:, :, i : i + 1]
        a = a + T(ki) @ ki
        b = b + T(ki) @ vi
        ref.append(q[:, :, i : i + 1] @ t.linalg.solve(a, b))
    ref = t.cat(ref, 2)

    def error(q1=q, k1=k, v1=v, g1=g, **kw):
        return float((ridge(q1, k1, v1, C=8, gamma=g1, **kw) - ref).abs().max())

    faults = dict(
        unmasked=error(leak=True),
        head_swap=error(g1=g.flip(1)),
        no_decay=error(g1=1.0),
        wrong_lambda=error(lam=1.0),
        value_shift=error(v1=v.roll(1, 2)),
        key_shift=error(k1=k.roll(1, 2)),
        missing_product=error(q1=F.pad(q[..., :8], (0, 8))),
    )
    return dict(
        reference_max_abs=error(), tolerance=1e-8, faults=faults, exact_cpu=exact()
    )


def gather(x, order):
    return x.gather(1, order.unsqueeze(-1).expand(-1, -1, x.size(-1)))


def addressed(x, pos, quadratic, basis=None):
    # For moved coordinates, RoPE becomes O^T R O. The first block stays in
    # the moved basis. The product block uses the two co-transformed maps.
    z = F.normalize(x, dim=-1)
    if basis is not None:
        z = z @ basis.mT
    z = rotate(z, phase(pos, x.size(-1)))
    if basis is not None:
        z = z @ basis
    return lift(z, math.sqrt(x.size(-1)), basis) if quadratic else z


def ridge_coeff(q, k, positions):
    # Only chunk zero contains writes. Empty chunks still apply decay and
    # regularization. Evaluate the exact same ridge filter in the write basis.
    # One eigendecomposition per episode, never a sequence-length Gram.
    s, u = t.linalg.eigh(k @ k.mT)
    steps = (positions // 64)[None, :, None]
    result = 0
    for gamma in GAMMA:
        discount = gamma ** steps.to(q.dtype)
        lam = 0.0001 * (1 - gamma * discount) / (1 - gamma)
        result = result + discount / (discount * s[:, None, :].clamp_min(0) + lam)
    return (((q @ k.mT) @ u) * (result / 3)) @ u.mT


def delta_coeff(q, k):
    # Unit step DeltaNet with no writes after chunk zero.
    mat = (k @ k.mT).tril(-1) + eye(k, k.size(1))
    return t.linalg.solve_triangular(
        mat, (q @ k.mT).mT, upper=False, unitriangular=True
    ).mT


def metrics(scores, y):
    hits = scores.argmax(-1) == y
    return dict(
        hits=int(hits.sum()),
        total=y.numel(),
        accuracy=float(hits.double().mean()),
        perfect_tables=int(hits.all(1).sum()),
    )


@t.no_grad()
def recall(seed, n, d, episodes=256):
    t.manual_seed(seed)
    m = n * n
    args = dict(device="cuda", dtype=t.double)
    frame = t.linalg.qr(t.randn(episodes, d, 2 * n, **args)).Q.mT
    keys = (frame[:, :n, None, :] + frame[:, None, n:, :]).flatten(1, 2)
    index = t.arange(n, device="cuda")
    xor = (index[:, None] ^ index[None, :]).flatten()
    codes = t.rand(episodes, 256, **args).argsort(1)[:, :n]
    table = codes[:, xor]

    def perm():
        return t.rand(episodes, m, **args).argsort(1)

    writes, reads = perm(), perm()
    x, z = gather(keys, writes), gather(keys, reads)
    labels = table.gather(1, writes)
    y = table.gather(1, reads)
    values = F.one_hot(labels, 256).double()
    wp = t.arange(m, **args)
    rp = t.linspace(2049, 4095, m, **args).round()
    assert int(rp.min() - wp.max()) > 3 * 511
    # No definition in the local receptive field. Absent writes have zero value.
    # Compute local attention in the m-dimensional definition basis. Each
    # window slot outside [0,m) has zero value and a zero key.
    slots = rp.long()[:, None] - t.arange(511, -1, -1, device="cuda")
    valid = (slots >= 0) & (slots < m)
    qk = addressed(z, rp, False) @ addressed(x, wp, False).mT
    ix = slots.clamp(0, m - 1).expand(episodes, -1, -1)
    probs = (math.sqrt(d) * qk.gather(-1, ix) * valid).softmax(-1)
    window = t.zeros_like(qk).scatter_add_(-1, ix, probs * valid)
    arms = {"window": metrics(window @ values, y)}
    aligned = {}
    for fixed in (False, True):
        pos = t.zeros_like(rp) if fixed else rp
        at = t.zeros_like(wp) if fixed else wp
        dest = aligned if fixed else arms
        for quad in (False, True):
            q = addressed(z, pos, quad)
            k = addressed(x, at, quad)
            if not quad:
                dest["delta"] = metrics(delta_coeff(q, k) @ values, y)
            coef = ridge_coeff(q, k, pos)
            scores = coef @ values
            dest["quad" if quad else "lin"] = metrics(scores, y)
            if not quad:
                continue
            if fixed:
                fixed_coef = coef
            else:
                original = scores
                primary = coef
    # Ordinary random shuffle, value derangement and independent cross-episode swap.
    # Derangement changes every label. Cross-episode chance overlap is 1/256.
    shuf = labels.gather(1, perm())
    shift = t.randint(1, n, (episodes, 1), device="cuda")
    changed = codes.gather(1, (xor[writes] + shift) % n)
    assert (changed != labels).all()
    decoys = {}
    for key, alt in [
        ("shuffle", shuf),
        ("deranged", changed),
        ("cross_episode", labels.roll(1, 0)),
    ]:
        v = F.one_hot(alt, 256).double()
        decoys[key] = dict(
            unchanged=float((alt == labels).double().mean()),
            live=metrics(primary @ v, y),
            fixed=metrics(fixed_coef @ v, y),
        )
    o = t.linalg.qr(t.randn(d, d, **args)).Q
    o[:, 0] *= -t.linalg.det(o).sign()
    tests = {}
    for name, xx, zz, basis in [
        ("gain3", 3 * x, 3 * z, None),
        (
            "variable_gain",
            (2 + t.rand(episodes, m, 1, **args)) * x,
            (2 + t.rand(episodes, m, 1, **args)) * z,
            None,
        ),
        ("mirror", x @ o, z @ o, o),
    ]:
        coeff = ridge_coeff(
            addressed(zz, rp, True, basis), addressed(xx, wp, True, basis), rp
        )
        scores = coeff @ values
        fixed_scores = (
            ridge_coeff(
                addressed(zz, rp * 0, True, basis),
                addressed(xx, wp * 0, True, basis),
                rp * 0,
            )
            @ values
        )
        tests[name] = dict(
            fixed_drop_pp=100
            * (aligned["quad"]["accuracy"] - metrics(fixed_scores, y)["accuracy"]),
            fixed_score_change=float((fixed_coef @ values - fixed_scores).abs().max()),
            **metrics(scores, y),
            max_score_change=float((original - scores).abs().max()),
            prediction_disagreements=int(
                (original.argmax(-1) != scores.argmax(-1)).sum()
            ),
            drop_pp=100 * (arms["quad"]["accuracy"] - metrics(scores, y)["accuracy"]),
        )
    # Validate the read shortcut against a full 4096-token causal scan.
    serial_error = None
    if seed == 17:
        kk, qq = addressed(x[:1], wp, True), addressed(z[:1], rp, True)

        def blank(width):
            return t.zeros(1, 3, 4096, width, **args)

        q, k, v = blank(2 * d), blank(2 * d), blank(4)
        q[:, :, rp.long()] = qq[:, None]
        k[:, :, :m] = kk[:, None]
        vv = t.randn(1, m, 4, **args)
        v[:, :, :m] = vv[:, None]
        actual = ridge(q, k, v, gamma=decay("cuda", t.double), lam=0.0001).mean(1)[
            :, rp.long()
        ]
        serial_error = float((actual - primary[:1] @ vv).abs().max())
    emit(
        "xor",
        seed=seed,
        n=n,
        d=d,
        episodes=episodes,
        query_positions=rp.long().tolist(),
        live=arms,
        fixed=aligned,
        decoys=decoys,
        perturbations=tests,
        det=float(t.linalg.det(o)),
        orthogonality_error=float((o @ o.mT - eye(o)).abs().max()),
        scan_error=serial_error,
    )


def execute():
    t.set_num_threads(2)
    t.backends.cuda.matmul.allow_tf32 = False
    t.backends.cudnn.allow_tf32 = False
    gpu = t.cuda.get_device_name()
    assert gpu == "NVIDIA L4" and t.cuda.device_count() == 1
    start = sync()
    emit(
        "start",
        gpu=gpu,
        torch=t.__version__,
        cuda=t.version.cuda,
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    )
    with zipfile.ZipFile("/inputs/cpython.zip") as z:
        assert all(
            x.endswith(".py") and Path(x).parent in (Path("."), Path("email"))
            for x in z.namelist()
        )
        z.extractall("data")
    docs = corpus(Path("data"))
    emit("corpus", meta={key: m for key, (_, m) in docs.items()})
    failures = []

    def task(fn, *args):
        try:
            emit(
                "running",
                fn=fn.__name__,
                args=str(args[2:] if fn == fit else args),
                seconds=sync() - start,
            )
            fn(*args)
        except Exception as exc:
            traceback.print_exc()
            failures.append([fn.__name__, str(exc)[:300]])
            emit("error", detail=failures[-1])
            t.cuda.empty_cache()

    task(lambda: emit("audit", **audit()))
    for d in [32, 64]:
        for seed in SEEDS:
            for n in [2, 8]:
                task(recall, seed, n, d)
    data = {
        n: [encode(docs[split][0], n, 8192 // n) for split in ["train", "test"]]
        for n in (2048, 4096)
    }
    for j, seed in enumerate(SEEDS):
        for n in (4096, 2048):
            kinds = ["quad", "lin", "delta", "window"] + (
                ["hybrid"] if n == 4096 else []
            )
            for kind in kinds[j:] + kinds[:j]:
                task(fit, *data[n], kind, seed, n)
    files = [str(p) for p in Path(".").rglob("*") if p.is_file() and p.suffix != ".py"]
    emit(
        "done",
        seconds=sync() - start,
        peak_bytes=t.cuda.max_memory_allocated(),
        errors=failures,
        extra_files=files,
        weights=0,
    )
    assert not failures and not files


if __name__ == "__main__":
    execute()
