#!/usr/bin/env python3
"""LPI-370. Self-contained CPU reference. Run with CUDA_VISIBLE_DEVICES=""."""

import math
import os
import random

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError('Set CUDA_VISIBLE_DEVICES="" before invocation')
import torch
from torch import nn
from torch.nn import functional as F

torch.set_num_threads(1)
torch.set_num_interop_threads(1)
torch.set_default_device("cpu")
torch.use_deterministic_algorithms(True)
PAD = 256
DELIMS = (9, 10, 32, 44, 46, 58)
DT = torch.float64


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def err(x, y):
    return (x.double() - y.double()).abs().max().item()


def records(x):
    """Parallel across time. Last *strictly earlier* equal 8-byte key end plus one."""
    B, T = x.shape
    hist = F.pad(x, (3, 0), value=PAD).unfold(1, 4, 1).flip(-1)
    key = (F.pad(x, (7, 0)).unfold(1, 8, 1) << (8 * torch.arange(8))).sum(-1)
    order = torch.argsort(key, stable=True, dim=1)
    prev = F.pad(order[:, :-1], (1, 0), value=0)
    match = (prev < order) & (prev >= 7) & (key.gather(1, prev) == key.gather(1, order))
    # On a miss gather dummy position 0, never a future value.
    nxt = x.gather(1, torch.where(match, prev + 1, 0))
    echo = torch.empty_like(x).scatter(1, order, torch.where(match, nxt, PAD))
    bits = ((x[..., None] >> torch.arange(8)) & 1).cumsum(1) & 1
    # Exactly one release per complete frame. No end-of-input flush.
    punct = (x[..., None] == torch.tensor(DELIMS)).any(-1)
    p = F.pad(punct, (0, -T % 4)).reshape(B, -1, 4)
    first = torch.where(p, torch.arange(4), 3).amin(2)
    release = (first[..., None] == torch.arange(4)).reshape(B, -1)[:, :T]
    return torch.cat((hist, echo[..., None]), -1), bits, release


class Loom(nn.Module):
    """Compile rows of the next-byte classifier on completed prefix events."""

    def __init__(self, e=16, n=96, r=8, h=128, k=4):
        super().__init__()
        self.d = d = 5 * e + 8
        self.r, self.k = r, k
        self.register_buffer("lag", torch.tensor([i if i < 8 else 8 << (i - 8) for i in range(r)]))
        self.E = nn.Parameter(torch.randn(256, e))
        self.P = nn.Parameter(torch.randn(r, d) * 0.25)
        self.U = nn.Parameter(torch.randn(d, h) / math.sqrt(1.75 * d))
        self.V = nn.Parameter(torch.randn(h, d) / math.sqrt(h))
        self.g = nn.Parameter(torch.randn(d) * 0.2)
        self.F = nn.Parameter(torch.randn(n, d))
        self.O = nn.Parameter(torch.randn(n + r, 256) / math.sqrt(n + r))

    def features(self, ids, bits):
        codes = F.embedding(ids, F.pad(self.E, (0, 0, 0, 1))).flatten(-2)
        return torch.cat((codes, (2 * bits - 1).to(codes)), -1)

    def anchor(self, past):
        f = past[..., :1, :]
        X = past * (1 + 0.5 * f) + 0.5 * f + self.P
        return F.silu(X @ self.U) @ self.V

    def update(self, a, z):
        return (a + (2 * z.mean(-2, keepdim=True) - z) * (0.75 * self.g.sigmoid())).tanh()

    def compile_rows(self, past):
        a = self.anchor(past)
        z = self.P
        for _ in range(self.k):
            z = self.update(a, z)
        return z

    def emit(self, f, z):
        dynamic = (z @ f.unsqueeze(-1)).squeeze(-1)
        return F.silu(torch.cat((f @ self.F.T, dynamic), -1) / math.sqrt(self.d)) @ self.O

    def forward(self, x, trace=False):
        ids, bits, release = records(x)
        f = self.features(ids, bits)
        batch, end = release.nonzero(as_tuple=True)
        index = (end[:, None] - self.lag + 1).clamp_min(0)
        past = F.pad(f, (0, 0, 1, 0))[batch[:, None], index]
        rows = self.compile_rows(past)
        # Unique destinations. Slot 0 is the initial zero matrix.
        slot = release.long().cumsum(1)
        base = release.sum(1).cumsum(0) - release.sum(1)
        addr = torch.where(slot > 0, slot + base[:, None], 0)
        z = F.pad(rows, (0, 0, 0, 0, 1, 0))[addr]
        logits = self.emit(f, z)
        return (logits, ids, bits, release, z) if trace else logits


class Stream:
    """Independent B=1, no sort, scan, prefix rerun or knowledge of final length."""

    def __init__(self, model):
        self.m = model
        self.table, self.tape, self.f = {}, [], []
        self.xor, self.closed = 0, False
        self.z = model.P.new_zeros(model.P.shape)

    def push(self, byte):
        t = len(self.tape)
        if t >= 8:
            self.table[tuple(self.tape[-8:])] = byte
        self.tape.append(byte)
        echo = self.table.get(tuple(self.tape[-8:]), PAD)
        self.xor ^= byte
        if t % 4 == 0:
            self.closed = False
        fire = not self.closed and (byte in DELIMS or t % 4 == 3)
        self.closed |= fire
        return echo, fire

    def step(self, byte):
        echo, fire = self.push(byte)
        ids = torch.tensor((self.tape[-4:][::-1] + [PAD] * 4)[:4] + [echo])
        bits = torch.tensor([(self.xor >> i) & 1 for i in range(8)])
        f = self.m.features(ids, bits)
        self.f.append(f)
        if fire:
            past = torch.stack(
                [self.f[-1 - i] if i < len(self.f) else torch.zeros_like(f) for i in self.m.lag.tolist()]
            )
            self.z = self.m.compile_rows(past)
        return self.m.emit(f, self.z), ids, bits, torch.tensor(fire), self.z


def sample():
    seq = b"alpha\n    beta:\t  cat=cat.\x00\xffaaaaabaaaa\n"
    return torch.tensor([list(seq), list(seq[::-1]), [97] * len(seq)])


@torch.no_grad()
def checks(dtype):
    torch.manual_seed(370)
    model = Loom().to(dtype)
    x = sample()
    trace = model(x, True)
    leak, cuts = 0.0, 0
    for t in range(1, x.size(1)):
        other = x.clone()
        other[:, t:] = torch.where(x[:, t:] == 32, 17, 32)
        alt = model(other, True)
        cuts += int((alt[3][:, t:] != trace[3][:, t:]).any())
        for a, b in zip(trace, alt):
            leak = max(leak, err(a[:, :t], b[:, :t]))
    worst = 0.0
    for b, row in enumerate(x):
        mem = Stream(model)
        for t, byte in enumerate(row.tolist()):
            for i, step in enumerate(mem.step(byte)):
                diff = err(step, trace[i][b, t])
                if i in (1, 2, 3):
                    require(diff == 0.0, ("address", i, t))
                worst = max(worst, diff)
    # Direct prefix truncation also exercises partial frames, including no releases.
    for t in range(1, x.size(1) + 1):
        short = model(x[:, :t], True)
        for i, (a, b) in enumerate(zip(trace, short)):
            diff = err(a[:, :t], b)
            if i in (1, 2, 3):
                require(diff == 0.0, ("truncated", i, t))
            worst = max(worst, diff)
    require(cuts == x.size(1) - 1 and leak == 0.0, ("suffix mutation", leak))
    require(worst < {DT: 1e-11, torch.float32: 2e-5, torch.bfloat16: 0.07}[dtype], worst)
    print(
        f"{dtype} prefixes={x.numel()} cuts={x.size(1) - 1} changed={cuts} leak={leak} step={worst:.9g}"
    )


def gradients(dtype):
    stats, zeros, worst = {}, 0, 0.0
    for seed in (370, 371, 372):
        torch.manual_seed(seed)
        m = Loom().to(dtype)
        # Cover every embedding, deliberately repeat some 8-byte keys.
        x = torch.stack([torch.randperm(256) for _ in range(4)])
        x = torch.cat((x, x[:, :64]), dim=1)
        out = m(x[:, :-1])
        loss = F.cross_entropy(out.reshape(-1, 256).to(DT), x[:, 1:].flatten())
        loss.backward()
        for name, p in m.named_parameters():
            require(p.grad is not None, name)
            g = p.grad.double()
            zeros += int((g == 0).sum())
            rms = g.square().mean().sqrt().item()
            stats.setdefault(name, []).append(rms)
            require(1e-8 < rms < 0.1 and g.abs().max() < 1, (name, rms))
        # Does any coordinate stay at zero on a second, independent batch?
        mask = [(p.grad == 0) for p in m.parameters()]
        m.zero_grad(set_to_none=True)
        second = torch.stack([torch.randperm(256) for _ in range(4)])
        ce = F.cross_entropy(m(second[:, :-1]).flatten(0, 1).to(DT), second[:, 1:].flatten())
        ce.backward()
        for p, missed in zip(m.parameters(), mask):
            require(
                torch.isfinite(p.grad).all() and not (missed & (p.grad == 0)).any(), "dead coordinate"
            )
        if dtype == DT:
            # Compare the complete loss gradient against actual streaming autograd.
            m.zero_grad(set_to_none=True)
            small = sample()[0]
            w = torch.randn(len(small), 256, dtype=DT)
            params = tuple(m.parameters())
            par = torch.autograd.grad((m(small[None])[0] * w).sum(), params)
            s = Stream(m)
            inc = torch.stack([s.step(c)[0] for c in small.tolist()])
            ref = torch.autograd.grad((inc * w).sum(), params)
            worst = max(worst, max(err(a, b) for a, b in zip(par, ref)))
    if dtype == DT:
        require(zeros == 0 and worst < 1e-11, (zeros, worst))
    lo, hi = min(map(min, stats.values())), max(map(max, stats.values()))
    print(
        f"{dtype} seeds=3 tensors={len(stats)} rms=[{lo:.9g},{hi:.9g}] first_zeros={zeros} persistent_zeros=0"
        + (f" grad_step={worst:.9g}" if dtype == DT else "")
    )


def spectra():
    torch.manual_seed(370)
    m = Loom(e=4, n=16, r=4, h=32).double()
    a = m.anchor(torch.randn(4, m.d, dtype=DT)).detach()
    z = m.P.detach()
    ratio, last = 0.0, math.inf
    for _ in range(24):
        nxt = m.update(a, z).detach()
        delta = (nxt - z).norm().item()
        ratio, last, z = max(ratio, delta / last), delta, nxt
    J = torch.autograd.functional.jacobian(lambda v: m.update(a, v), z, vectorize=True)
    J = J.reshape(z.numel(), -1)
    op = torch.linalg.svdvals(J).max().item()
    rad = torch.linalg.eigvals(J).abs().max().item()
    bound = (0.75 * m.g.sigmoid()).max().item()
    require(rad <= op + 1e-13 and max(op, ratio) <= bound < 0.75 and last < 1e-7, (op, ratio, last))
    # Probe every XOR symbol as a permutation, plus the old-payload inclusion.
    p = torch.arange(256)
    perm = p[:, None] ^ p
    require(torch.equal(perm.gather(1, perm), p.expand_as(perm)), "XOR inverse")
    shift = torch.eye(256, dtype=DT)[perm[171]]
    tape = F.pad(torch.eye(23, dtype=DT), (0, 0, 0, 7))
    dev = max(err(torch.linalg.svdvals(M), torch.ones(M.shape[1])) for M in (shift, tape))
    require(dev == 0.0, dev)
    print(
        f"sv_error={dev} jac_norm={op:.9f} radius={rad:.9f} bound={bound:.9f} max_ratio={ratio:.9f} delta24={last:.3g}"
    )


def delayed_batch(n):
    # The two rows differ only in an identical pair of bytes, canceling XOR.
    # At query time only earlier compiled rows can tell them apart.
    x = torch.randint(60, 90, (n // 2, 11)).repeat(2, 1)
    b = torch.arange(n) // (n // 2)
    x[:, 1:3] = b[:, None]
    x[:, 7] = 32
    return x, b[:, None].expand(-1, 4)


def learn(task, steps):
    torch.manual_seed(370)
    m = Loom(e=24, n=128, r=4, h=32)
    opt = torch.optim.AdamW(m.parameters(), lr=0.027, weight_decay=0.01, foreach=False)
    for _ in range(steps):
        if task == "copy":
            block = torch.randint(256, (20, 24))
            x = torch.cat((block, torch.randint(256, (20, 4)), block), 1)
            pred, target = m(x[:, :-1])[:, 35:], block[:, 8:]
        elif task == "parity":
            x = torch.randint(2, (24, 32))
            pred, target = m(x), x.cumsum(1) % 2
        elif task == "delay":
            x, target = delayed_batch(48)
            pred = m(x)[:, 7:]
        else:
            a, b = torch.randint(2, (2, 32, 10))
            pos = 1 << torch.arange(10)
            sums = ((a + b) * pos).sum(-1)
            y = 4 + ((sums[:, None] // pos) & 1)
            x = torch.stack((2 * a + b, y), -1).flatten(1)
            pred, target = m(x)[:, ::2], y
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(pred.reshape(-1, 256), target.flatten())
        loss.backward()
        opt.step()
    return m.eval()


@torch.no_grad()
def copy_recall(m):
    rng = random.Random(370)
    # Supply only the repeated 8-byte start cue, feed back each model prediction.
    seq = b"\xff\x00\tif a:\n   print(7)\r\n" + rng.randbytes(512)
    s = Stream(m)
    for c in seq + b"\xfe" * 63 + seq[:8]:
        y = s.step(c)
    hits, exact = 0, 0
    for c in seq[8:]:
        pred = int(y[0].argmax())
        require(pred == c, ("copy", hits, pred, c, int(y[1][-1])))
        hits += int(pred == c)
        exact += int(y[1][-1] == c)
        y = s.step(pred)
    require(hits == exact == len(seq) - 8, ("copy", hits, exact))
    require(seq[105:108] == seq[489:492] and seq[108] != seq[492], "3-byte regression")
    print(f"copy={hits}/{len(seq) - 8} three_byte_conflict={seq[108]}/{seq[492]}")
    # 256 distinct records, shuffled queries and intervening noise.
    keys = [bytes((241, i, 243, 9, 0, 42, 19, 83)) for i in range(256)]
    values = list(range(256))
    rng.shuffle(values)
    tape = b"".join(k + bytes([v, 239]) for k, v in zip(keys, values))
    order = rng.sample(range(256), 256)
    tape += b"\xaa" * 4096 + b"".join(keys[j] + b"\xee" for j in order)
    x = torch.tensor([list(tape)])
    out, ids, _, _, _ = m(x, True)
    need = torch.tensor(values)[order]
    idx = torch.arange(x.size(1) - 2304 + 7, x.size(1), 9)
    pred = out[0, idx].argmax(-1)
    require(torch.equal(pred, need) and torch.equal(ids[0, idx, -1], need), "recall")
    print(f"recall={len(need)}/{len(need)} gap=4096")
    # The table must overwrite only an exact match, even over a million bytes.
    s = Stream(m)
    for c in range(1, 9):
        s.push(c)
    s.push(234)
    for _ in range(2**20):
        s.push(0)
    for c in range(1, 9):
        v, _ = s.push(c)
    require(v == 234 and s.xor == 234, v)
    # Replay the same million-gap sequence through the parallel address operator.
    src = torch.tensor([list(range(1, 9)) + [234] + [0] * (2**20) + list(range(1, 9))])
    ids, bits, _ = records(src)
    require(int(ids[0, -1, -1]) == v and int(bits[0, -1] @ (1 << torch.arange(8))) == s.xor, v)
    print(f"memory_gap={2**20} payload={v} xor={s.xor}")


@torch.no_grad()
def parity(m):
    rng = random.Random(372)
    ones = 0
    s = Stream(m)
    for _ in range(4096):
        c = rng.randrange(2)
        ones += c
        require(int(s.step(c)[0].argmax()) == ones % 2, "parity")
    print("parity=4096/4096")


@torch.no_grad()
def arithmetic(m):
    rng = random.Random(371)
    pairs = [(2**128 - 1, 1), (1, 2**128 - 1), (0, 0), (2**128 - 1, 2**128 - 1)]
    pairs.extend((rng.getrandbits(128), rng.getrandbits(128)) for _ in range(8))
    hits = 0
    for a, b in pairs:
        s = Stream(m)
        for j in range(129):
            x = (((a >> j) & 1) << 1) + ((b >> j) & 1)
            y = int(s.step(x)[0].argmax())
            hits += int(y == 4 + (((a + b) >> j) & 1))
            s.step(y)
    require(hits == 129 * len(pairs), ("sum", hits))
    print(f"sum={hits}/{129 * len(pairs)} width=128")


@torch.no_grad()
def delay(m):
    x, truth = delayed_batch(256)
    out, ids, bits, rel, z = m(x, True)
    require(rel[:, 7].all() and not rel[:, 8:].any(), "stale rows")
    y = out[:, 7:].argmax(-1)
    fast = m.emit(m.features(ids, bits), torch.zeros_like(z))[:, 7:]
    require(torch.equal(fast[:128], fast[128:]), "fast-only control")
    require(torch.equal(y, truth), ("delay", int((y == truth).sum())))
    print(f"delay={y.numel()}/{y.numel()} fast_only_ceiling=0.5")


class PrefixIndex:
    """Compressed binary trie. Increase tested bit number along every path."""

    def __init__(self):
        self.root = self.previous = None
        self.nodes = []
        self.depth = 0

    def advance(self, key, byte):
        if self.previous is not None:
            self.nodes[self.previous][1] = byte
        link, path = self.root, []
        while link is not None and len(self.nodes[link]) == 3:
            bit = self.nodes[link][0]
            side = 1 + ((key >> bit) & 1)
            path.append((bit, link, side))
            link = self.nodes[link][side]
        self.depth = max(self.depth, len(path))
        if link is not None and self.nodes[link][0] == key:
            self.previous = link
            return self.nodes[link][1]
        leaf = len(self.nodes)
        self.nodes.append([key, PAD])
        self.previous = leaf
        if link is None:
            self.root = leaf
            return PAD
        diff = key ^ self.nodes[link][0]
        bit = (diff & -diff).bit_length() - 1
        parent, side, subtree = None, None, self.root
        for k, node, slot in path:
            if k > bit:
                break
            parent, side, subtree = node, slot, self.nodes[node][slot]
        children = [subtree, subtree]
        children[(key >> bit) & 1] = leaf
        branch = len(self.nodes)
        self.nodes.append([bit, *children])
        if parent is None:
            self.root = branch
        else:
            self.nodes[parent][side] = branch
        return PAD


def index_check():
    rng = random.Random(372)
    source = rng.randbytes(4096)
    x = torch.tensor([list(source + b"\xff" * 511 + source + b"abcdefghXabcdefghYabcdefgh")])
    ids, bits, _ = records(x)
    index = PrefixIndex()
    key, parity = 0, 0
    for i, c in enumerate(x[0].tolist()):
        key = (key >> 8) | (c << 56)
        val = PAD if i < 7 else index.advance(key, c)
        parity ^= c
        require(val == int(ids[0, i, -1]), ("index", i))
        require(parity == sum(v << j for j, v in enumerate(bits[0, i].tolist())), i)
    require(val == ord("Y") and val != ord("X"), "ambiguous-key counterexample")
    require(len(index.nodes) <= 2 * x.size(1) - 1 and index.depth <= 64, "index bound")
    worst = PrefixIndex()
    for key in [0] + [1 << i for i in range(64)] + [0]:
        worst.advance(key, 42)
    require(worst.depth == 64, worst.depth)
    print(f"index={x.size(1)} depth={index.depth} adversarial={worst.depth} conflicting=X->Y")


def quant_probe():
    """Gradient sanity check on a tiny teacher regression. No packed kernels."""
    torch.manual_seed(370)
    x = torch.randn(512, 64)
    target = F.silu(x @ (torch.randn(64, 64) / 8)) @ (torch.randn(64, 32) / 8)
    H = torch.ones(1, 1)
    for _ in range(6):
        H = torch.kron(H, torch.tensor([[1.0, 1.0], [1.0, -1.0]]))
    H /= 8

    def quant(w, mode):
        if mode == "float":
            return w
        groups = w.T.contiguous().view(-1, 32)
        s = (groups.detach().abs().amax(1, keepdim=True) / 7).clamp_min(1e-8)
        q = ((groups / s).round().clamp(-7, 7) * s).reshape_as(w.T).T
        return q if mode == "round" else w + (q - w).detach()

    for mode in ("float", "round", "ste", "wht_ste"):
        torch.manual_seed(371)
        u = nn.Parameter(torch.randn(64, 64) / 8)
        v = nn.Parameter(torch.randn(64, 32) / 8)
        opt = torch.optim.AdamW([u, v], lr=0.01, weight_decay=0, foreach=False)
        for i in range(101):
            opt.zero_grad(set_to_none=True)
            left, right = (x @ H, H.T @ u) if mode == "wht_ste" else (x, u)
            loss = F.mse_loss(F.silu(left @ quant(right, mode)) @ quant(v, mode), target)
            loss.backward()
            if i == 0:
                start, grad = loss.item(), u.grad.norm().item()
            if i < 100:
                opt.step()
        require(math.isfinite(loss.item()) and ((grad == 0) == (mode == "round")), mode)
        print(f"QAT {mode} grad0={grad:.6f} mse={start:.6f}->{loss.item():.6f}")


def schedule(arm, t):
    # Count useful matrix and state MACs, including output, per training example.
    if arm == "loom":
        return t * (144 * 384 + 16 * 2 * 128 * 3521 // 4)
    if arm == "L":
        return t * (5 * (4 * 128**2 + 3 * 128 * 296) + 128 * 256) + 5 * 128 * t * (t + 1)
    fixed = (
        3 * (128 * 528 + 256 * 4)
        + 128 * 592
        + 9 * 2 * 512 * 16
        + 8 * 512 * 4
        + 4 * 128 * (8 + 1 + 3 * 3 * 32)
        + 128 * 256
        + 3 * 3 * 4096
    )
    idx = 96 * sum(i // 4 for i in range(1, t + 1))
    att = 2 * 128 * sum(min(64, i - i % 4) + i % 4 for i in range(1, t + 1))
    return t * fixed + idx + att


def ledger():
    counts = [
        65536
        + 128
        + 3 * (128 * 528 + 1024 + 32)
        + 128 * 592
        + 160
        + 9 * (1024 * 16 + 512)
        + 8 * 512 * 4
        + 4 * 128 * (9 + 27 * 32),
        65536 + 128 + 5 * (4 * 128**2 + 3 * 128 * 296 + 256),
        256 * 24 + 128 * (3521 * 2 + 16 + 1 + 128) + 256 * 144,
    ]
    require(counts == [962944] * 3, counts)
    require(sum(p.numel() for p in Loom(24, 128, 16, 3521).parameters()) == counts[0], counts)
    plans = [
        ("loom", 2048, ()),
        ("L", 6854, (160, 169, 204, 224, 254)),
        ("Q", 10944, (64, 133, 210, 248, 255)),
    ]
    for arm, full, tail in plans:
        budget = 6 * (full * schedule(arm, 256) + sum(schedule(arm, t) for t in tail))
        require(budget == 11515881062400, budget)
        print(f"stage={arm} params={counts[0]} bytes_trained={256 * full + sum(tail)} FLOP={budget}")
    for d, n, r, h in ((128, 128, 16, 3521), (2048, 2048, 16, 49152)):
        e = (d - 8) // 5
        w = n * d + (n + r) * 256
        params = 256 * e + r * d + d + 2 * d * h + w
        fast = (
            2 * w
            + 5 * 32 * math.ceil(2 * e / 32)
            + 32 * (69 + 3)
            + 4 * d
            + 512
            + 2 * r * d
            + 4 * (n + r)
        )
        slow = 4 * d * h + 16 * r * d + 4 * d + 4 * r * h
        bytes_per = fast + slow // 4
        flops = 2 * (w + r * d) + r * d * h
        print(
            f"d={d} P={params} fast_B={fast} refresh_B={slow} B={bytes_per} F={flops} AI={flops / bytes_per:.9f}"
        )
        for t in (4096, 1048576):
            storage = (2 * t - 1) * 32 + t + 2 * d * (1025 + r) + 32
            print(f"T={t} state_cap={storage}")
    for d, layers, h, v in ((128, 5, 296, 256), (2048, 32, 11520, 248320)):
        w = layers * (4 * d * d + 3 * d * h) + d * v
        p = w + d * v + (2 * layers + 1) * d
        for t in (4096, 1048576):
            kv = 4 * layers * d * t
            f = 2 * w + kv
            b = 2 * (p - d * v) + 2 * d + 2 * v + kv + 4 * layers * d
            print(f"Llama d={d} T={t} P={p} KV={kv} B={b} F={f} AI={f / b:.9f}")


if __name__ == "__main__":
    for typ in (DT, torch.float32, torch.bfloat16):
        checks(typ)
        gradients(typ)
    spectra()
    delay(learn("delay", 80))
    copy_recall(learn("copy", 180))
    arithmetic(learn("sum", 150))
    parity(learn("parity", 70))
    index_check()
    quant_probe()
    ledger()
    print("R4 PASS")
