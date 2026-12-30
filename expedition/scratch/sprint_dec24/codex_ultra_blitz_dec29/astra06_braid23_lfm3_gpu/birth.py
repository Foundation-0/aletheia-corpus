"""Compact byte-language and graph experiment, exact feature lane at birth."""

import math, sys, random, hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import plan, PRE, REL, start, check, torch, clear
from torch import nn
import torch.nn.functional as F
from tokenizers import Tokenizer

ARMS = [
    "static",
    "unpaired",
    "global_cosine",
    "reset_cosine",
    "df_eff",
    "paired",
    "shuffled",
    "dead",
]


def graphs(rng):
    # Independent BFS labels. Adjacency is presented as six row-mask tokens.
    seen = set()
    rows = []
    labels = []
    while len(rows) < 3072:
        edges = tuple(
            sum(1 << j for j in range(6) if i != j and rng.random() < 0.215)
            for i in range(6)
        )
        if edges in seen:
            continue
        seen.add(edges)
        bfs = [0]
        for i in bfs:
            for j in range(6):
                if edges[i] & (1 << j) and j not in bfs:
                    bfs.append(j)
        labels.append(int(5 in bfs))
        rows.append(edges)
    x = torch.tensor(rows, device="cuda")
    y = torch.tensor(labels, device="cuda")
    reach = (x[..., None] >> torch.arange(6, device="cuda")) & 1
    for k in range(6):
        reach = reach | (reach[:, :, k, None] & reach[:, None, k, :])
    check(torch.equal(reach[:, 0, 5], y), "BFS vs closure")
    feat = F.pad((2 * reach.flatten(1) - 1).double(), (0, 28))
    return (
        x + 256,
        y,
        feat,
        hashlib.sha256(bytes(v for row in rows for v in row)).hexdigest(),
    )


def textdata(data, tok, split):
    sequences = []
    for item in data["windows"]:
        if item["split"] != split:
            continue
        s = list(tok.decode(item["ids"], skip_special_tokens=False).encode())
        sequences.extend(s[j : j + 17] for j in range(0, len(s) - 16, 17))
    rows = torch.tensor(sequences, device="cuda")
    return rows[:, :-1], rows[:, -1]


class Backbone(nn.Module):
    def __init__(self):
        super().__init__()
        self.embedding = nn.Embedding(320, 48)
        self.gru = nn.GRU(48, 64, batch_first=True)
        self.language = nn.Linear(64, 256)
        self.graph = nn.Linear(64, 2)

    def forward(self, x, graph):
        _, h = self.gru(self.embedding(x))
        return (self.graph if graph else self.language)(h[0]), h[0]


def fixed_block(h):
    x = h.double()
    for k in (1, 2, 4, 8, 16, 32):
        a, b = x.reshape(-1, 2, k).unbind(1)
        x = torch.stack((a + b, a - b), 1)
    return x.reshape(-1, 64) / 8


def freeze(seed, data, tok):
    torch.manual_seed(seed)
    rnd = random.Random(seed * 10000 + data["seed"])
    x, y = textdata(data, tok, "train")
    a, b = textdata(data, tok, "test")
    graph, label, features, finger = graphs(rnd)
    net = Backbone().cuda()
    opt = torch.optim.AdamW(net.parameters(), lr=0.004)

    def ids(size, n=64):
        return torch.randint(size, (n,) if isinstance(n, int) else n, device="cuda")

    for _ in range(96):
        i = ids(len(x))
        j = ids(2048)
        opt.zero_grad(set_to_none=True)
        loss = (
            F.cross_entropy(net(x[i], False)[0], y[i])
            + F.cross_entropy(net(graph[j], True)[0], label[j])
        ) / 2
        loss.backward()
        opt.step()
    net.requires_grad_(False).eval()

    def collect(xx, yy, sl):
        lang, h = net(xx, False)
        gr, _ = net(graph[sl], True)
        return (lang.double(), fixed_block(h), yy), (
            gr.double(),
            features[sl],
            label[sl],
        )

    train = collect(x, y, slice(0, 2048))
    test = collect(a, b, slice(2048, None))
    ii = ids(len(x), (128, 64))
    jj = ids(2048, (128, 64))
    batches = [
        tuple(v[idx] for task, idx in zip(train, [i, j]) for v in task)
        for i, j in zip(ii, jj)
    ]
    w = torch.randn(64, 258, dtype=torch.double, device="cuda") * 0.02
    return (
        batches,
        test,
        w,
        dict(
            graph_sha256=finger,
            train_bytes=len(x),
            test_bytes=len(a),
            graph_train=2048,
            graph_test=1024,
        ),
    )


def outputs(batch, w, v, arm):
    a, x, _, b, z, _ = batch
    if arm == "static":
        return a, b

    def branch(p):
        if arm == "dead":
            return (x @ p[:, :256]) * 0, (z @ p[:, 256:]) * 0
        return x @ p[:, :256], z @ p[:, 256:]

    u, t = branch(w)
    if arm == "unpaired":
        return a + u, b + t
    r, s = branch(v)
    return a + (u - r), b + (t - s)


def ce(pair, batch):
    return 0.5 * (
        F.cross_entropy(pair[0], batch[2]) + F.cross_entropy(pair[1], batch[5])
    )


def schedule(arm, i):
    if i == 0:
        return 1e-5
    f = i / 128
    if arm == "global_cosine":
        f = 0.75 + 0.25 * f
    if arm in ("global_cosine", "reset_cosine"):
        return 0.025 * (1 + math.cos(math.pi * f))
    return 0.05


def probe(batch, arm, w, v):
    a, x, y, b, z, t = batch
    before = outputs(batch, w, v, arm)
    base = ce((a, b), batch)
    loss = ce(before, batch)
    rec = dict(
        shock=float((loss - base).detach()),
        logit_shock=max((o - p).abs().max().item() for o, p in zip(before, [a, b])),
    )
    if arm == "static":
        return rec
    params = [w] if arm == "unpaired" else [w, v]
    grads = torch.autograd.grad(loss, params)
    eta = schedule(arm, 0)
    with torch.no_grad():
        g = grads[0]
        expected = -eta * sum(h.square().sum() for h in grads)
        after = outputs(
            batch, w - eta * g, v if len(grads) == 1 else v - eta * grads[1], arm
        )
        actual = ce(after, batch) - loss
        bound = (
            eta**2
            * 0.5
            * (
                (x @ g[:, :256]).square().sum(-1).mean()
                + (z @ g[:, 256:]).square().sum(-1).mean()
            )
        )
        rec.update(
            eta=eta,
            g2=g.square().sum().item(),
            predicted=expected.item(),
            actual=actual.item(),
            residual=(actual - expected).item(),
            bound=bound.item(),
            opposite=(g + grads[1]).abs().max().item() if len(grads) == 2 else None,
        )
    return rec


def run_arm(board, arm, batches, test, init):
    w0 = init
    v0 = init.roll(1, 0) if arm == "shuffled" else init
    w = w0.clone().requires_grad_()
    v = v0.clone().requires_grad_()
    lam = 1.02 if arm == "df_eff" else 0.01
    rec = probe(batches[0], arm, w, v)

    with torch.no_grad():
        held = test[0] + test[1]
        before = outputs(held, w, v, arm)
        rec["held_bit_errors"] = sum(
            int((u.view(torch.int64) != z.view(torch.int64)).sum())
            for u, z in zip(before, (held[0], held[3]))
        )
        rec["held_shock"] = float(ce(before, held) - ce((held[0], held[3]), held))

    def train():
        params = [w] if arm == "unpaired" else [w, v]
        origins = [w0, v0]
        for i, batch in enumerate(batches):
            loss = ce(outputs(batch, w, v, arm), batch)
            if arm == "static":
                continue
            grads = torch.autograd.grad(loss, params)
            with torch.no_grad():
                for p, d, anchor in zip(params, grads, origins):
                    p.add_(d + lam * (p - anchor), alpha=-schedule(arm, i))

    _, power = board.measure(128 * 128, train)
    with torch.no_grad():
        batch = test[0] + test[1]
        a, b = outputs(batch, w, v, arm)
        nll = F.cross_entropy(a, batch[2]).item()
        graph = F.cross_entropy(b, batch[5]).item()
        kl = F.kl_div(
            a.log_softmax(-1),
            batch[0].log_softmax(-1),
            log_target=True,
            reduction="batchmean",
        ).item()
        correct = int((b.argmax(-1) == batch[5]).sum())
        brier = (b.softmax(-1)[:, 1] - batch[5]).square().mean().item()
    return dict(
        birth=rec,
        lambda_disp=lam,
        joint=0.5 * (nll + graph),
        nll=nll,
        ppl=math.exp(nll),
        kl_base=kl,
        graph_nll=graph,
        correct=correct,
        brier=brier,
        power=power,
    )


def execute(board):
    tok = Tokenizer.from_file(str(REL / "tokenizer.json"))
    out = {}
    for source in PRE["graph"]["lineages"]:
        name = source["name"]
        data = plan(name)
        out[name] = {}
        for j, seed in enumerate(PRE["seeds"]["birth"]):
            batches, test, init, meta = freeze(seed, data, tok)
            results = {}
            order = ARMS[j * 3 :] + ARMS[: j * 3]
            for arm in order:
                results[arm] = run_arm(board, arm, batches, test, init)
            out[name][seed] = dict(arms=results, order=order, **meta)
            print(
                name,
                seed,
                results["paired"]["birth"],
                results["paired"]["correct"],
                flush=True,
            )
            del test, batches, init
            clear()
    return out


if __name__ == "__main__":
    start("birth", execute)
