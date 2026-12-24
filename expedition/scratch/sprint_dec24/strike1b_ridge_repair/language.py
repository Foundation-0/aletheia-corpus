import hashlib
import math

from common import emit, sync, t
from models import LM, F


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
