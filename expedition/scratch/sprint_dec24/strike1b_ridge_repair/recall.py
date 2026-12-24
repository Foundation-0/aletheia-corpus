import math

from common import emit, sync, t
from models import LM, F

B = 2
N = 4096
STEPS = 500
TEST_EPISODES = 512


def batch(model, bank, rng, rho=0.8):
    device = bank.device
    args = dict(device=device, generator=rng)
    b = B
    basis = t.linalg.qr(t.randn(b, 64, 49, **args)).Q.mT
    keys = math.sqrt(rho) * basis[:, :1] + math.sqrt(1 - rho) * basis[:, 1:]
    ids = t.randint(256, (b, 48), **args)
    order = t.rand((b, 48), **args).argsort(1)
    q = keys.gather(1, order[:, :, None].expand(-1, -1, 64))
    y = ids.gather(1, order)
    # Full snippets taken from document interiors. No wraparound or padding.
    row = t.randint(len(bank), (b,), **args)
    x = bank.index_select(0, row)
    x[:, model.definitions] = ids
    x[:, model.queries] = 0
    return x, keys, q, y


def snippets(docs, device="cuda"):
    buf = b"".join(d[: len(d) // N * N] for d in docs)
    return t.frombuffer(bytearray(buf), dtype=t.uint8).long().view(-1, N).to(device)


@t.no_grad()
def test(model, bank, seed):
    model.eval()
    rng = t.Generator(device="cuda").manual_seed(10000 + seed)
    hits = t.zeros(48, device="cuda", dtype=t.long)
    shuffled = t.zeros_like(hits)
    cosine = []
    for i in range(TEST_EPISODES // B):
        x, k, q, y = batch(model, bank, rng)
        cosine.append(((k @ k.mT).sum((-1, -2)) - 48) / (48 * 47))
        with t.autocast("cuda", t.bfloat16):
            logits = model(x, k, q)
            hits += (logits.argmax(-1) == y).sum(0)
            if i < 16:
                alt = x.clone()
                alt[:, model.definitions] = x[:, model.definitions].roll(1, 1)
                changed = model(alt, k, q)
                shuffled += (changed.argmax(-1) == y).sum(0)
                if i == 0:
                    sensitivity = float((changed - logits).abs().max())
    return dict(
        correct=int(hits.sum()),
        total=TEST_EPISODES * 48,
        accuracy=int(hits.sum()) / (TEST_EPISODES * 48),
        cosine=float(t.cat(cosine).mean()),
        hits_by_query=hits.tolist(),
        shuffled_accuracy=int(shuffled.sum()) / (16 * B * 48),
        value_swap_max_abs=sensitivity,
    )


def fit(train, test_bank, kind, seed):
    t.manual_seed(seed)
    model = LM(kind, N, B, True).cuda()
    initial = model.gates()
    opt = t.optim.AdamW(model.parameters(), lr=0.0006, fused=True)
    rng = t.Generator(device="cuda").manual_seed(seed + 5000)
    history = []
    start = sync()
    for step in range(STEPS):
        x, k, q, y = batch(model, train, rng)
        opt.zero_grad(set_to_none=True)
        with t.autocast("cuda", t.bfloat16):
            logits = model(x, k, q)
            loss = F.cross_entropy(logits.flatten(0, 1), y.flatten())
        loss.backward()
        norm = t.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        if not step or (step + 1) % 100 == 0:
            history.append(
                [
                    step + 1,
                    float(loss.detach()),
                    float((logits.argmax(-1) == y).float().mean()),
                    float(norm),
                ]
            )
            assert math.isfinite(history[-1][1] + float(norm)), history
    seconds = sync() - start
    result = test(model, test_bank, seed)
    emit(
        "recall",
        seed=seed,
        L=N,
        kind=kind,
        parameters=model.params,
        steps=STEPS,
        batch=B,
        train_s=seconds,
        history=history,
        evaluation=result,
        initial=initial,
        gates=model.gates(),
    )
