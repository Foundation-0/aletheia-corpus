import time

begin = time.monotonic()
import sys, math, hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from runtime import ROOT, execute, torch, canonical, digest, require
from cdqi_1m_models import Model
from cdqi_1m_protocol import ALL, TASKS, rows, IGNORE


def schedule(i, peak, limit):
    return peak * min(1, i / 64) * (0.55 + 0.45 * math.cos(math.pi * max(i - 64, 0) / (limit - 64)))


def panel(seed):
    return torch.tensor([r for t in TASKS for r in rows(seed, 128, t)], device="cuda")


@torch.no_grad()
def probe(model, data):
    x, y = data.unbind(1)
    pred = model(x).argmax(-1)
    return (pred == y).sum(1).view(4, -1).sum(1) / ((y != IGNORE).sum(1).view(4, -1).sum(1))


def rates(values):
    return {
        **{t + "_128": v for t, v in zip(TASKS, values, strict=True)},
        "non_state_macro_128": (values[0] + values[2] + values[3]) / 3,
    }


def train(monitor):
    torch.manual_seed(seed)
    model = Model(arm, seed).cuda()
    lr = torch.zeros((), device="cuda")
    opt = torch.optim.AdamW(
        [
            dict(
                params=[p for p in model.parameters() if (p.ndim >= 2) == d],
                weight_decay=0.1 if d else 0.0,
            )
            for d in (True, False)
        ],
        lr=lr,
        betas=(0.9, 0.95),
        fused=True,
        capturable=True,
    )
    data = panel(seed)
    small = data.view(4, 64, 2, 128)[:, :4].reshape(-1, 2, 128).contiguous()
    inp = torch.empty((16, 2, 128), device="cuda", dtype=torch.long)
    x, y = inp.unbind(1)

    def update():
        opt.zero_grad(set_to_none=True)
        with torch.autocast("cuda", dtype=torch.bfloat16):
            z = model(x).float()
            # R1 sqrt-token CE, with every row supervised by construction.
            mask = y == IGNORE
            root = (~mask).sum(1).float().sqrt()
            sel = z.log_softmax(-1).gather(-1, y.masked_fill(mask, 0).unsqueeze(-1)).squeeze(-1)
            loss = (-sel.masked_fill(mask, 0).sum(1) / root).sum() / root.sum()
        loss.backward()
        norm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        return torch.cat([loss.detach()[None], norm[None], probe(model, small)])

    graph = torch.cuda.CUDAGraph()
    streak = 0
    first = None
    h = hashlib.sha256()
    path = ROOT / (tag + ".jsonl")
    with path.open("x") as f:
        for i in range(1, limit + 1):
            batch = rows(seed, 128, "train", i - 1)
            h.update(canonical(batch).encode())
            inp.copy_(torch.tensor(batch, dtype=torch.long))
            rate = schedule(i, peak, limit)
            lr.fill_(rate)
            if i <= 4:
                out = update()
            else:
                if i == 5:
                    opt.zero_grad(set_to_none=True)
                    with torch.cuda.graph(graph, stream=torch.cuda.current_stream()):
                        out = update()
                graph.replay()
            loss, norm, *vals = out.tolist()
            item = dict(step=i, lr=rate, loss=loss, grad_norm=norm, **rates(vals))
            stop = tag.startswith("pilot") and time.monotonic() - begin > 78
            if i % 64 == 0 or stop:
                full = rates(probe(model, data).tolist())
                item["full"] = full
                ok = full["non_state_macro_128"] >= 0.90
                if ok and first is None:
                    first = i
                streak = streak + 1 if ok else 0
                print(
                    tag,
                    i,
                    round(time.monotonic() - begin, 2),
                    *(round(v, 4) for v in [loss, norm, *full.values()]),
                    flush=True,
                )
                f.flush()
            print(canonical(item), file=f)
            monitor.check()
            if stop or streak >= 2:
                break
    require(
        all(
            int(opt.state[p]["step"].item()) == i and bool(p.isfinite().all()) for p in model.parameters()
        ),
        "updates",
    )
    sha = None
    if dest != "-":
        file = Path(dest) / (tag + ".pt")
        require(file.parent.resolve().parent == Path("/tmp") and not file.exists(), "temporary only")
        torch.save(model.state_dict(), file)
        sha = digest(file.read_bytes())
    return dict(
        arm=arm,
        seed=seed,
        parameters=model.count,
        steps=i,
        peak=peak,
        limit=limit,
        steps_to_90pct=first,
        tokens_to_90pct=first * 2048 if first else None,
        confirmed=streak >= 2,
        full=full,
        data_sha256=h.hexdigest(),
        trajectory_sha256=digest(path.read_bytes()),
        weights_sha256=sha,
    )


if __name__ == "__main__":
    tag, arm, seed, peak, limit, dest = sys.argv[1:]
    seed, peak, limit = int(seed), float(peak), int(limit)
    require(arm in ALL and seed in (370, 371) and limit % 64 == 0, "config")
    execute(tag, train)
