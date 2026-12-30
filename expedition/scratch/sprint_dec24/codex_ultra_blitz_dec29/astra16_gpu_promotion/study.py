"""Identical initial states, minibatches and instrumentation across solver arms."""

import hashlib
from statistics import mean

import torch
from torch import nn
from torch.nn import functional as F

from common import GYROS, STEPS, TIMES, WAVES, digest, read
from equilibrium import Model, Monitor, audit
from nvml_meter import cleanup


def tensor_sha(*tensors):
    h = hashlib.sha256()
    for t in tensors:
        h.update(t.detach().cpu().contiguous().numpy().tobytes())
    return h.hexdigest()


def state_sha(model):
    return tensor_sha(*model.state_dict().values())


def data_for(seed, wave, device="cuda"):
    wiki = {
        k: torch.tensor([list(bytes.fromhex(h)) for _, _, h in rows])
        for k, rows in read("windows.json").items()
        if k.startswith("wiki")
    }
    rng = torch.Generator().manual_seed(seed + 10000)

    def synthetic(n, t):
        if wave:
            # All positions use the same bit alphabet within a task.
            x = (torch.rand(n, t, generator=rng) < 0.1).long()
            y = x.cumsum(1) % 2
            u = (torch.rand(n, t, generator=rng) < 0.25).long()
            v = u.view(n, -1, 8).cumsum(1).reshape_as(u) % 2
            return torch.cat((256 + x, 258 + u)), torch.cat((y, v))
        phase = torch.randint(32, (n, 1), generator=rng)
        speed = 2 * torch.randint(8, (n, 1), generator=rng) + 1
        z = (phase + speed * torch.arange(t + 1)) % 32
        return z[:, :-1] + 256, z[:, 1:]

    order = torch.cat(
        [torch.randperm(2048, generator=rng) for _ in range(STEPS // 128)]
    )
    wiki["train"] = wiki["wiki_train"][order]
    aux, target = synthetic(STEPS * (8 if wave else 16), 64)
    if wave:

        def interleave(x):
            return x.view(2, STEPS, 8, 64).transpose(0, 1).reshape(-1, 64)

        aux, target = map(interleave, (aux, target))
    wiki.update(aux=aux, target=target)
    for t in TIMES:
        wiki[f"x{t}"], wiki[f"y{t}"] = synthetic(512, t)
    fingerprint = tensor_sha(*(wiki[k] for k in sorted(wiki)))
    return {k: v.to(device) for k, v in wiki.items()}, fingerprint


def init(seed, arm, regime):
    torch.manual_seed(seed)
    model = Model(arm, regime).cuda()
    opt = torch.optim.AdamW(model.parameters(), lr=0.002, weight_decay=0.01, fused=True)
    return model, opt


def train(seed, arm, regime, data, steps):
    model, opt = init(seed, arm, regime)
    mon = Monitor()
    losses = []
    for i in range(steps):
        sl = slice(16 * i, 16 * (i + 1))
        ids = data["train"][sl]
        opt.zero_grad(set_to_none=True)
        h = model(torch.cat((ids[:, :-1], data["aux"][sl])), mon)
        ce = F.cross_entropy(model.head(h[:16]).flatten(0, 1), ids[:, 1:].reshape(-1))
        aux = F.cross_entropy(
            model.aux(h[16:]).flatten(0, 1), data["target"][sl].flatten()
        )
        (ce + aux).backward()
        nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
        opt.step()
        losses.append([ce.item(), aux.item()])
    return model.eval(), losses, mon.data


@torch.no_grad()
def evaluate(model, data):
    mon = Monitor(True)
    scores = {}
    diag = []
    for tag in ("wiki_validation", "wiki_test", "wiki_test128", "wiki_test256"):
        vals = []
        for i, ids in enumerate(data[tag].split(32)):
            h = model(ids[:, :-1], mon, diag if tag == "wiki_test" and i == 0 else None)
            loss = F.cross_entropy(
                model.head(h).flatten(0, 1), ids[:, 1:].reshape(-1), reduction="none"
            )
            vals.extend(loss.reshape(len(ids), -1).mean(1).tolist())
        scores[tag] = dict(windows=vals, nll=mean(vals))
    for t in TIMES:
        y = data[f"y{t}"]
        logits = torch.cat([model.aux(model(b, mon)) for b in data[f"x{t}"].split(32)])
        correct = logits.argmax(-1) == y
        if model.regime == "wave":
            for key, ok in zip(("parity", "chain"), correct.chunk(2)):
                scores[key + str(t)] = dict(
                    terminal=ok[:, -1].sum().item(),
                    per_position=ok.sum(0).tolist(),
                    total=len(ok),
                    accuracy=ok[:, -1].float().mean().item(),
                )
        else:
            loss = F.cross_entropy(logits.flatten(0, 1), y.flatten(), reduction="none")
            vals = loss.view(512, t).mean(1).tolist()
            scores["osc" + str(t)] = dict(
                windows=vals, nll=mean(vals), accuracy=correct.float().mean().item()
            )
    return dict(scores=scores, learned=diag, solves=mon.data)


@torch.no_grad()
def decode(model, data):
    mon = Monitor()
    generated = []
    for prompt in data["wiki_test"][:4, :1].split(1):
        x = prompt
        for _ in range(64):
            pred = model.head(model(x, mon)[:, -1]).argmax(1, keepdim=True)
            x = torch.cat([x, pred], 1)
        generated.append(x.tolist()[0])
    return dict(solves=mon.data, output_sha=digest(generated))


def configure():
    # Deterministic FP32 attention, also used when re-training E3 in memory.
    torch.backends.cuda.enable_flash_sdp(False)
    torch.backends.cuda.enable_mem_efficient_sdp(False)
    torch.backends.cuda.enable_cudnn_sdp(False)


def study(board, pre, wave):
    configure()
    output = []
    arms = WAVES if wave else GYROS
    for i, seed in enumerate(pre["seeds"]):
        data, pin = data_for(seed, wave)
        for regime in ["wave"] if wave else ["L", "H"]:
            for j in range(4):
                arm = arms[(i + j) % 4]
                errors = audit(arm, regime)
                prefix = f"{seed}/{regime}/{arm}/"
                warm, _, _ = train(seed, arm, regime, data, 4)
                del warm
                cleanup()
                (model, losses, solves), m = board.measure(
                    prefix + "train",
                    STEPS * 32 * 64,
                    lambda data=data: train(seed, arm, regime, data, STEPS),
                )
                ev = evaluate(model, data)
                dec, dm = board.measure(
                    prefix + "decode",
                    256,
                    lambda model=model, data=data: decode(model, data),
                )
                rec = dict(
                    seed=seed,
                    regime=regime,
                    arm=arm,
                    data_sha=pin,
                    parameters=sum(p.numel() for p in model.parameters()),
                    vjp=errors,
                    state_sha=state_sha(model),
                    losses=losses,
                    train=solves,
                    train_ms_step=m["wall_s"] * 1000 / STEPS,
                    decode=dec,
                    decode_ms_tok=dm["wall_s"] * 1000 / 256,
                    evaluation=ev,
                    status="REJECTED_DIRECT_RESCUE"
                    if regime == "H" and arm == "WrongSign"
                    else "CONVERGED",
                )
                output.append(rec)
                print(
                    prefix,
                    rec["train_ms_step"],
                    ev["scores"]["wiki_test"]["nll"],
                    m["energy_tok_per_j"],
                    flush=True,
                )
                del model
                cleanup()
        del data
    return output
