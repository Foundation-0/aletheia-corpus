"""Pre-specified CNN controls. Separate from the non-neural test."""

import math
import numpy as np
import cv2
import torch
from torch.nn import functional as F
import datasets as ds
from shared import K, save, record, OUT, log
import net


def images(x, size=None, gray=False):
    if size is not None:
        x = np.stack([cv2.resize(p, size, interpolation=cv2.INTER_AREA) for p in x])
    if gray:
        x = x[:, :, :, :1].copy()
    return (
        torch.as_tensor(x, device="cuda")
        .permute(0, 3, 1, 2)
        .float()
        .div_(127.5)
        .sub_(1)
    )


def train(model, total, lr, batches, objective):
    model.to(device="cuda", memory_format=torch.channels_last)
    model.train()
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.01, fused=True)
    warm = total // 12
    losses = []
    curves = []
    for i, batch in enumerate(batches):
        ratio = min(1.0, (1 + i) / warm)
        factor = (
            0.01
            + 0.99
            * ratio
            * (1.0 + math.cos(max(0, i - warm) * math.pi / (total - warm)))
            * 0.5
        )
        opt.param_groups[0]["lr"] = lr * factor
        opt.zero_grad(set_to_none=True)
        with torch.enable_grad():
            with torch.autocast("cuda", torch.bfloat16):
                loss = objective(model, *batch)
            loss.backward()
        opt.step()
        losses.append(loss.detach())
        if i % (total // 40) == 0 or i == total - 1:
            losses = torch.stack(losses)
            assert torch.isfinite(losses).all()
            curves.append(dict(step=i + 1, loss=float(losses.mean())))
            log(i + 1, total, curves[-1]["loss"])
            losses = []
    assert i + 1 == total
    model.eval()
    with (OUT / "cnn.pth").open("xb") as f:
        torch.save(model.state_dict(), f)
    record(
        "cnn-fit",
        ["cnn.pth"],
        steps=total,
        parameters=sum(p.numel() for p in model.parameters()),
        curves=curves,
    )


def omni():
    im, keys = ds.load(K, "background")
    x = images(im, (32, 32), True)
    labs = [p.rsplit("/", 1)[0] for p in keys]
    cls, index = np.unique(labs, return_inverse=True)
    assert len(cls) == 964 and np.array_equal(index, np.repeat(np.arange(len(cls)), 20))
    x = x.reshape(-1, 20, 1, 32, 32)
    y = torch.arange(20, device="cuda").repeat_interleave(5).repeat(2)

    def batches():
        for _ in range(5000):
            c = torch.randperm(len(x), device="cuda")[:40]
            j = torch.rand(40, 20, device="cuda").topk(6).indices
            yield (x[c[:, None], j].flatten(0, 1),)

    def objective(model, u):
        z = model(u).float().reshape(2, 20, 6, -1)
        z = F.normalize(z, dim=-1)
        s = z[:, :, 1:].flatten(1, 2) @ z[:, :, 0].mT
        return F.cross_entropy(s.flatten(0, 1) * 40, y)

    model = net.letters()
    train(model, 5000, 0.002, batches(), objective)

    def embed(split):
        u, p = ds.load(K, split)
        return F.normalize(model(images(u, (32, 32), True))).view(20, 20, -1), p

    a, _ = embed("train")
    b, keys = embed("test")
    save("cnn.npz", ids=keys, scores=(b @ a.mT).cpu().numpy())


def fashion():
    u, rows = ds.load(K)
    x = images(u, gray=True)
    lab, keys = ds.load(K, label=True)
    assert np.array_equal(keys, rows)
    y = torch.tensor(lab, device="cuda", dtype=torch.long)
    c = torch.arange(28, device="cuda")[None, :]
    xp = F.pad(x, (2, 2, 2, 2), value=-1)

    def batches():
        for _ in range(40):
            for i in torch.randperm(len(x), device="cuda").split(512):
                f = torch.where(torch.rand(len(i), 1, device="cuda") < 0.5, c, 27 - c)
                v, h = torch.randint(5, (2, len(i), 1), device="cuda")
                crop = xp[i[:, None, None], 0, (c + v)[:, :, None], (f + h)[:, None, :]]
                yield crop[:, None], y[i]

    model = net.clothes()
    train(
        model,
        40 * math.ceil(len(x) / 512),
        0.003,
        batches(),
        lambda m, a, b: F.cross_entropy(m(a), b),
    )
    u, keys = ds.load(K, "test")
    s = torch.cat([model(batch) for batch in images(u, gray=True).split(512)])
    save("cnn.npz", ids=keys, scores=s.cpu().numpy())


if __name__ == "__main__":
    torch.backends.cudnn.allow_tf32 = True
    (fashion if K == "fashion" else omni)()
    record("cnn", ["cnn.pth", "cnn.npz"])
