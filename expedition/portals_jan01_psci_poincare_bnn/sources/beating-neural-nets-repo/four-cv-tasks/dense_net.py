"""Same U-Net for both dense targets. Input augmentations are label-aligned."""

import math

import cv2
import numpy as np
import torch
from torch.nn import functional as F
import datasets as ds
from shared import K, save, record
import net
from train_net import train, images

STREET = K == "camvid"


def augment(x, y):
    p = torch.rand(9, len(x), device=x.device)
    scale = 0.8 + 0.4 * p[0]
    theta = x.new_zeros(len(x), 2, 3)
    theta[:, 0, 0] = scale * (2 * (p[1] > 0.5).int() - 1)
    theta[:, 1, 1] = scale
    theta[:, :, 2] = 0.2 * (p[2:4].T - 0.5)
    grid = F.affine_grid(theta, x.shape, align_corners=False)
    x = F.grid_sample(x, grid, padding_mode="reflection", align_corners=False)
    y = F.grid_sample(
        y,
        grid,
        mode="nearest" if STREET else "bilinear",
        padding_mode="reflection",
        align_corners=False,
    )
    chan = 0.1 * (p[6:].T[:, :, None, None] - 0.5)
    x = (
        x * (0.8 + 0.4 * p[4, :, None, None, None])
        + chan
        + 0.4 * (p[5, :, None, None, None] - 0.5)
    )
    return x.clamp_(-1, 1), y


def main():
    rgb, ids = ds.load(K)
    size = (256, 192)
    x = images(rgb, size)
    labels, keys = ds.load(K, label=True)
    assert np.array_equal(ids, keys)
    if not STREET:
        assert labels.min() > 0
        labels = np.log(labels.astype("f") * 0.001)
    small = np.stack(
        [
            cv2.resize(
                p, size, interpolation=cv2.INTER_NEAREST if STREET else cv2.INTER_AREA
            )
            for p in labels
        ]
    )
    y = torch.as_tensor(small, device="cuda").float()[:, None]
    if STREET:
        count = y.flatten().long().bincount()[:11].float()
        weight = count.rsqrt()
        weight /= weight.mean()
        classes = torch.arange(11, device="cuda")[None, :, None, None]

    def objective(m, a, b):
        s = m(a).float()
        if STREET:
            ce = F.cross_entropy(s, b[:, 0].long(), weight=weight, ignore_index=11)
            truth = b == classes
            prob = s.softmax(1) * (b != 11)
            dims = 0, 2, 3
            agree = (prob * truth).sum(dims)
            dice = (2 * agree + 1) / ((prob + truth).sum(dims) + 1)
            return ce + 0.5 * (1 - dice.mean())
        loss = (s - b).abs().mean()
        for k in [1, 2, 4, 8]:
            sm, gt = (v[:, :, ::k, ::k] for v in (s, b))
            for d in [2, 3]:
                loss = loss + 0.25 * torch.diff(sm - gt, dim=d).abs().mean()
        return loss

    def batches():
        for _ in range(120):
            for i in torch.randperm(len(x), device="cuda").split(16):
                yield augment(x[i], y[i])

    model = net.UNet(11 if STREET else 1)
    train(model, 120 * math.ceil(len(x) / 16), 0.002, batches(), objective)

    rgb, keys = ds.load(K, "test")
    x = images(rgb, size)
    scores = []
    fine = []
    for flip in [False, True]:
        maps = []
        for a in x.split(12):
            s = model(a.flip(3) if flip else a)
            if STREET:
                s = s.softmax(1)
            maps.append(s)
        s = torch.cat(maps)
        scores.append(
            F.adaptive_avg_pool2d(s, ds.GRID).permute(0, 2, 3, 1).half().cpu().numpy()
        )
        if not flip:
            for a in s.split(16):
                if STREET:
                    v = (
                        F.interpolate(
                            a, size=rgb.shape[1:3], mode="bilinear", align_corners=False
                        )
                        .argmax(1)
                        .byte()
                    )
                else:
                    # Log depth before interpolation, stored in millinats.
                    v = (a[:, 0] * 1000).round().clamp(-32000, 32000).short()
                fine.append(v.cpu().numpy())
    save("cnn.npz", ids=keys, scores=np.stack(scores), fine=np.concatenate(fine))
    record("cnn", ["cnn.npz", "cnn.pth"])


if __name__ == "__main__":
    torch.backends.cudnn.allow_tf32 = True
    main()
