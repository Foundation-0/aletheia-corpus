"""Inference only, on previously unscored frames."""

import torch
import numpy as np
from torch.nn import functional as F
import net
import datasets as ds
from shared import OUT, K, save, record
from train_net import images


def cnn():
    m = net.UNet(11)
    m.load_state_dict(
        torch.load(OUT / "cnn.pth", map_location="cpu", weights_only=True)
    )
    return m.to(device="cuda", memory_format=torch.channels_last).eval()


def predict():
    m = cnn()
    p, ids = ds.load(K, "test")
    x = images(p, (256, 192))
    scores = []
    full = []
    for i, batches in enumerate([x, x.flip(3)]):
        v = []
        for b in batches.split(12):
            z = m(b).softmax(1)
            v.append(F.adaptive_avg_pool2d(z, ds.GRID).movedim(1, 3).half())
            if i == 0:
                y = F.interpolate(
                    z, size=p.shape[1:3], mode="bilinear", align_corners=False
                )
                full.append(y.argmax(1).byte().cpu().numpy())
        scores.append(torch.cat(v).cpu().numpy())
    save("cnn.npz", ids=ids, scores=np.stack(scores), fine=np.concatenate(full))
    record("cnn", ["cnn.pth", "cnn.npz"])


if __name__ == "__main__":
    predict()
