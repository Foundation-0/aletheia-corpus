"""Fit from train.x and train.y only. The schedule never reads query images or labels."""

import argparse
import math
import time
from pathlib import Path

import torch
from torch.nn import functional as F

from model import ARCH, ResNet, images, raw_tensor, simulate_quantization

# Epochs, peak learning rate at batch size 512, weight decay, CutMix probability.
RECIPES = {
    "small": (450, 0.18, 0.0002, 0.20),
    "medium": (350, 0.30, 0.0005, 0.50),
    "large": (300, 0.35, 0.0005, 0.65),
}


class Crops:
    def __init__(self, train):
        self.x = F.pad(train, (4, 4, 4, 4), "reflect").permute(0, 2, 3, 1).to(torch.bfloat16)
        self.axis = torch.arange(32, device="cuda")

    def __call__(self, ids, cutmix):
        b = ids.numel()
        shape = (b, 1, 1)
        row, col = torch.randint(9, (2, *shape), device="cuda")
        flip = torch.rand(shape, device="cuda") < 0.5
        u = row + self.axis[:, None]
        v = col + torch.where(flip, 31 - self.axis, self.axis)
        batch = self.x[ids[:, None, None], u, v]
        # Swap a square between partners. Use its actual area for the targets.
        cy, cx, radius, draw = torch.rand(4, device="cuda")
        radius = 16 * radius.sqrt()
        mask = (
            ((self.axis[:, None] - cy * 32).abs() < radius)
            & ((self.axis - cx * 32).abs() < radius)
            & (draw < cutmix)
        )
        batch = torch.where(mask[:, :, None], batch.flip(0), batch)
        return batch.permute(0, 3, 1, 2), mask.float().mean()


def fit(args):
    torch.manual_seed(args.seed)
    torch.set_num_threads(1)
    torch.backends.cudnn.benchmark = True
    config = ARCH[args.arch]
    epochs, peak, decay, probability = RECIPES[config.recipe]
    x = images(args.data / "train.x", "cuda")
    labels = raw_tensor(args.data / "train.y").long()
    assert len(x) == len(labels) and len(x) in (45000, 50000)
    targets = F.one_hot(labels, 100).float().cuda() * 0.9 + 0.001
    crops = Crops(x)
    net = ResNet(args.arch).to(device="cuda", memory_format=torch.channels_last)
    if config.qat:
        simulate_quantization(net)
    parameters = list(net.parameters())
    decay_params = [p for p in parameters if p.ndim > 1]
    velocity = [torch.zeros_like(p) for p in parameters]
    ema = [p.detach().clone() for p in parameters]

    batch = 512
    indices = torch.arange(batch, device="cuda")
    lr = torch.zeros((), device="cuda")
    cutmix = torch.zeros_like(lr)

    def step():
        net.zero_grad(set_to_none=True)
        inputs, area = crops(indices, cutmix)
        y = targets[indices]
        y = torch.lerp(y, y.flip(0), area)
        with torch.autocast("cuda", torch.bfloat16):
            logits = net(inputs)
        loss = F.cross_entropy(logits.float(), y)
        loss.backward()
        with torch.no_grad():
            # Nesterov SGD with momentum 0.9.
            gradients = [p.grad for p in parameters]
            torch._foreach_add_([p.grad for p in decay_params], decay_params, alpha=decay)
            torch._foreach_mul_(velocity, 0.9)
            torch._foreach_add_(velocity, gradients)
            torch._foreach_add_(gradients, velocity, alpha=0.9)
            torch._foreach_mul_(gradients, lr)
            torch._foreach_sub_(parameters, gradients)
        return loss

    # The indices, learning rate and CutMix probability are GPU tensors,
    # so a replay of this graph can execute the entire minibatch update.
    for _ in range(5):
        step()
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph):
        loss = step()
    # The warm-up above used zero learning rate.
    bn = [m for m in net.modules() if isinstance(m, torch.nn.BatchNorm2d)]
    torch._foreach_zero_(velocity)
    for m in bn:
        m.reset_running_stats()

    batches = math.ceil(len(x) / batch)
    padding = batches * batch - len(x)
    started = time.monotonic()
    with torch.no_grad():
        for epoch in range(epochs):
            perm = torch.randperm(len(x), device="cuda")
            batches_of_ids = torch.cat((perm, perm[:padding])).view(batches, batch)
            cutmix.fill_(probability * min(1.0, (epochs - epoch - 1) / (0.15 * epochs)))
            for i, ids in enumerate(batches_of_ids):
                t = epoch + (i + 1) / batches
                multiplier = t / 5 if t <= 5 else math.cos(0.5 * math.pi * (t - 5) / (epochs - 5)) ** 2
                lr.fill_(peak * multiplier)
                indices.copy_(ids)
                graph.replay()
            torch._foreach_lerp_(ema, parameters, 0.2)
            if epoch == 0 or (epoch + 1) % 25 == 0:
                value = loss.item()
                if not math.isfinite(value):
                    raise RuntimeError("nonfinite training loss")
                print(
                    f"epoch {epoch + 1}/{epochs} loss {value:.4f} elapsed {time.monotonic() - started:.1f}s",
                    flush=True,
                )

        torch._foreach_copy_(parameters, ema)
        # Match BN statistics to the averaged weights on clean training images.
        for m in bn:
            m.reset_running_stats()
            m.momentum = None
        with torch.autocast("cuda", torch.bfloat16):
            for part in x.split(batch):
                net(part)
    if config.qat:
        simulate_quantization(net, enable=False)
    weights = {k: v.cpu().contiguous() for k, v in net.state_dict().items()}
    torch.save(
        {"arch": args.arch, "seed": args.seed, "trained_on": len(x), "model": weights}, args.checkpoint
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=ARCH)
    parser.add_argument("data", type=Path)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--seed", type=int, default=2026)
    args = parser.parse_args()
    with torch.cuda.stream(torch.cuda.Stream()):
        fit(args)
