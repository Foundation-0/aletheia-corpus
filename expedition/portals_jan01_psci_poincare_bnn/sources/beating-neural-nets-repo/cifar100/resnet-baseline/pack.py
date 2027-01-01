"""Export a checkpoint to the two-file format used by infer.c (run + model)."""

import argparse
import struct
from pathlib import Path

import numpy as np
import torch
from torch.nn.utils.fusion import fuse_conv_bn_eval

from model import (
    ARCH,
    LOW_BITS,
    MEAN,
    STD,
    ResNet,
    images,
    low_bit_grid,
    simulate_quantization,
)


def read_checkpoint(path):
    checkpoint = torch.load(path, map_location="cpu", weights_only=True)
    net = ResNet(checkpoint["arch"]).eval()
    net.load_state_dict(checkpoint["model"])
    return checkpoint["arch"], net


def frequencies(symbols):
    counts = np.bincount(symbols)
    # Divide 4096 table entries in proportion to observed counts.
    # Reserve one per occurring symbol, then use the largest remainders.
    scaled = counts * (4096 - np.count_nonzero(counts))
    q, r = np.divmod(scaled, counts.sum())
    freq = q + (counts > 0)
    freq[np.argsort(-r, kind="stable")[: 4096 - int(freq.sum())]] += 1
    return freq


def rans(symbols):
    freq = frequencies(symbols)
    starts = (freq.cumsum() - freq).tolist()
    rows = [(f, s, f << 19) for f, s in zip(freq.tolist(), starts)]
    out = bytearray()
    state = 1 << 23
    for symbol in reversed(symbols.tobytes()):
        f, start, limit = rows[symbol]
        while state >= limit:
            out.append(state & 255)
            state >>= 8
        q, r = divmod(state, f)
        state = (q << 12) + start + r
    out.reverse()
    return b"".join((bytes([len(freq) - 1]), freq.astype("<u2").tobytes(), struct.pack("<I", state), out))


def layers(net):
    yield net.stem
    for block in net.blocks:
        yield block.first
        yield block.second
        if not isinstance(block.skip, torch.nn.Identity):
            yield block.skip
    yield net.head, None


def folded_grid(layer, bn):
    # Use the training device, layout, and quantizer. If raw filters sit
    # near a bin edge, quantizing after folding BN can change their codes.
    w = layer.weight.cuda()
    if w.ndim == 4:
        w = w.contiguous(memory_format=torch.channels_last)
    codes, step = low_bit_grid(w)
    codes, step = codes.cpu(), step.flatten().cpu()
    if bn is not None:
        step = step * bn.weight * torch.rsqrt(bn.running_var + bn.eps)
    # infer.c multiplies codes by a signed scale, so no codes need to change.
    return codes, step


@torch.no_grad()
def pack(arch, net):
    config = ARCH[arch]
    bits = LOW_BITS if config.qat else 8
    affine, codes = [], []
    limit = (1 << (bits - 1)) - 1
    for layer, bn in layers(net):
        fused = fuse_conv_bn_eval(layer, bn) if bn is not None else layer
        if config.qat:
            q, scale = folded_grid(layer, bn)
        else:
            w = fused.weight.flatten(1)
            scale = (w.abs().amax(1) / limit).clamp_min(2**-24).half().float()
            q = (w / scale[:, None]).round().clamp(-limit, limit).view_as(fused.weight)
        if q.ndim == 4:
            q = q.permute(0, 2, 3, 1)
        q = q.short()
        affine.append(torch.stack((fused.bias, scale), dim=1).numpy())
        codes.append(((q << 1) ^ (q >> 15)).byte().numpy().ravel())

    width, stages = config.width, config.blocks
    stats = np.concatenate(affine).astype("<f2").tobytes()
    header = struct.pack(
        "<4s8BI6f",
        b"R100",
        width,
        len(stages),
        *stages,
        *((0,) * (4 - len(stages))),
        bits,
        0,
        40 + len(stats),
        *MEAN,
        *STD,
    )
    return header + stats + rans(np.concatenate(codes))


@torch.inference_mode()
def fp32_predictions(net, queries):
    """Optional diagnostic. These predictions are never used as a deployed result."""
    net.cuda()
    torch.backends.cudnn.allow_tf32 = torch.backends.cuda.matmul.allow_tf32 = False
    x = images(queries, "cuda")
    return torch.cat([net(b).argmax(1) for b in x.split(256)]).byte().cpu().numpy().tobytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--fp32", nargs=2, type=Path, metavar=("QUERY_X", "PREDICTIONS"))
    args = parser.parse_args()

    torch.set_num_threads(1)
    arch, net = read_checkpoint(args.checkpoint)
    args.output.write_bytes(pack(arch, net))
    if args.fp32:
        queries, path = args.fp32
        if ARCH[arch].qat:
            simulate_quantization(net)
        path.write_bytes(fp32_predictions(net, queries))
