"""Post-activation ResNets for 32x32 inputs. Width is the stem channel count."""

from typing import NamedTuple

import torch
from torch import nn
from torch.nn import functional as F


class Architecture(NamedTuple):
    width: int
    blocks: tuple[int, ...]
    recipe: str
    qat: bool = False


ARCH = {
    "r8-w6": Architecture(6, (1, 1, 1), "small"),
    "r8-w12": Architecture(12, (1, 1, 1), "small"),
    "r20": Architecture(16, (3, 3, 3), "medium"),
    "r18-w24": Architecture(24, (2, 2, 2, 2), "medium"),
    "r18": Architecture(64, (2, 2, 2, 2), "large"),
    "r14-w9-q3": Architecture(9, (3, 2, 1), "small", qat=True),
    "r14-w11-q3": Architecture(11, (3, 2, 1), "small", qat=True),
    "r24-w16-q3": Architecture(16, (5, 4, 2), "medium", qat=True),
    "r22-w46-q3": Architecture(46, (3, 3, 2, 2), "large", qat=True),
}
LOW_BITS = 3
MEAN = (0.5071, 0.4867, 0.4408)
STD = (0.2675, 0.2565, 0.2761)


def low_bit_grid(w):
    step = (1.4 * w.flatten(1).abs().mean(1)).clamp_min(2**-24)
    step = step.view(-1, *([1] * (w.ndim - 1)))
    limit = (1 << (LOW_BITS - 1)) - 1
    return (w / step).round().clamp(-limit, limit), step


class SimulateQuantization(nn.Module):
    def forward(self, w):
        # One quantization grid per output channel. The derivative of the
        # rounding operation is approximated by the identity during training.
        with torch.no_grad():
            codes, step = low_bit_grid(w)
            q = codes * step
        return w + (q - w).detach()


def simulate_quantization(net, enable=True):
    parametrize = nn.utils.parametrize
    for m in list(net.modules()):
        if isinstance(m, (nn.Conv2d, nn.Linear)):
            if enable:
                parametrize.register_parametrization(m, "weight", SimulateQuantization())
            else:
                parametrize.remove_parametrizations(m, "weight", leave_parametrized=False)


def conv_bn(inputs, outputs, size=3, stride=1):
    return nn.Sequential(
        nn.Conv2d(inputs, outputs, size, stride, size // 2, bias=False),
        nn.BatchNorm2d(outputs),
    )


class Block(nn.Module):
    def __init__(self, inputs, outputs, stride):
        super().__init__()
        self.first = conv_bn(inputs, outputs, stride=stride)
        self.second = conv_bn(outputs, outputs)
        self.skip = conv_bn(inputs, outputs, 1, stride) if inputs != outputs else nn.Identity()

    def forward(self, x):
        return F.relu(self.second(F.relu(self.first(x))) + self.skip(x))


class ResNet(nn.Module):
    def __init__(self, arch):
        super().__init__()
        width = ARCH[arch].width
        self.stem = conv_bn(3, width)
        channels = width
        blocks = []
        for stage, count in enumerate(ARCH[arch].blocks):
            for i in range(count):
                outputs = width << stage
                stride = 2 if stage > 0 and i == 0 else 1
                blocks.append(Block(channels, outputs, stride))
                channels = outputs
        self.blocks = nn.Sequential(*blocks)
        self.head = nn.Linear(channels, 100)
        for m in self.modules():
            if isinstance(m, nn.Conv2d):
                nn.init.kaiming_normal_(m.weight, mode="fan_out")

    def forward(self, x):
        features = self.blocks(F.relu(self.stem(x)))
        return self.head(features.mean(dim=(2, 3)))


def raw_tensor(path):
    return torch.frombuffer(bytearray(path.read_bytes()), dtype=torch.uint8)


def images(path, device):
    x = raw_tensor(path).view(-1, 3, 32, 32).to(device)
    x = x.permute(0, 2, 3, 1).contiguous().float()
    return ((x / 255 - x.new_tensor(MEAN)) / x.new_tensor(STD)).permute(0, 3, 1, 2)
