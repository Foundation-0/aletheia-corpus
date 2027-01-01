"""Neural comparisons only. Not used by the Fisher experiments."""

import torch
from torch import nn
from torch.nn import functional as F


def conv(a, b, stride=1, k=3, act=True):
    return nn.Sequential(
        nn.Conv2d(a, b, k, stride, k // 2, bias=False),
        nn.BatchNorm2d(b),
        *([nn.ReLU(inplace=True)] if act else []),
    )


class Block(nn.Module):
    def __init__(self, a, b, stride=1):
        super().__init__()
        self.f = nn.Sequential(conv(a, b, stride), conv(b, b, act=False))
        self.g = (
            conv(a, b, stride, 1, False) if stride != 1 or a != b else nn.Identity()
        )

    def forward(self, x):
        return F.relu(self.f(x) + self.g(x))


def clothes():
    return nn.Sequential(
        conv(1, 48),
        Block(48, 48),
        Block(48, 48),
        Block(48, 96, 2),
        Block(96, 96),
        Block(96, 192, 2),
        Block(192, 192),
        nn.AdaptiveAvgPool2d(1),
        nn.Flatten(),
        nn.Linear(192, 10),
    )


def letters():
    return nn.Sequential(
        *(nn.Sequential(conv(a, 64), nn.MaxPool2d(2)) for a in [1, 64, 64, 64]),
        nn.Flatten(),
    )


class UNet(nn.Module):
    def __init__(self, c):
        super().__init__()
        dims = [5, 32, 64, 128, 256, 384]
        self.down = nn.ModuleList(Block(a, b) for a, b in zip(dims, dims[1:]))
        self.up = nn.ModuleList(
            Block(a + b, b) for a, b in zip(dims[:1:-1], dims[-2:0:-1])
        )
        self.read = nn.Conv2d(32, c, 1)
        g = torch.meshgrid(
            torch.linspace(-1, 1, 192), torch.linspace(-1, 1, 256), indexing="ij"
        )
        self.register_buffer("coords", torch.stack(g)[None])

    def forward(self, x):
        x = torch.cat([x, self.coords.expand(len(x), -1, -1, -1)], 1).contiguous(
            memory_format=torch.channels_last
        )
        skips = []
        for block in self.down:
            if skips:
                x = F.max_pool2d(x, 2)
            x = block(x)
            skips.append(x)
        for block, q in zip(self.up, skips[-2::-1]):
            x = block(
                torch.cat(
                    [
                        F.interpolate(
                            x, scale_factor=2, mode="bilinear", align_corners=False
                        ),
                        q,
                    ],
                    1,
                )
            )
        return self.read(x)
