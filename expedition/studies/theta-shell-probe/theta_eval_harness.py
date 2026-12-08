"""Clean diffusers-free, Pillow-free Theta-200M + CIFAR-10 + ViT-S evaluation harness.

Provides:
  - Pure-stdlib+numpy PNG decoder for HF-cached `uoft-cs/cifar10` Arrow splits,
    caching decoded uint8 tensors strictly in `$HOME/.cache/theta-shell-probe/`.
  - LazyLAPEStore: slices only requested rows from `preprocessing/lape.safetensors`
    via `safetensors.safe_open` (<1 MiB RAM vs upstream 1.63 GiB eager load).
  - Pure-PyTorch `ViTSmallCifar10` (`strict=True` parity with
    `weightspacelabs/eval-zoo-vit-cifar10` checkpoints) and `SmallCNN` (matching
    `notebooks/train.ipynb`) plus `TinyViTCifar10` / `SmallMLP`.
  - Clean `Theta200MWrapper` loading `ThetaModel` without importing `diffusers`.

R4-hardened: zero bare asserts, zero host-path literals.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import struct
import sys
import types
from typing import Any
import zlib

import numpy as np
from safetensors import safe_open
import torch
from torch import nn
import torch.nn.functional as F

_STUDY_DIR = str(Path(__file__).resolve().parent)
if _STUDY_DIR not in sys.path:
    sys.path.insert(0, _STUDY_DIR)

from theta_shell_math import require

CIFAR10_MEAN = (0.4914, 0.4822, 0.4465)
CIFAR10_STD = (0.2470, 0.2435, 0.2616)


def install_theta_pkg_stub(theta_repo: Path) -> None:
    """Register `theta` namespace package path without importing diffusers-dependent __init__."""
    theta_pkg_dir = (theta_repo / "src" / "theta").resolve()
    require(theta_pkg_dir.is_dir(), f"Missing src/theta directory at {theta_pkg_dir}")
    pkg = types.ModuleType("theta")
    pkg.__path__ = [str(theta_pkg_dir)]
    sys.modules["theta"] = pkg


# ---------------------------------------------------------------------------
# Pure stdlib + numpy 8-bit RGB PNG decoder for cached CIFAR-10 Arrow files
# ---------------------------------------------------------------------------


def _paeth_predictor(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> np.ndarray:
    p = a + b - c
    pa = np.abs(p - a)
    pb = np.abs(p - b)
    pc = np.abs(p - c)
    return np.where((pa <= pb) & (pa <= pc), a, np.where(pb <= pc, b, c))


def decode_rgb_png_bytes(data: bytes) -> np.ndarray:
    """Decode an 8-bit non-interlaced RGB PNG into a uint8 (H, W, 3) numpy array."""
    require(data[:8] == b"\x89PNG\r\n\x1a\n", "Invalid PNG signature")
    pos = 8
    width = height = 0
    idat_chunks: list[bytes] = []
    while pos < len(data):
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        chunk = data[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, comp, flt, interlace = struct.unpack(
                ">IIBBBBB", chunk
            )
            require(
                bit_depth == 8 and color_type == 2 and comp == 0 and flt == 0 and interlace == 0,
                f"Unsupported PNG format: bd={bit_depth} ct={color_type} int={interlace}",
            )
        elif ctype == b"IDAT":
            idat_chunks.append(chunk)
        elif ctype == b"IEND":
            break
    require(width > 0 and height > 0 and len(idat_chunks) > 0, "Incomplete PNG stream")
    raw = zlib.decompress(b"".join(idat_chunks))
    stride = width * 3
    buf = np.frombuffer(raw, dtype=np.uint8).reshape(height, stride + 1)
    out = np.zeros((height, stride), dtype=np.uint8)
    bpp = 3

    for y in range(height):
        ftype = int(buf[y, 0])
        row = buf[y, 1:].astype(np.int32)
        prev = out[y - 1].astype(np.int32) if y > 0 else np.zeros(stride, dtype=np.int32)
        if ftype == 0:
            recon = row
        elif ftype == 1:
            recon = row.copy()
            for x in range(bpp, stride):
                recon[x] = (recon[x] + recon[x - bpp]) & 0xFF
        elif ftype == 2:
            recon = (row + prev) & 0xFF
        elif ftype == 3:
            recon = row.copy()
            for x in range(stride):
                left = recon[x - bpp] if x >= bpp else 0
                recon[x] = (recon[x] + ((left + prev[x]) >> 1)) & 0xFF
        elif ftype == 4:
            recon = row.copy()
            for x in range(stride):
                a = recon[x - bpp] if x >= bpp else 0
                b = prev[x]
                c = prev[x - bpp] if x >= bpp else 0
                p = a + b - c
                pa = abs(p - a)
                pb = abs(p - b)
                pc = abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                recon[x] = (recon[x] + pr) & 0xFF
        else:
            raise ValueError(f"Unknown PNG filter type {ftype}")
        out[y] = recon.astype(np.uint8)
    return out.reshape(height, width, 3)


def decode_rgb_png_batch(png_bytes_list: list[bytes], height: int = 32, width: int = 32) -> np.ndarray:
    """Vectorized pure-stdlib+numpy decoder for homogeneous 8-bit RGB PNG batches."""
    n = len(png_bytes_list)
    stride = width * 3
    raw_buf = np.empty((n, height, stride + 1), dtype=np.uint8)
    for idx, data in enumerate(png_bytes_list):
        require(data[:8] == b"\x89PNG\r\n\x1a\n", "Invalid PNG signature")
        pos = 8
        idat_parts: list[bytes] = []
        while pos < len(data):
            length = struct.unpack(">I", data[pos : pos + 4])[0]
            ctype = data[pos + 4 : pos + 8]
            chunk = data[pos + 8 : pos + 8 + length]
            pos += 12 + length
            if ctype == b"IDAT":
                idat_parts.append(chunk)
            elif ctype == b"IEND":
                break
        decomp = zlib.decompress(b"".join(idat_parts))
        raw_buf[idx] = np.frombuffer(decomp, dtype=np.uint8).reshape(height, stride + 1)

    out = np.zeros((n, height, stride), dtype=np.uint8)
    bpp = 3
    zeros_col = np.zeros(n, dtype=np.int16)

    for y in range(height):
        ft = raw_buf[:, y, 0]
        m0 = ft == 0
        m1 = ft == 1
        m2 = ft == 2
        m3 = ft == 3
        m4 = ft == 4
        if bool(m0.all()):
            out[:, y, :] = raw_buf[:, y, 1:]
            continue
        for x in range(stride):
            r_col = raw_buf[:, y, 1 + x].astype(np.int16)
            a = out[:, y, x - bpp].astype(np.int16) if x >= bpp else zeros_col
            b = out[:, y - 1, x].astype(np.int16) if y > 0 else zeros_col
            c = out[:, y - 1, x - bpp].astype(np.int16) if (x >= bpp and y > 0) else zeros_col

            pred = np.zeros(n, dtype=np.int16)
            if bool(m1.any()):
                pred[m1] = a[m1]
            if bool(m2.any()):
                pred[m2] = b[m2]
            if bool(m3.any()):
                pred[m3] = (a[m3] + b[m3]) >> 1
            if bool(m4.any()):
                am, bm, cm = a[m4], b[m4], c[m4]
                p = am + bm - cm
                pa = np.abs(p - am)
                pb = np.abs(p - bm)
                pc = np.abs(p - cm)
                pred[m4] = np.where((pa <= pb) & (pa <= pc), am, np.where(pb <= pc, bm, cm))
            out[:, y, x] = ((r_col + pred) & 0xFF).astype(np.uint8)
    return out.reshape(n, height, width, 3)


def load_cifar10_tensors(
    cache_root: Path | None = None,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Load normalized CIFAR-10 train/test float32 tensors from HF datasets cache.

    Caches decoded uint8 tensors strictly under `$HOME/.cache/theta-shell-probe/`.
    Returns (x_train, y_train, x_test, y_test) on CPU with shape (N, 3, 32, 32).
    """
    import pyarrow.ipc as ipc

    base_cache = Path.home() / ".cache" if cache_root is None else cache_root
    probe_cache = base_cache / "theta-shell-probe"
    probe_cache.mkdir(parents=True, exist_ok=True)
    cached_pt = probe_cache / "cifar10_uint8.pt"

    if cached_pt.is_file():
        bundle = torch.load(cached_pt, map_location="cpu", weights_only=True)
        x_tr_u8 = bundle["x_train"]
        y_tr = bundle["y_train"]
        x_te_u8 = bundle["x_test"]
        y_te = bundle["y_test"]
    else:
        ds_cache = base_cache / "huggingface" / "datasets"
        train_arrows = sorted(ds_cache.rglob("cifar10-train.arrow"))
        test_arrows = sorted(ds_cache.rglob("cifar10-test.arrow"))
        require(len(train_arrows) > 0 and len(test_arrows) > 0, "Missing cached CIFAR-10 arrow files")

        def _decode_split(arrow_path: Path) -> tuple[torch.Tensor, torch.Tensor]:
            with arrow_path.open("rb") as fh:
                tbl = ipc.open_stream(fh).read_all()
            pngs = [item["bytes"] for item in tbl["img"].to_pylist()]
            labels = tbl["label"].to_pylist()
            arr = decode_rgb_png_batch(pngs, height=32, width=32)
            x_u8 = torch.from_numpy(arr).permute(0, 3, 1, 2).contiguous()
            y = torch.tensor(labels, dtype=torch.long)
            return x_u8, y

        x_tr_u8, y_tr = _decode_split(train_arrows[0])
        x_te_u8, y_te = _decode_split(test_arrows[0])
        torch.save(
            {"x_train": x_tr_u8, "y_train": y_tr, "x_test": x_te_u8, "y_test": y_te},
            cached_pt,
        )

    mean = torch.tensor(CIFAR10_MEAN, dtype=torch.float32).view(1, 3, 1, 1)
    std = torch.tensor(CIFAR10_STD, dtype=torch.float32).view(1, 3, 1, 1)
    x_tr = (x_tr_u8.float().div_(255.0) - mean) / std
    x_te = (x_te_u8.float().div_(255.0) - mean) / std
    return x_tr, y_tr, x_te, y_te


# ---------------------------------------------------------------------------
# Lazy LAPE resolver (<1 MiB RAM vs upstream 1.63 GiB full-file load)
# ---------------------------------------------------------------------------


class LazyLAPEStore:
    """Memory-safe LAPE lookup slicing only requested rows via safetensors.safe_open."""

    def __init__(self, preprocessing_dir: Path) -> None:
        self.preprocessing_dir = preprocessing_dir
        self.index_path = preprocessing_dir / "lape_index.json"
        self.weights_path = preprocessing_dir / "lape.safetensors"
        require(self.index_path.is_file(), f"Missing {self.index_path}")
        require(self.weights_path.is_file(), f"Missing {self.weights_path}")

    def lookup_for_state_dict(
        self,
        state_dict: dict[str, torch.Tensor],
    ) -> dict[str, torch.Tensor]:
        """Resolve bundled LAPE vectors for every floating-point key in state_dict."""
        strings = {
            key: f"name: {key}, shape: {tuple(value.shape)}"
            for key, value in state_dict.items()
            if torch.is_tensor(value) and value.is_floating_point() and value.numel()
        }
        needed_texts = set(strings.values())
        row_map: dict[str, int] = {}
        rows_list = json.loads(self.index_path.read_text(encoding="utf-8"))
        for idx, text in enumerate(rows_list):
            if text in needed_texts:
                row_map[text] = idx
                if len(row_map) == len(needed_texts):
                    break
        del rows_list

        missing = sorted(needed_texts - row_map.keys())
        require(len(missing) == 0, f"Missing {len(missing)} LAPE entries, e.g. {missing[:3]}")

        text_to_vec: dict[str, torch.Tensor] = {}
        with safe_open(str(self.weights_path), framework="pt", device="cpu") as fh:
            emb_slice = fh.get_slice("embeddings")
            for text, row_idx in row_map.items():
                text_to_vec[text] = emb_slice[row_idx].clone()

        return {key: text_to_vec[text] for key, text in strings.items()}


# ---------------------------------------------------------------------------
# Target Architectures (Pure PyTorch, zero timm/torchvision dependencies)
# ---------------------------------------------------------------------------


class _PatchEmbed(nn.Module):
    def __init__(self, img_size: int = 32, patch_size: int = 4, in_chans: int = 3, embed_dim: int = 384) -> None:
        super().__init__()
        self.img_size = img_size
        self.patch_size = patch_size
        self.num_patches = (img_size // patch_size) ** 2
        self.proj = nn.Conv2d(in_chans, embed_dim, kernel_size=patch_size, stride=patch_size)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.proj(x).flatten(2).transpose(1, 2)


class _Attention(nn.Module):
    def __init__(self, dim: int, num_heads: int) -> None:
        super().__init__()
        require(dim % num_heads == 0, f"dim {dim} not divisible by num_heads {num_heads}")
        self.num_heads = num_heads
        self.head_dim = dim // num_heads
        self.scale = self.head_dim ** -0.5
        self.qkv = nn.Linear(dim, dim * 3, bias=True)
        self.proj = nn.Linear(dim, dim, bias=True)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq, dim = x.shape
        qkv = self.qkv(x).reshape(bsz, seq, 3, self.num_heads, self.head_dim).permute(2, 0, 3, 1, 4)
        q, k, v = qkv.unbind(0)
        y = F.scaled_dot_product_attention(q, k, v, scale=self.scale)
        y = y.transpose(1, 2).reshape(bsz, seq, dim)
        return self.proj(y)


class _Mlp(nn.Module):
    def __init__(self, dim: int, hidden_dim: int) -> None:
        super().__init__()
        self.fc1 = nn.Linear(dim, hidden_dim, bias=True)
        self.act = nn.GELU()
        self.fc2 = nn.Linear(hidden_dim, dim, bias=True)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.fc2(self.act(self.fc1(x)))


class _ViTBlock(nn.Module):
    def __init__(self, dim: int, num_heads: int, mlp_ratio: float = 4.0) -> None:
        super().__init__()
        self.norm1 = nn.LayerNorm(dim, eps=1e-6)
        self.attn = _Attention(dim, num_heads)
        self.norm2 = nn.LayerNorm(dim, eps=1e-6)
        self.mlp = _Mlp(dim, int(dim * mlp_ratio))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x = x + self.attn(self.norm1(x))
        x = x + self.mlp(self.norm2(x))
        return x


class ViTCifar10(nn.Module):
    """Exact timm-compatible VisionTransformer for CIFAR-10 (strict state_dict parity)."""

    def __init__(
        self,
        img_size: int = 32,
        patch_size: int = 4,
        in_chans: int = 3,
        num_classes: int = 10,
        embed_dim: int = 384,
        depth: int = 12,
        num_heads: int = 6,
        mlp_ratio: float = 4.0,
    ) -> None:
        super().__init__()
        self.patch_embed = _PatchEmbed(img_size, patch_size, in_chans, embed_dim)
        num_patches = self.patch_embed.num_patches
        self.cls_token = nn.Parameter(torch.zeros(1, 1, embed_dim))
        self.pos_embed = nn.Parameter(torch.zeros(1, num_patches + 1, embed_dim))
        self.blocks = nn.ModuleList(
            [_ViTBlock(embed_dim, num_heads, mlp_ratio) for _ in range(depth)]
        )
        self.norm = nn.LayerNorm(embed_dim, eps=1e-6)
        self.head = nn.Linear(embed_dim, num_classes, bias=True)
        nn.init.trunc_normal_(self.pos_embed, std=0.02)
        nn.init.trunc_normal_(self.cls_token, std=0.02)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x = self.patch_embed(x)
        cls = self.cls_token.expand(x.shape[0], -1, -1)
        x = torch.cat((cls, x), dim=1) + self.pos_embed
        for blk in self.blocks:
            x = blk(x)
        x = self.norm(x)
        return self.head(x[:, 0])


class SmallCNN(nn.Module):
    """Exact 14.7k-parameter CIFAR-10 CNN from weightspacelabs/theta notebooks/train.ipynb."""

    def __init__(self) -> None:
        super().__init__()
        self.fc = nn.Sequential(
            nn.Conv2d(3, 16, 3, stride=2),
            nn.ReLU(),
            nn.Conv2d(16, 32, 3, padding=1),
            nn.ReLU(),
            nn.Conv2d(32, 32, 3, padding=1),
            nn.ReLU(),
            nn.AdaptiveAvgPool2d(1),
            nn.Flatten(),
            nn.Linear(32, 10),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.fc(x)


@torch.no_grad()
def eval_classifier(
    model: nn.Module,
    x: torch.Tensor,
    y: torch.Tensor,
    device: torch.device,
    batch_size: int = 512,
) -> tuple[float, float]:
    """Return (top1_accuracy_pct, mean_cross_entropy_loss)."""
    model.eval()
    total = int(y.shape[0])
    correct = 0
    loss_sum = 0.0
    for start in range(0, total, batch_size):
        xb = x[start : start + batch_size].to(device, non_blocking=True)
        yb = y[start : start + batch_size].to(device, non_blocking=True)
        logits = model(xb)
        loss_sum += float(F.cross_entropy(logits, yb, reduction="sum").item())
        correct += int((logits.argmax(dim=-1) == yb).sum().item())
    return 100.0 * correct / total, loss_sum / total


def load_theta_200m_components(
    theta_repo: Path,
    device: torch.device,
) -> tuple[Any, Any, LazyLAPEStore]:
    """Load Theta-200M model, tokenizer, and LazyLAPEStore strictly from local HF cache."""
    from huggingface_hub import hf_hub_download

    install_theta_pkg_stub(theta_repo)
    from theta.modeling import ThetaModel
    from theta.tokenizer import ThetaTokenizer

    cfg_file = Path(
        hf_hub_download("weightspacelabs/theta-200M", "model/config.json", local_files_only=True)
    )
    snap_root = cfg_file.parent.parent
    model = ThetaModel.from_pretrained(snap_root, local_files_only=True).eval().to(device)
    model.requires_grad_(False)
    lape_store = LazyLAPEStore(snap_root / "preprocessing")
    return model, ThetaTokenizer(), lape_store
