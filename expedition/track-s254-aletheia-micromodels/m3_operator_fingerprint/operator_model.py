#!/usr/bin/env python3
"""M3 aletheia-operator-fingerprint model + INT8 weight-only quantization.

Compact Multi-Scale Char + Subword CNN / Attention Operator-Structure Encoder.
Char branch: train-fit char vocabulary -> multi-scale 1D convs (k=3,5,7) with
masked attention + max pooling. Subword branch: deterministic blake2b-hashed
char 3/4-gram buckets -> masked mean pooling. Fused MLP -> unit-sphere operator
embedding z in S^{127}, 16-class operator auxiliary head, and a gradient-reversal
domain-adversarial head (12 surface domains). CPU-only, torch, zero bare asserts.
"""
from __future__ import annotations

import hashlib

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

torch.sparse.check_sparse_tensor_invariants.enable()

MAX_LEN = 900
CHAR_EMB = 64
CONV_CH = 96
SCALES = (3, 5, 7)
SUB_BUCKETS = 16384
SUB_EMB = 64
FUSE = 256
D_OUT = 128
MAX_GRAMS = 384
N_OP = 16
N_DOM = 12


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


class CharVocab:
    """Char vocabulary fit strictly on train anchor texts (df >= 2, capped)."""

    def __init__(self, min_df: int = 2, max_chars: int = 254):
        self.min_df = min_df
        self.max_chars = max_chars
        self.itos: list = []
        self.stoi: dict = {}

    def fit(self, texts: list) -> "CharVocab":
        from collections import Counter
        df = Counter()
        for t in texts:
            df.update(set(t.lower()[:MAX_LEN]))
        chars = [c for c, n in sorted(df.items(), key=lambda kv: (-kv[1], kv[0]))
                 if n >= self.min_df][:self.max_chars]
        self.itos = ["<pad>", "<unk>"] + chars
        self.stoi = {c: i for i, c in enumerate(self.itos)}
        return self

    def state(self) -> dict:
        return {"itos": self.itos, "min_df": self.min_df, "max_chars": self.max_chars}

    @classmethod
    def from_state(cls, st: dict) -> "CharVocab":
        v = cls(st["min_df"], st["max_chars"])
        v.itos = list(st["itos"])
        v.stoi = {c: i for i, c in enumerate(v.itos)}
        return v


def subword_grams(text: str) -> list:
    t = text.lower()[:MAX_LEN]
    padded = " " + t + " "
    grams = []
    for n in (3, 4):
        for i in range(len(padded) - n + 1):
            grams.append(padded[i:i + n])
    return grams[:MAX_GRAMS]


def hash_bucket(gram: str) -> int:
    h = hashlib.blake2b(gram.encode("utf-8"), digest_size=8).digest()
    return 1 + int.from_bytes(h, "little") % (SUB_BUCKETS - 1)


def encode_text(text: str, vocab: CharVocab) -> dict:
    t = text.lower()[:MAX_LEN]
    cids = [vocab.stoi.get(c, 1) for c in t] or [1]
    gids = [hash_bucket(g) for g in subword_grams(text)] or [0]
    return {"cids": cids, "gids": gids}


def collate(encodings: list) -> dict:
    b = len(encodings)
    L = max(len(e["cids"]) for e in encodings)
    G = max(len(e["gids"]) for e in encodings)
    chars = np.zeros((b, L), dtype=np.int64)
    grams = np.zeros((b, G), dtype=np.int64)
    clen = np.zeros(b, dtype=np.int64)
    glen = np.zeros(b, dtype=np.int64)
    for i, e in enumerate(encodings):
        k, g = len(e["cids"]), len(e["gids"])
        chars[i, :k] = e["cids"]
        grams[i, :g] = e["gids"]
        clen[i], glen[i] = k, g
    return {"chars": torch.from_numpy(chars), "grams": torch.from_numpy(grams),
            "clen": torch.from_numpy(clen), "glen": torch.from_numpy(glen)}


class GradReverse(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, lambd):
        ctx.lambd = lambd
        return x.view_as(x)

    @staticmethod
    def backward(ctx, grad_output):
        return -ctx.lambd * grad_output, None


def grad_reverse(x, lambd: float):
    return GradReverse.apply(x, lambd)


class OperatorFingerprint(nn.Module):
    def __init__(self, n_chars: int, n_op: int = N_OP, n_dom: int = N_DOM,
                 grl_lambda: float = 0.3):
        super().__init__()
        self.grl_lambda = grl_lambda
        self.char_emb = nn.Embedding(n_chars, CHAR_EMB, padding_idx=0)
        self.convs = nn.ModuleList([nn.Conv1d(CHAR_EMB, CONV_CH, k, padding=k // 2)
                                    for k in SCALES])
        self.attn = nn.Linear(CONV_CH * len(SCALES), 1)
        self.sub_emb = nn.Embedding(SUB_BUCKETS, SUB_EMB, padding_idx=0)
        self.fuse = nn.Linear(CONV_CH * len(SCALES) * 2 + SUB_EMB, FUSE)
        self.drop = nn.Dropout(0.1)
        self.emb_head = nn.Linear(FUSE, D_OUT)
        self.op_head = nn.Linear(FUSE, n_op)
        self.dom_head = nn.Sequential(nn.Linear(FUSE, 64), nn.ReLU(), nn.Linear(64, n_dom))

    def forward(self, batch: dict, grl_lambda: float | None = None):
        chars, grams = batch["chars"], batch["grams"]
        clen, glen = batch["clen"], batch["glen"]
        b, L = chars.shape
        G = grams.shape[1]
        x = self.char_emb(chars).transpose(1, 2)
        h = torch.cat([F.relu(c(x)) for c in self.convs], dim=1)
        mask = torch.arange(L, device=chars.device)[None, :] < clen[:, None]
        scores = self.attn(h.transpose(1, 2)).squeeze(-1)
        scores = scores.masked_fill(~mask, -1e4)
        w = F.softmax(scores, dim=1)
        attn_pool = (h * w.unsqueeze(1)).sum(dim=2)
        max_pool = h.masked_fill(~mask.unsqueeze(1), -1e4).max(dim=2).values
        g = self.sub_emb(grams)
        gmask = (torch.arange(G, device=grams.device)[None, :] < glen[:, None]).float()
        gmean = (g * gmask.unsqueeze(2)).sum(dim=1) / glen.clamp(min=1).unsqueeze(1).float()
        fused = self.drop(F.relu(self.fuse(torch.cat([attn_pool, max_pool, gmean], dim=1))))
        z = F.normalize(self.emb_head(fused), dim=1)
        op_logits = self.op_head(fused)
        lam = self.grl_lambda if grl_lambda is None else grl_lambda
        dom_logits = self.dom_head(grad_reverse(fused, lam))
        return z, op_logits, dom_logits

    @torch.no_grad()
    def embed(self, batch: dict) -> dict:
        self.eval()
        z, op_logits, _ = self.forward(batch, grl_lambda=0.0)
        probs = F.softmax(op_logits, dim=1)
        return {"z": z, "op_probs": probs, "op_pred": probs.argmax(dim=1)}


def count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters())


# --- INT8 weight-only symmetric per-channel quantization -------------------

def quantize_state(state: dict) -> dict:
    """Per-output-channel symmetric INT8 weights; biases/numel<=1 stay float32."""
    q = {}
    for k, v in state.items():
        if not torch.is_tensor(v):
            q[k] = v
            continue
        if v.dtype in (torch.float32, torch.float64) and v.dim() >= 2 and v.numel() > 1:
            w = v.detach().to(torch.float32)
            reduce_dims = tuple(range(1, w.dim()))
            amax = w.abs().amax(dim=reduce_dims, keepdim=True).clamp(min=1e-8)
            scale = amax / 127.0
            qi = torch.round(w / scale).clamp(-127, 127).to(torch.int8)
            q[k] = qi
            q[k + "__scale"] = scale.squeeze().to(torch.float32)
            q[k + "__shape"] = torch.tensor(list(w.shape), dtype=torch.int64)
        else:
            q[k] = v.detach().to(torch.float32)
    return q


def dequantize_state(q: dict) -> dict:
    state = {}
    for k, v in q.items():
        if k.endswith("__scale") or k.endswith("__shape"):
            continue
        if torch.is_tensor(v) and v.dtype == torch.int8:
            scale = q[k + "__scale"]
            shape = tuple(int(x) for x in q[k + "__shape"].tolist())
            sc = scale.reshape([-1] + [1] * (len(shape) - 1))
            state[k] = (v.to(torch.float32) * sc).reshape(shape)
        else:
            state[k] = v
    return state


# --- lexical TF-IDF (char + word) shared by B1 / B2 -------------------------

import re
from collections import Counter

from scipy import sparse

_WORD_RE = re.compile(r"[a-z][a-z0-9_]{2,}")
_LATEX_RE = re.compile(r"\\[a-zA-Z]+")


def word_tokens(text: str) -> list:
    return _WORD_RE.findall(_LATEX_RE.sub(" ", text.lower()))


class Tfidf:
    """Char 3-5 + word 1-2 TF-IDF, sublinear tf, L2 rows; fit on train ONLY."""

    def __init__(self, char_max: int = 30000, word_max: int = 12000, min_df: int = 2):
        self.char_max = char_max
        self.word_max = word_max
        self.min_df = min_df
        self.char_vocab: dict = {}
        self.word_vocab: dict = {}

    def _grams(self, text: str):
        low = text.lower()
        padded = " " + low + " "
        chars = Counter()
        for n in (3, 4, 5):
            for i in range(len(padded) - n + 1):
                chars[padded[i:i + n]] += 1
        toks = word_tokens(text)
        words = Counter(toks)
        for a, b in zip(toks, toks[1:]):
            words[a + " " + b] += 1
        return chars, words

    def fit(self, texts: list) -> "Tfidf":
        cc, wc = Counter(), Counter()
        for t in texts:
            c, w = self._grams(t)
            cc.update(c.keys())
            wc.update(w.keys())
        cv = [g for g, n in cc.most_common() if n >= self.min_df][:self.char_max]
        wv = [g for g, n in wc.most_common() if n >= self.min_df][:self.word_max]
        self.char_vocab = {g: i for i, g in enumerate(cv)}
        self.word_vocab = {g: i for i, g in enumerate(wv)}
        return self

    @property
    def dim(self) -> int:
        return len(self.char_vocab) + len(self.word_vocab)

    def transform(self, texts: list):
        nc = len(self.char_vocab)
        rows, cols, vals = [], [], []
        for ri, t in enumerate(texts):
            c, w = self._grams(t)
            acc = {}
            for g, n in c.items():
                j = self.char_vocab.get(g)
                if j is not None:
                    acc[j] = acc.get(j, 0.0) + (1.0 + np.log(n))
            for g, n in w.items():
                j = self.word_vocab.get(g)
                if j is not None:
                    k = nc + j
                    acc[k] = acc.get(k, 0.0) + (1.0 + np.log(n))
            norm = np.sqrt(sum(v * v for v in acc.values())) or 1.0
            for j, v in acc.items():
                rows.append(ri)
                cols.append(j)
                vals.append(v / norm)
        return sparse.csr_matrix((vals, (rows, cols)), shape=(len(texts), self.dim))

    def state(self) -> dict:
        return {"char_vocab": self.char_vocab, "word_vocab": self.word_vocab,
                "char_max": self.char_max, "word_max": self.word_max, "min_df": self.min_df}

    @classmethod
    def from_state(cls, st: dict) -> "Tfidf":
        v = cls(st["char_max"], st["word_max"], st["min_df"])
        v.char_vocab = dict(st["char_vocab"])
        v.word_vocab = dict(st["word_vocab"])
        return v


def sp_to_torch(X) -> torch.Tensor:
    X = X.tocoo()
    idx = torch.from_numpy(np.vstack([X.row, X.col]).astype(np.int64))
    val = torch.from_numpy(X.data.astype(np.float32))
    return torch.sparse_coo_tensor(idx, val, X.shape).coalesce()


class LinearSiamese(nn.Module):
    """B1: learned linear projection of TF-IDF features onto S^{d-1}."""

    def __init__(self, dim: int, d_out: int = 64):
        super().__init__()
        self.W = nn.Parameter(torch.randn(dim, d_out) * 0.05)

    def forward(self, Xsp: torch.Tensor) -> torch.Tensor:
        return F.normalize(torch.sparse.mm(Xsp, self.W), dim=1)


class DomainAdvMLP(nn.Module):
    """B2: TF-IDF -> MLP encoder with operator head + GRL domain head."""

    def __init__(self, dim: int, hidden: int = 160, d_out: int = 64,
                 n_op: int = N_OP, n_dom: int = N_DOM, grl_lambda: float = 0.3):
        super().__init__()
        self.grl_lambda = grl_lambda
        self.W1 = nn.Parameter(torch.randn(dim, hidden) * (1.0 / np.sqrt(dim)))
        self.b1 = nn.Parameter(torch.zeros(hidden))
        self.drop = nn.Dropout(0.1)
        self.fc2 = nn.Linear(hidden, 128)
        self.emb_head = nn.Linear(128, d_out)
        self.op_head = nn.Linear(128, n_op)
        self.dom_head = nn.Sequential(nn.Linear(128, 64), nn.ReLU(), nn.Linear(64, n_dom))

    def forward(self, Xsp: torch.Tensor, grl_lambda: float | None = None):
        h = F.relu(torch.sparse.mm(Xsp, self.W1) + self.b1)
        h = self.drop(h)
        h = F.relu(self.fc2(h))
        z = F.normalize(self.emb_head(h), dim=1)
        op_logits = self.op_head(h)
        lam = self.grl_lambda if grl_lambda is None else grl_lambda
        dom_logits = self.dom_head(grad_reverse(h, lam))
        return z, op_logits, dom_logits
