#!/usr/bin/env python3
"""M2 aletheia-vacuity-radar hybrid model + INT8 weight-only quantization.

Compact Multi-Scale Code-Token Dilated-CNN + Structural-AST Line-Span Encoder.
Per line: (a) code-token + char-trigram embeddings through multi-scale 1D convs
(k=1,3,5), plus (b) compact structural AST/syntax-role descriptors. Across lines:
2-layer bidirectional dilated-Conv context encoder (cross-line alias flow). Heads:
snippet 13-class logits (+ p_vacuous = 1 - P(CLEAN)), per-line suspect probability,
and a val-calibrated CLEAN/SUSPECT/UNCERTAIN abstention score. CPU-only, torch.
"""
from __future__ import annotations

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

import vacuity_features as vf

CLASSES = ("CLEAN", "V01_TAUTOLOGY", "V02_SELF_THROW_R5", "V03_HARDCODED_PASS",
           "V04_SILENT_SKIP", "V05_FLOAT_IN_EXACT_Q", "V06_BARE_ASSERT_R4",
           "V07_EVAL_REFLECTION_BYPASS", "V08_NONSTRICT_JSON_BOOL",
           "V09_UNBOUNDED_IO_OR_MOCK_LEAK", "V10_LEAN_AXIOM_ESCAPE",
           "V11_METRIC_GAMING_OR_LEAK", "V12_DEAD_MUTANT_ORACLE")
CLASS_TO_IDX = {c: i for i, c in enumerate(CLASSES)}
N_CLASSES = len(CLASSES)
MAX_LINES = 64
MAX_TOKENS = 32
EMB = 60
CONV_CH = 64
D_MODEL = 128


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


class Vocab:
    """Token / char-trigram vocabulary fit strictly on train snippets."""

    def __init__(self, token_min_df: int = 2, tri_min_df: int = 2,
                 max_tokens: int = 6000, max_trigrams: int = 4000):
        self.token_min_df = token_min_df
        self.tri_min_df = tri_min_df
        self.max_tokens = max_tokens
        self.max_trigrams = max_trigrams
        self.token_itos: list = []
        self.tri_itos: list = []
        self.token_stoi: dict = {}
        self.tri_stoi: dict = {}

    def fit(self, snippets: list) -> "Vocab":
        from collections import Counter
        tc, cc = Counter(), Counter()
        for s in snippets:
            for line in s.splitlines():
                tc.update(set(vf.tokenize_line(line)))
                cc.update(set(vf.char_trigrams(line)))
        toks = [t for t, n in sorted(tc.items(), key=lambda kv: (-kv[1], kv[0]))
                if n >= self.token_min_df][:self.max_tokens]
        tris = [t for t, n in sorted(cc.items(), key=lambda kv: (-kv[1], kv[0]))
                if n >= self.tri_min_df][:self.max_trigrams]
        self.token_itos = ["<pad>", "<unk>"] + toks
        self.tri_itos = ["<pad>", "<unk>"] + tris
        self.token_stoi = {t: i for i, t in enumerate(self.token_itos)}
        self.tri_stoi = {t: i for i, t in enumerate(self.tri_itos)}
        return self

    def encode_line(self, line: str) -> tuple:
        toks = vf.tokenize_line(line)[:MAX_TOKENS]
        tids = [self.token_stoi.get(t, 1) for t in toks]
        tris = vf.char_trigrams(line)
        cids = [self.tri_stoi.get(t, 1) for t in tris]
        if not tids:
            tids = [0]
        return tids, cids

    def state(self) -> dict:
        return {"token_itos": self.token_itos, "tri_itos": self.tri_itos,
                "token_min_df": self.token_min_df, "tri_min_df": self.tri_min_df,
                "max_tokens": self.max_tokens, "max_trigrams": self.max_trigrams}

    @classmethod
    def from_state(cls, st: dict) -> "Vocab":
        v = cls(st["token_min_df"], st["tri_min_df"], st["max_tokens"], st["max_trigrams"])
        v.token_itos = st["token_itos"]
        v.tri_itos = st["tri_itos"]
        v.token_stoi = {t: i for i, t in enumerate(v.token_itos)}
        v.tri_stoi = {t: i for i, t in enumerate(v.tri_itos)}
        return v


def encode_snippet(snippet: str, language: str, vocab: Vocab) -> dict:
    lines = snippet.splitlines()[:MAX_LINES]
    n = len(lines)
    if n == 0:
        lines = [""]
        n = 1
    tok = np.zeros((n, MAX_TOKENS), dtype=np.int64)
    tlen = np.zeros(n, dtype=np.int64)
    tri = np.zeros((n, MAX_TOKENS), dtype=np.int64)
    trilen = np.zeros(n, dtype=np.int64)
    for i, line in enumerate(lines):
        tids, cids = vocab.encode_line(line)
        tok[i, :len(tids)] = tids
        tlen[i] = len(tids)
        cids = cids[:MAX_TOKENS]
        tri[i, :len(cids)] = cids
        trilen[i] = max(len(cids), 1)
    struct = vf.line_features(snippet, language)[:MAX_LINES]
    if struct.shape[0] < n:
        pad = np.zeros((n - struct.shape[0], vf.STRUCT_DIM), dtype=np.float32)
        struct = np.concatenate([struct, pad], axis=0)
    return {"tok": tok, "tlen": tlen, "tri": tri, "trilen": trilen,
            "struct": struct.astype(np.float32), "n_lines": n}


class LineEncoder(nn.Module):
    def __init__(self, n_tokens: int, n_tris: int):
        super().__init__()
        self.tok_emb = nn.Embedding(n_tokens, EMB, padding_idx=0)
        self.tri_emb = nn.Embedding(n_tris, EMB, padding_idx=0)
        self.c1 = nn.Conv1d(EMB, CONV_CH, 1)
        self.c3 = nn.Conv1d(EMB, CONV_CH, 3, padding=1)
        self.c5 = nn.Conv1d(EMB, CONV_CH, 5, padding=2)
        self.struct_proj = nn.Linear(vf.STRUCT_DIM, CONV_CH)
        self.line_proj = nn.Linear(CONV_CH * 3 + CONV_CH, D_MODEL)

    def forward(self, tok, tlen, tri, trilen, struct):
        b, n, t = tok.shape
        te = self.tok_emb(tok.reshape(b * n, t))
        ce = self.tri_emb(tri.reshape(b * n, t))
        cnt = trilen.reshape(b * n, 1).clamp(min=1).float()
        cmean = ce.sum(dim=1) / cnt
        x = te + cmean.unsqueeze(1)
        x = x.transpose(1, 2)
        h = torch.cat([self.c1(x), self.c3(x), self.c5(x)], dim=1)
        mask = (torch.arange(t, device=tok.device)[None, :] < tlen.reshape(b * n, 1)).unsqueeze(1)
        h = h.masked_fill(~mask, -1e4)
        h = h.max(dim=2).values
        h = h.view(b, n, CONV_CH * 3)
        sp = self.struct_proj(struct)
        line = self.line_proj(torch.cat([h, sp], dim=2))
        return F.relu(line)


class BiDilatedConv(nn.Module):
    def __init__(self, dilation: int):
        super().__init__()
        self.fwd = nn.Conv1d(D_MODEL, D_MODEL, 3, padding=dilation, dilation=dilation)
        self.bwd = nn.Conv1d(D_MODEL, D_MODEL, 3, padding=dilation, dilation=dilation)
        self.proj = nn.Linear(D_MODEL * 2, D_MODEL)
        self.norm = nn.LayerNorm(D_MODEL)

    def forward(self, x, mask):
        xf = x.transpose(1, 2)
        f = self.fwd(xf)
        b = self.bwd(torch.flip(xf, [2]))
        b = torch.flip(b, [2])
        h = torch.cat([f, b], dim=1).transpose(1, 2)
        h = self.proj(h)
        h = self.norm(F.relu(h) + x)
        return h * mask.unsqueeze(2)


class VacuityRadar(nn.Module):
    def __init__(self, n_tokens: int, n_tris: int):
        super().__init__()
        self.line_enc = LineEncoder(n_tokens, n_tris)
        self.ctx1 = BiDilatedConv(1)
        self.ctx2 = BiDilatedConv(2)
        self.snip_head = nn.Sequential(nn.Linear(D_MODEL * 2 + vf.STRUCT_DIM * 2, D_MODEL),
                                       nn.ReLU(), nn.Linear(D_MODEL, N_CLASSES))
        self.line_head = nn.Linear(D_MODEL, 1)

    def forward(self, batch):
        tok = batch["tok"]
        tlen = batch["tlen"]
        tri = batch["tri"]
        trilen = batch["trilen"]
        struct = batch["struct"]
        n_lines = batch["n_lines"]
        b, n = tok.shape[0], tok.shape[1]
        line = self.line_enc(tok, tlen, tri, trilen, struct)
        mask = (torch.arange(n, device=tok.device)[None, :] < n_lines[:, None]).float()
        line = line * mask.unsqueeze(2)
        ctx = self.ctx2(self.ctx1(line, mask), mask)
        denom = mask.sum(dim=1, keepdim=True).clamp(min=1)
        mean = (ctx * mask.unsqueeze(2)).sum(dim=1) / denom
        mx = ctx.masked_fill(mask.unsqueeze(2) == 0, -1e4).max(dim=1).values
        sp_mean = (struct * mask.unsqueeze(2)).sum(dim=1) / denom
        sp_max = struct.masked_fill(mask.unsqueeze(2) == 0, -1e4).max(dim=1).values
        snip_logits = self.snip_head(torch.cat([mean, mx, sp_mean, sp_max], dim=1))
        line_logits = self.line_head(ctx).squeeze(2)
        return snip_logits, line_logits

    @torch.no_grad()
    def predict(self, batch: dict) -> dict:
        self.eval()
        sl, ll = self.forward(batch)
        probs = F.softmax(sl, dim=1)[0].cpu().numpy()
        n = int(batch["n_lines"][0])
        p_line = torch.sigmoid(ll[0, :n]).cpu().numpy()
        top = int(probs.argmax())
        return {"probs": probs, "top_class": CLASSES[top],
                "p_vacuous": float(1.0 - probs[0]), "p_line": p_line, "n_lines": n}


def collate(encodings: list) -> dict:
    b = len(encodings)
    n = max(e["n_lines"] for e in encodings)
    t = MAX_TOKENS
    tok = np.zeros((b, n, t), dtype=np.int64)
    tlen = np.zeros((b, n), dtype=np.int64)
    tri = np.zeros((b, n, t), dtype=np.int64)
    trilen = np.zeros((b, n), dtype=np.int64)
    struct = np.zeros((b, n, vf.STRUCT_DIM), dtype=np.float32)
    nl = np.zeros(b, dtype=np.int64)
    for i, e in enumerate(encodings):
        k = e["n_lines"]
        tok[i, :k] = e["tok"]
        tlen[i, :k] = e["tlen"]
        tri[i, :k] = e["tri"]
        trilen[i, :k] = e["trilen"]
        struct[i, :k] = e["struct"]
        nl[i] = k
    return {"tok": torch.from_numpy(tok), "tlen": torch.from_numpy(tlen),
            "tri": torch.from_numpy(tri), "trilen": torch.from_numpy(trilen),
            "struct": torch.from_numpy(struct), "n_lines": torch.from_numpy(nl)}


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
            scale = (amax / 127.0)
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


def count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters())
