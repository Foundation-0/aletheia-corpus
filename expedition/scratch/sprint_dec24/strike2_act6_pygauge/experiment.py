import gc
import math
import os
import statistics
import subprocess
import sys
import threading
import time

import numpy as np
import pyarrow
import tokenizers
import torch
import torch.nn.functional as F
from torch import nn

import gauge
from codec import SEEDS, bpb, require
from data import T, W, corpora, emit, prepare, sha

STEPS = 300
B = 12
GPU = "cuda"
PY = 2048
PYF = 927
power = []


def monitor():
    with subprocess.Popen(
        [
            "nvidia-smi",
            "--query-gpu=power.draw,memory.used",
            "--format=csv,noheader,nounits",
            "-lms",
            "500",
        ],
        stdout=subprocess.PIPE,
        text=True,
    ) as proc:
        for line in proc.stdout:
            try:
                power.append(tuple(map(float, line.split(","))))
            except ValueError:
                pass


class Block(nn.Module):
    def __init__(self, d, f):
        super().__init__()
        self.norm = nn.LayerNorm(d)
        self.qkv = nn.Linear(d, 3 * d, bias=False)
        self.proj = nn.Linear(d, d, bias=False)
        self.ff = nn.Sequential(
            nn.LayerNorm(d),
            nn.Linear(d, f, bias=False),
            nn.GELU(),
            nn.Linear(f, d, bias=False),
        )

    def forward(self, x):
        b, t, d = x.shape
        q, k, v = self.qkv(self.norm(x)).view(b, t, 3, 4, d // 4).permute(2, 0, 3, 1, 4)
        a = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        x = x + self.proj(a.transpose(1, 2).reshape(b, t, d))
        return x + self.ff(x)


class Model(nn.Module):
    def __init__(self, v):
        super().__init__()
        d = 128
        self.v = v
        f = PYF if v == PY else 928 + (2048 - v) // 8
        self.emb = nn.Embedding(v + 1, d)
        nn.init.normal_(self.emb.weight, std=0.08)
        self.pos = nn.Parameter(torch.randn(T, d) * 0.02)
        self.layers = nn.Sequential(*(Block(d, f) for _ in range(4)), nn.LayerNorm(d))
        if v == PY:
            self.tags = nn.Embedding(6, d)
            nn.init.normal_(self.tags.weight, std=0.02)
            self.gate = nn.Linear(d, 2, bias=False)
        self.params = sum(p.numel() for p in self.parameters())
        require(self.params == 1509760, "budget")
        self.tables = (v + 1 + (6 if v == PY else 0)) * d
        self.flops = (
            6 * STEPS * T * B * d * (16 * d + 8 * f + v + (2 if v == PY else 0) + 8 * T)
        )

    def forward(self, x, feat=None, last=False):
        h = self.emb(x) + self.pos[: x.shape[1]]
        if feat is not None:
            tags = F.pad(feat[:, :-1, 4].long(), (1, 0))
            h = h + self.tags(tags)
        h = self.layers(h)
        if last:
            h = h[:, -1]
        return F.linear(h, self.emb.weight[:-1]), self.gate(
            h
        ) if feat is not None else None


def shifted(y, v):
    return F.pad(y[:, :-1].clamp_min(0), (1, 0), value=v)


def nll(model, y, features=None, x=None, eval_mode=False):
    logits, head = model(shifted(y, model.v) if x is None else x, features)
    if eval_mode:
        logits = logits.double()
    loss = F.cross_entropy(logits.flatten(0, 1), y.flatten(), reduction="none").view_as(
        y
    )
    if features is None:
        return loss
    # Sum the entire spelling before mixing. One probability per lexical
    # unit with a disjoint, terminal-marked base code. No label in either gate.
    group, prior, count, recency, _ = features.unbind(-1)
    base = torch.zeros_like(loss).scatter_add_(1, group.long(), loss)
    g, a = head.to(loss.dtype).unbind(-1)
    odds = g + prior
    alpha = count + torch.sigmoid(a) * (recency - count)
    copy = torch.log(alpha.clamp_min(1e-35)).masked_fill(count == 0, -torch.inf)
    return -torch.logaddexp(-base - F.softplus(odds), copy - F.softplus(-odds))


@torch.no_grad()
def mutation(model, y, feat):
    # Compare all predictions up to and including the first mutated target.
    cutoff = torch.tensor([0, 1, 2, 3, 5, 7, 11, 15, 21, 31, 43, 63], device=GPU)[
        :, None
    ]
    pos = torch.arange(T, device=GPU)[None, :]
    alt = torch.where(pos < cutoff, y, (y + 37) % model.v)
    mutated = (
        None
        if feat is None
        else torch.where((pos < cutoff)[:, :, None], feat, torch.zeros_like(feat))
    )
    for a, b in zip(
        model(shifted(y, model.v), feat), model(shifted(alt, model.v), mutated)
    ):
        if a is not None:
            require(torch.equal(a[pos <= cutoff], b[pos <= cutoff]), "future logits")
    return B


def doc_tokens(a, docs):
    start = 0
    for d in docs:
        end = start + (len(d) + W - 1) // W
        x = a[start:end]
        yield x[x >= 0]
        start = end
    require(start == len(a), "framing")


def training_windows(a, docs):
    # Uniform sampling over all document-contained length 257 sequences.
    ids = []
    offset = 0
    for ds in doc_tokens(a, docs):
        ids.append(np.arange(offset, offset + len(ds) - T, dtype=np.int64))
        offset += len(ds)
    return torch.as_tensor(a[a >= 0], device=GPU).unfold(0, T + 1, 1), torch.as_tensor(
        np.concatenate(ids), device=GPU
    )


@torch.no_grad()
def sliding(model, a, docs):
    out = []
    full = 0
    for seq in doc_tokens(a, docs):
        z = torch.as_tensor(seq, device=GPU, dtype=torch.long)
        first = z[:T].view(1, -1)
        out.append(nll(model, first, eval_mode=True).flatten())
        if len(z) > T:
            for windows in z.unfold(0, T + 1, 1).split(512):
                logits = model(windows[:, :-1], last=True)[0]
                out.append(
                    F.cross_entropy(logits.double(), windows[:, -1], reduction="none")
                )
                full += len(windows)
    loss = torch.cat(out).cpu().numpy()
    require(
        len(loss) == (a >= 0).sum()
        and full == sum(max(0, len(z) - T) for z in doc_tokens(a, docs)),
        "slide coverage",
    )
    return np.add.reduceat(loss, np.cumsum((a >= 0).sum(1)) - (a >= 0).sum(1)), full


@torch.no_grad()
def score(model, a, feat=None):
    lens = (a >= 0).sum(1)
    order = np.argsort(lens, kind="stable")
    out = []
    for ii in np.array_split(order, math.ceil(len(order) / 64)):
        t = lens[ii].max()
        yy = torch.as_tensor(a[ii, :t], device=GPU, dtype=torch.long)
        ff = None if feat is None else torch.as_tensor(feat[ii, :t], device=GPU)
        out.append(nll(model, yy, ff, eval_mode=True).sum(1))
    return torch.cat(out).cpu().numpy()[np.argsort(order)]


def fit(
    case, arm, seed, train, test, docs, rows, ctrl, features=(None, None), slide=None
):
    v = PY if arm.startswith("py") else 8192 if arm.startswith("static") else 1024
    torch.manual_seed(seed)
    torch.cuda.reset_peak_memory_stats()
    model = Model(v).to(GPU)
    gen = torch.Generator(device=GPU).manual_seed(seed + 500)
    ids = torch.randint(
        len(train) if slide is None else len(slide[1]),
        (STEPS, B),
        device=GPU,
        generator=gen,
    )
    sample = sha(ids.cpu().numpy().tobytes())
    ftrain, ftest = features
    if slide is not None:
        batch = slide[0][slide[1][ids]].long()
        inputs, targets = batch[:, :, :-1], batch[:, :, 1:]
    else:
        targets = torch.as_tensor(train, device=GPU)[ids].long()
        inputs = [None] * STEPS
    if ftrain is not None:
        ft = torch.as_tensor(ftrain, device=GPU)[ids]
    else:
        ft = [None] * STEPS
    opt = torch.optim.AdamW(model.parameters(), lr=0.003, weight_decay=0.01, fused=True)
    torch.cuda.synchronize()
    p0 = len(power)
    start = time.perf_counter()
    for step, (y, x, feat) in enumerate(zip(targets, inputs, ft)):
        opt.param_groups[0]["lr"] = (
            0.003
            * min(1, (step + 1) / 16)
            * (0.55 + 0.45 * math.cos(math.pi * step / STEPS))
        )
        opt.zero_grad(set_to_none=True)
        with torch.autocast("cuda", dtype=torch.bfloat16):
            if feat is None:
                logits, _ = model(shifted(y, v) if x is None else x)
                loss = F.cross_entropy(logits.flatten(0, 1), y.flatten())
            else:
                loss = nll(model, y, feat).sum() / (y >= 0).sum()
        loss.backward()
        opt.step()
    torch.cuda.synchronize()
    elapsed = time.perf_counter() - start
    p1 = len(power)
    model.eval()
    mutations = mutation(model, targets[0], ft[0])
    start = time.perf_counter()
    full = 0
    if slide is not None:
        raw, full = sliding(model, test, docs)
    else:
        raw = score(model, test, ftest)
    eval_s = time.perf_counter() - start
    require(
        np.isfinite(raw).all() and (raw >= 0).all() and len(raw) == len(rows), "nll"
    )
    count = int((targets >= 0).sum().item())
    tokens = int((test >= 0).sum())
    doc_nats = np.bincount(rows[:, 0], weights=raw).tolist()
    values = dict(case=case, arm=arm, seed=seed)
    emit(
        "fit",
        **values,
        vocab=v,
        params=model.params,
        embedding=model.tables,
        including_positions=model.tables + T * 128,
        dense_train_flops=model.flops,
        steps=STEPS,
        sample_sha256=sample,
        train_s=elapsed,
        train_tokens=count,
        train_tokens_s=count / elapsed,
        eval_s=eval_s,
        eval_tokens_s=tokens / eval_s,
        scored_tokens=tokens,
        full=full,
        bytes=int(rows[:, 2].sum()),
        bpb=bpb(math.fsum(doc_nats), int(rows[:, 2].sum()), len(docs)),
        prefix_checks=mutations,
        peak_allocated=torch.cuda.max_memory_allocated(),
        peak_reserved=torch.cuda.max_memory_reserved(),
        train_watts=[p[0] for p in power[p0:p1]],
    )
    emit("docs", **values, nats=doc_nats)
    if arm not in ("doc_l2", "static_slide", "py_doc", "reset_l2"):
        return
    by_arm = {arm: raw}
    if arm == "doc_l2":
        for key, seq in ctrl.items():
            by_arm[key] = score(model, seq)
    for sub, mask in strata(rows).items():
        if mask.any():
            emit(
                "subset",
                **values,
                subset=sub,
                blocks=int(mask.sum()),
                bytes=int(rows[mask, 2].sum()),
                bits={
                    key: math.fsum(arr[mask]) / math.log(2)
                    for key, arr in by_arm.items()
                    if key != "unrelated" or (rows[mask, 6] >= 0).all()
                    if key != "equal_slots" or (rows[mask, 7] >= 0).all()
                },
            )


def strata(r):
    use = r[:, 5] > 0
    return {
        "past": use,
        "swap": use & (r[:, 6] >= 0),
        "both": use & (r[:, 7] >= 0),
        "far": use & (r[:, 11] > 0),
        "near_only": use & (r[:, 11] == 0) & (r[:, 10] > 0),
        "no_hit": use & ((r[:, 10] + r[:, 11]) == 0),
        "prior_far": use & (r[:, 12] > 0),
        "gt1093": use & (r[:, 13] > 0),
    }


def run(case):
    train, test = corpora(case)
    data, ctrl, rows, direct = prepare(case, train, test)
    emit(
        "control",
        case=case,
        assignment_sha256=sha(rows.tobytes()),
        mean_window_bytes=float(rows[rows[:, 5] > 0, 4].mean()),
        documents=len(set(rows[rows[:, 5] > 0, 0].tolist())),
        **gauge.tests(direct),
    )
    for arm in [
        "static",
        "doc_l2",
        "doc_no",
        "doc_safe",
        "reset_no",
        "reset_l2",
        "reset_safe",
        "static_slide",
        "py_reset",
        "py_doc",
    ]:
        emit("begin", case=case, arm=arm)
        feat = (None, None)
        slide = None
        if arm.startswith("py"):
            if arm == "py_reset":
                spell = gauge.lexicon(train, case)
            a, f1 = gauge.build(case, "train", train, direct, spell, arm == "py_doc")
            b, f2 = gauge.build(case, "test", test, direct, spell, arm == "py_doc")
            feat = (f1, f2)
        else:
            key = arm.split("_slide")[0]
            a, b = data["train"][key], data["test"][key]
            if arm == "static_slide":
                slide = training_windows(a, train)
        for seed in SEEDS[:3]:
            fit(case, arm, seed, a, b, test, rows, ctrl, feat, slide)
        gc.collect()


if __name__ == "__main__":
    require(
        os.environ.get("STRIKE2_HF_JOB") == "1"
        and os.getenv("CUDA_VISIBLE_DEVICES") != "",
        "HF Jobs only",
    )
    require(
        torch.cuda.device_count() == 1 and "L4" in torch.cuda.get_device_name(),
        "L4 only",
    )
    torch.backends.cuda.matmul.allow_tf32 = True
    torch.set_num_threads(2)
    threading.Thread(target=monitor, daemon=True).start()
    emit(
        "hardware",
        device=torch.cuda.get_device_name(),
        capacity=torch.cuda.get_device_properties(0).total_memory,
        torch=torch.__version__,
        cuda=torch.version.cuda,
        numpy=np.__version__,
        python=sys.version,
        tokenizers=tokenizers.__version__,
        arrow=pyarrow.__version__,
        weights=0,
    )
    for case in ["cpython", "wiki"]:
        run(case)
    watts = [a for a, b in power]
    emit(
        "done",
        power_samples=len(watts),
        mean_w=statistics.mean(watts) if watts else None,
        peak_w=max(watts, default=None),
        peak_used_mib=max((b for a, b in power), default=None),
    )
