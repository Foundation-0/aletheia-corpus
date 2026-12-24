"""Batch-one CPU prefill telemetry for Llama-style SwiGLU decoders."""

import json
import time
import resource
from pathlib import Path
import torch
import torch.nn.functional as F
from transformers import AutoTokenizer, AutoModelForCausalLM

ROOT = Path(__file__).resolve().parent
MODEL = "HuggingFaceTB/SmolLM2-360M"
SNAP = next(
    (
        Path.home()
        / ".cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots"
    ).glob("*/model.safetensors")
).parent
KEYS = "q k v o gate up down".split()
R = 4


def load():
    start = time.perf_counter()
    tokenizer = AutoTokenizer.from_pretrained(SNAP, local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        SNAP, local_files_only=True, dtype=torch.float32, attn_implementation="eager"
    ).eval()
    print(
        "load", time.perf_counter() - start, resource.getrusage(0).ru_maxrss, flush=True
    )
    return model, tokenizer


def encode(obj):
    return json.dumps(obj, separators=(",", ":"), allow_nan=False).encode()


def projections(block):
    return {
        k: getattr(block.self_attn if i < 4 else block.mlp, k + "_proj")
        for i, k in enumerate(KEYS)
    }


def factors(w):
    u, s, v = torch.svd_lowrank(w, q=16, niter=5)
    u, s, v = u[:, :R], s[:R], v[:, :R]
    sign = v[v.abs().argmax(0), torch.arange(R)].sign()
    return u * sign, s, v * sign


@torch.inference_mode()
def geometry(model, rebuild=False):
    path = ROOT / "weight_cloud_geometry.json"
    cache = ROOT / "basis.pt"
    if not rebuild and path.exists() and cache.exists():
        data = json.loads(path.read_bytes())
        if data["revision"] == SNAP.name:
            return torch.load(cache, weights_only=True)
    torch.manual_seed(299)
    layers = []
    bases = []
    for block in model.model.layers:
        weights = {k: p.weight for k, p in projections(block).items()}
        heads = weights["o"].T.reshape(model.config.num_attention_heads, -1)
        neurons = weights["down"].T

        def cloud(x):
            u, s, _ = factors(x - x.mean(0))
            return (u * s)[:, :3]

        xyz = cloud(neurons)
        clusters = ((xyz > 0).long() * torch.tensor([1, 2, 4])).sum(1)
        layer = dict(
            heads=cloud(heads).tolist(),
            neurons=xyz.tolist(),
            clusters=clusters.tolist(),
            modes={},
        )
        basis = dict(cluster=clusters, length=neurons.norm(dim=1))
        for k, w in weights.items():
            u, s, v = factors(w)
            angles = (
                torch.linalg.svdvals(bases[-1][k][1].T @ v).clamp(0, 1).acos().tolist()
                if bases
                else []
            )
            # Three signed projections on fixed disjoint coordinate groups.
            coords = torch.stack([u[i::3].sum(0) for i in range(3)], 1) * s[:, None]
            energy = w.square().sum()
            layer["modes"][k] = dict(
                xyz=coords.tolist(),
                sigma=s.tolist(),
                stableRank=float(energy / s[0] ** 2),
                energy=float(s.square().sum() / energy),
                angles=angles,
            )
            basis[k] = (s, v)
        layers.append(layer)
        bases.append(basis)
    path.write_bytes(encode(dict(model=MODEL, revision=SNAP.name, layers=layers)))
    torch.save(bases, cache)
    return bases


if __name__ == "__main__":
    geometry(load()[0], True)
    print(resource.getrusage(0).ru_maxrss)


def router_frame(logits, k, lipschitz=None):
    """Adapter for router hooks. Bound is for pairwise gaps in input infinity norm."""
    scores, ids = logits.topk(k + 1)
    gap = scores[..., k - 1] - scores[..., k]
    out = dict(routerLogits=logits, expertIds=ids[..., :k], routerMargin=gap)
    if lipschitz is not None and lipschitz > 0:
        out["boxRadius"] = gap / lipschitz
    return out


def forward(model, ids, zoom, ablate=None, routers=()):
    """Return model output and per-block taps. Intervention substitutes a cloned input."""
    taps = [{} for _ in model.model.layers]
    handles = []

    def capture(row, key):
        def hook(module, x, y):
            row[key] = y[0]
            if key in ("o", "down", "q"):
                row[key + "In"] = x[0][0]

        return hook

    def mute(module, x):
        z = x[0].clone()
        z.unflatten(-1, (model.config.num_attention_heads, -1))[:, :, ablate[1]] = 0
        return (z,)

    def route(row, adapter):
        def hook(module, x, y):
            row["router"] = adapter(y)

        return hook

    try:
        for i, b in enumerate(model.model.layers):
            for k, p in projections(b).items():
                if k in ("o", "down") or zoom >= 2:
                    handles.append(p.register_forward_hook(capture(taps[i], k)))
                if k == "o" and ablate and i == ablate[0]:
                    handles.append(p.register_forward_pre_hook(mute))
        for i, module, adapter in routers:
            handles.append(module.register_forward_hook(route(taps[i], adapter)))
        out = model(
            ids, use_cache=False, output_attentions=zoom >= 1, output_hidden_states=True
        )
        return out, taps
    finally:
        for handle in handles:
            handle.remove()


def lens(model, h):
    logits = model.lm_head(model.model.norm(h[None]))[0]
    values, idx = logits.topk(5)
    return logits, logits.log_softmax(-1), idx, values[:, 0] - values[:, 1]


def split(a, s, v, s0, v0, w):
    gate = (s - s0) * (v + v0) * 0.5
    value = (v - v0) * (s + s0) * 0.5
    delta = (s - s0) * v + s0 * (v - v0)
    direction = a @ w

    def gain(d):
        return accurate_sum(direction * d) / a.square().sum(-1).clamp_min(1e-30)

    g, x, y = map(gain, (delta, gate, value))
    return torch.stack((g, x, y), 1)


def micro(row, dense, b, t, basis, a, target, verify):
    g, v, z = t["gate"], t["up"], t["downIn"]
    s = F.silu(g)
    u0 = b.post_attention_layernorm(dense["input"])
    s0 = F.silu(b.mlp.gate_proj(u0))
    v0 = b.mlp.up_proj(u0)
    w = b.mlp.down_proj.weight
    args = a, s, v, s0, v0, w
    row["gain"] = split(*args)
    if verify:
        dense["check64"] = split(*(x.double() for x in args))
    dense.update(g=g, s=s, v=v, z=z)
    n = z.size(1)
    sorted_z = z.abs().sort(descending=True).values
    total = sorted_z.sum(1).clamp_min(1e-30)
    centered = z - z.mean(1, keepdim=True)
    row["activity"] = torch.stack(
        (
            (z != 0).sum(1),
            1 - ((2 * torch.arange(n) + 1) * sorted_z).sum(1) / (n * total),
            centered.pow(4).mean(1)
            / centered.square().mean(1).square().clamp_min(1e-30),
            sorted_z[:, : (n + 99) // 100].sum(1) / total,
        ),
        1,
    )
    j = z.abs().topk(64).indices
    row.update(neurons=j, firing=z.gather(1, j))
    weighted = z * basis["length"]
    cols = weighted.abs().topk(8).indices
    cosine = F.cosine_similarity(w.T[cols], target[:, None], dim=-1)
    row.update(columns=cols, push=weighted.gather(1, cols), cosine=cosine)
    row["modes"] = torch.stack(
        [
            (
                t[k + "In" if k in ("o", "down") else "qIn"]
                if k not in ("gate", "up")
                else b.post_attention_layernorm(dense["input"] + a)
            )
            @ basis[k][1]
            * basis[k][0]
            for k in KEYS
        ],
        1,
    )
    return j


def graph(row, b, next_block, writes, j, basis):
    # Sum absolute gate/up projections over the active set in each octant.
    clusters = basis["cluster"][j]
    scores = sum(
        (writes @ p.weight[j].transpose(1, 2)).abs()
        for p in (b.mlp.gate_proj, b.mlp.up_proj)
    )
    aggregate = scores.new_zeros((*scores.shape[:2], 8))
    aggregate.scatter_add_(2, clusters[:, None].expand_as(scores), scores)
    row["clusterWeight"], row["clusterId"] = aggregate.topk(2)
    if next_block is not None:
        att = next_block.self_attn
        heads = writes.size(1)
        q = att.q_proj(writes).unflatten(-1, (heads, -1))
        k = att.k_proj(writes).unflatten(-1, (-1, q.size(-1)))
        strength = q.norm(dim=-1) + k.norm(dim=-1).repeat_interleave(
            heads // k.size(2), 2
        )
        row["nextWeight"], row["nextHead"] = strength.topk(2)


@torch.inference_mode()
def capture(model, ids, bases, zoom, verify=False, routers=()):
    out, taps = forward(model, ids, zoom, routers=routers)
    target = model.lm_head.weight[out.logits[0].argmax(-1)]
    h0 = out.hidden_states[0][0]
    prev = lens(model, h0)[1]
    rows = []
    full = []
    blocks = model.model.layers
    for i, (b, t) in enumerate(zip(blocks, taps)):
        h = out.hidden_states[i][0]
        a, m = t["o"], t["down"]
        end = (h + a) + m
        logits, lp, idx, margin = lens(model, end)
        p = lp.exp()
        row = dict(
            residual=end.norm(dim=1),
            attention=a.norm(dim=1),
            mlp=m.norm(dim=1),
            turn=F.cosine_similarity(end, h),
            alignment=F.cosine_similarity(a, m),
            top=idx,
            prob=p.gather(1, idx),
            entropy=-(p * lp).sum(1),
            margin=margin,
            kl=(p * (lp - prev)).sum(1),
        )
        row.update(t.get("router", {}))
        prev = lp
        dense = dict(input=h, end=end, a=a, m=m, logits=logits)
        if zoom >= 1:
            att = out.attentions[i][0].transpose(0, 1)
            heads = att.size(1)
            chunks = t["oIn"].unflatten(-1, (heads, -1))
            wo = b.self_attn.o_proj.weight.unflatten(1, (heads, -1))
            writes = torch.einsum("thd,nhd->thn", chunks, wo)
            dense.update(writes=writes, arcs=att)
            row.update(
                headNorm=writes.norm(dim=-1),
                signed=(writes * F.normalize(end)[:, None]).sum(-1),
                dla=(writes * target[:, None]).sum(-1),
                headEntropy=-torch.special.xlogy(att, att).sum(-1),
            )
            row["edgeWeight"], row["source"] = att.topk(min(3, att.size(-1)))
        if zoom >= 2:
            j = micro(row, dense, b, t, bases[i], a, target, verify)
            graph(
                row,
                b,
                blocks[i + 1] if i + 1 < len(blocks) else None,
                writes,
                j,
                bases[i],
            )
        rows.append(row)
        full.append(dense)
    intervention = None
    if zoom == 3:
        scores = torch.stack([r["dla"][-1] for r in rows])
        intervention = divmod(int(scores.argmax()), scores.size(1))
        alt, other = forward(model, ids, 0, intervention)
        for i, (r, d, t) in enumerate(zip(rows, full, other)):
            end = alt.hidden_states[i][0] + t["o"] + t["down"]
            logits, _, idx, margin = lens(model, end)
            d.update(delta=end - d["end"], altLogits=logits)
            r.update(
                deltaNorm=d["delta"].norm(dim=1),
                deltaMargin=margin - r["margin"],
                altTop=idx[:, 0],
            )
    if verify:
        return rows, full, intervention, verify_capture(model, out, rows, full)
    return rows, full, intervention


def verify_capture(model, out, rows, full):
    h = full[0]["input"]
    total = h.double()
    for d in full:
        h = h + d["a"] + d["m"]
        total += d["a"].double() + d["m"].double()

    def error(x):
        return float((x[:, 0] - x[:, 1] - x[:, 2]).abs().max())

    checks = dict(
        split32=max(error(r["gain"]) for r in rows),
        split64=max(error(d["check64"]) for d in full),
        telescope=float((h - full[-1]["end"]).abs().max()),
        normalized=float(
            (model.model.norm(h[None]) - out.hidden_states[-1]).abs().max()
        ),
        accumulation=float((total - h).abs().max()),
        logits=float((full[-1]["logits"] - out.logits[0]).abs().max()),
        heads=max(float((d["writes"].sum(1) - d["a"]).abs().max()) for d in full),
    )
    print("checks", checks, flush=True)
    if not (
        checks["split32"] < 1e-5
        and checks["split64"] < 1e-12
        and checks["telescope"] == checks["normalized"] == checks["logits"] == 0
    ):
        raise ArithmeticError(checks)
    return checks


def packet(ids, rows, zoom, ablation=None):
    return dict(
        version=1,
        zoom=zoom,
        tokens=ids[0].tolist(),
        ablation=ablation,
        layers=[{k: x.tolist() for k, x in row.items()} for row in rows],
    )


def binary(ids, rows, zoom, ablation, codec):
    """Little-endian batch. Each field has a contiguous layer prefix."""
    import numpy as np
    import struct

    header = packet(ids, [], zoom, ablation)
    header.pop("layers")
    header.update(codec=codec, fields={})
    if codec == "dense":
        chunks = []
        for k in dict.fromkeys(k for r in rows for k in r):
            arrays = [r[k].numpy() for r in rows if k in r]
            dtype = "<f4" if arrays[0].dtype.kind == "f" else "<i4"
            header["fields"][k] = [(len(arrays), *arrays[0].shape), dtype, 1.0]
            chunks.extend((x, dtype) for x in arrays)
        data = encode(header)
        yield struct.pack("<I", len(data)) + data
        for x, dtype in chunks:
            yield x.astype(dtype, copy=False).tobytes()
        return
    body = bytearray()
    for k in dict.fromkeys(k for r in rows for k in r):
        x = np.stack([r[k].numpy() for r in rows if k in r])
        if any(k not in r for r in rows[: len(x)]):
            raise ValueError("binary fields require contiguous layers from zero")
        scale = 1.0
        if x.dtype.kind != "f":
            y = x.astype("<i4")
        else:
            d = x.astype("float32")
            d[:, 1:] = np.diff(d, axis=1)
            if codec == "fp16":
                y = d.astype("<f2")
            elif codec == "int8":
                scale = float(abs(d).max()) / 127 or 1.0
                y = np.rint(d / scale).astype("i1")
            else:
                raise ValueError(codec)
        header["fields"][k] = [x.shape, y.dtype.str, scale]
        body.extend(y.tobytes())
    data = encode(header)
    yield struct.pack("<I", len(data)) + data + body


def accurate_sum(x):
    """Pairwise TwoSum with carried roundoff, in the input dtype."""
    correction = 0
    while x.shape[-1] > 1:
        if x.shape[-1] % 2:
            x = F.pad(x, (0, 1))
        a, b = x.chunk(2, -1)
        x = a + b
        t = x - a
        correction = correction + ((a - (x - t)) + (b - t)).sum(-1)
    return x[:, 0] + correction
