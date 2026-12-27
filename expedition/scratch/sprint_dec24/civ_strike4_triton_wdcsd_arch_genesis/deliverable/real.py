"""Offline teacher-forced Qwen2.5 decode with branch-specific cache updates."""

import hashlib
import json
from pathlib import Path
import sys
import torch
import torch.nn.functional as F
import pyarrow.parquet as pq
from tokenizers import Tokenizer
from transformers import Qwen2ForCausalLM
from transformers.models.qwen2.modeling_qwen2 import apply_rotary_pos_emb

sys.path.insert(0, str(Path(__file__).resolve().parent))
from safe_run import run
from triton_wd_csd_attn import Plan
from verify_wd_csd import require, oracle

HUB = Path.home() / ".cache/huggingface/hub"
TEMP = Path("../replays")
N = 32


def qkv(layer, x, rope):
    a = layer.self_attn
    z = layer.input_layernorm(x)
    q, k, v = [
        proj(z).view(1, z.size(1), -1, a.head_dim).transpose(1, 2)
        for proj in (a.q_proj, a.k_proj, a.v_proj)
    ]
    q, k = apply_rotary_pos_emb(q, k, *rope)
    return q, k, v


def finish(layer, x, attn):
    x = x + layer.self_attn.o_proj(attn.transpose(1, 2).reshape_as(x))
    return x + layer.mlp(layer.post_attention_layernorm(x))


def sdpa(q, k, v, causal=False):
    return F.scaled_dot_product_attention(q, k, v, is_causal=causal, enable_gqa=True)


def evaluate(model, tokens, t, name):
    net = model.model
    h = net.config.num_attention_heads
    pos = torch.arange(t, device="cuda")[None, :]
    start = t - N
    x = net.embed_tokens(tokens[:, :start])
    rope = net.rotary_emb(x, pos[:, :start])
    prefix = []
    for layer in net.layers:
        q, k, v = qkv(layer, x, rope)
        prefix.append(tuple(y.contiguous() for y in (k, v)))
        x = finish(layer, x, sdpa(q, k, v, True))
    # Dense and two sparse continuations start from identical prefill KV.
    targets = tokens[0, start + 1 : t + 1]
    result = []
    for mode in ("sdpa", "on", "off", "group_on", "group_off"):
        grouped = mode.startswith("group")
        bos = mode.endswith("on")
        plans = [
            Plan(F.pad(k, (0, 0, 0, N)), F.pad(v, (0, 0, 0, N)), h, length=start, grouped=grouped)
            for k, v in prefix
        ]
        logits, stats, audit, replay = [], [], [], []
        for i in range(start, t):
            x = net.embed_tokens(tokens[:, i : i + 1])
            rope = net.rotary_emb(x, pos[:, i : i + 1])
            for j, (layer, p) in enumerate(zip(net.layers, plans)):
                q, k, v = qkv(layer, x, rope)
                p.k[:, :, i : i + 1].copy_(k)
                p.v[:, :, i : i + 1].copy_(v)
                ref = sdpa(q, p.k[:, :, : i + 1], p.v[:, :, : i + 1])
                if mode == "sdpa":
                    out = ref
                    if i == t - 1:
                        replay.append(tuple(x.cpu() for x in (q, p.k, p.v)))
                else:
                    out = p.decode(q, bos=bos, length=i + 1).to(q.dtype)
                    a, b = ref.float().flatten(), out.float().flatten()
                    stats.append(
                        torch.stack(
                            [
                                (a - b).norm() / a.norm(),
                                F.cosine_similarity(a, b, dim=0),
                                (p.union_count.sum() * p.g if grouped else p.count.sum()),
                                (p.idx[:, 0] != 0).sum() * (p.g if grouped else 1),
                                (a - b).abs().max(),
                            ]
                        )
                    )
                    if i == t - 1:
                        audit.append(dict(layer=j, **oracle(p, q, bos)))
                x = finish(layer, x, out)
            logits.append(model.lm_head(net.norm(x))[0, 0].double())
        z = torch.stack(logits)
        logp = z.log_softmax(-1)
        ppl = float(F.cross_entropy(z, targets).exp())
        if mode == "sdpa":
            base_z, base_logp, base_ppl = z, logp, ppl
            torch.save(replay, TEMP / f"{name}-{t}.pt")
            continue
        agg = torch.stack(stats).double()
        total = sum((i + 64) // 64 for i in range(start, t)) * len(plans) * h
        row = dict(
            model=name,
            t=t,
            bos="on" if bos else "off",
            grouped=grouped,
            positions=N,
            layers=len(plans),
            heads=h,
            blocks=total,
            kept=int(agg[:, 2].sum()),
            pruned_pct=100 * (1 - float(agg[:, 2].sum()) / total),
            first_block_drops=int(agg[:, 3].sum()),
            mean_relative_l2=float(agg[:, 0].mean()),
            max_relative_l2=float(agg[:, 0].max()),
            cosine=float(agg[:, 1].mean()),
            max_attn_abs=float(agg[:, 4].max()),
            max_logit_error=float((z - base_z).abs().max()),
            kl_nats=float((base_logp.exp() * (base_logp - logp)).sum(1).mean()),
            top1_pct=float((z.argmax(1) == base_z.argmax(1)).double().mean() * 100),
            dense_ppl=base_ppl,
            ppl=ppl,
        )
        print(row)
        result.append(dict(**row, audit=audit))
    return result


def main():
    TEMP.mkdir(exist_ok=True)
    data = next(HUB.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test*.parquet"))
    text = "\n".join(pq.read_table(data)["text"].to_pylist())
    for size in ("0.5B", "1.5B"):
        name = "Qwen2.5-" + size
        snap = next((HUB / f"models--Qwen--{name}" / "snapshots").iterdir())
        tok = Tokenizer.from_file(str(snap / "tokenizer.json"))
        model = (
            Qwen2ForCausalLM.from_pretrained(
                str(snap), local_files_only=True, dtype=torch.bfloat16, attn_implementation="sdpa"
            )
            .eval()
            .cuda()
        )
        bos = model.config.bos_token_id
        ids = [bos] + tok.encode(text, add_special_tokens=False).ids[:16384]
        tokens = torch.tensor([ids], device="cuda")
        require(len(ids) == 16385, "short dataset")
        for t in (4096, 8192, 16384):
            print(name, t)
            result = evaluate(model, tokens, t, name)
            for row in result:
                row.update(
                    snapshot=snap.name,
                    corpus=data.parents[1].name,
                    bos_id=bos,
                    token_sha256=hashlib.sha256(tokens[:, : t + 1].cpu().numpy().tobytes()).hexdigest(),
                )
            (TEMP / f"{name}-{t}.json").write_text(json.dumps(result, indent=2))
        del model
        torch.cuda.empty_cache()


if __name__ == "__main__":
    run(main)
