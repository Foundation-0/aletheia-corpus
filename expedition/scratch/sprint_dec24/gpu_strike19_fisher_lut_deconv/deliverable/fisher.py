"""Position-diagonal reverse mode for a causal network in eval mode."""

import sys
from contextlib import ExitStack
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
import torch.nn.functional as F
from safetensors.torch import load_file, save_file
from transformers.models.lfm3 import modeling_lfm3 as native

from common import (
    RES,
    TMP,
    calibration,
    install,
    path,
    projections,
    read,
    ref,
    run,
    save,
    slots,
    store,
    student,
    teacher,
    val,
)
from lut4 import check
from march import march
from preflight import sha

sdpa = F.scaled_dot_product_attention
conv = native.causal_conv1d_fn


def self_conv(x, w, bias, **kw):
    out = conv(x.detach(), w, bias, **kw)
    # A later position cannot feed back into this token in a causal model.
    return out + (x - x.detach()) * w[None, :, -1, None]


def self_attention(
    q,
    k,
    v,
    attn_mask=None,
    dropout_p=0.0,
    is_causal=False,
    scale=None,
    enable_gqa=False,
):
    check(not dropout_p and q.size(2) == k.size(2), "training or cached attention")
    scale = scale or q.size(-1) ** -0.5
    # The Q path already has no off-diagonal blocks.
    out = sdpa(
        q,
        k.detach(),
        v.detach(),
        attn_mask=attn_mask,
        dropout_p=0.0,
        is_causal=is_causal,
        scale=scale,
        enable_gqa=enable_gqa,
    )
    repeat = q.size(1) // k.size(1)
    if repeat != 1:
        k = k.repeat_interleave(repeat, dim=1)
        v = v.repeat_interleave(repeat, dim=1)
    with torch.no_grad():
        z = (q.float() @ k.float().mT) * scale
        if is_causal:
            z.masked_fill_(torch.ones_like(z, dtype=torch.bool).triu(1), -torch.inf)
        if attn_mask is not None:
            if attn_mask.dtype == torch.bool:
                z.masked_fill_(~attn_mask, -torch.inf)
            else:
                z.add_(attn_mask)
        prob = z.softmax(-1).diagonal(dim1=-2, dim2=-1).unsqueeze(-1).contiguous()
    # dO_t = P_tt (dV_t + (V_t-O_t) * scale * Q_t.dK_t), in addition to dQ.
    dk = ((k - k.detach()).float() * q.detach().float()).sum(-1, True)
    term = (v - v.detach()).float() + scale * dk * (
        v.detach().float() - out.detach().float()
    )
    return out + (prob * term).to(out.dtype)


@torch.enable_grad()
def gradients(m, x, h, single=None):
    outputs = {}
    with ExitStack() as stack:
        if single is None:
            stack.enter_context(
                patch.object(F, "scaled_dot_product_attention", self_attention)
            )
            stack.enter_context(patch.object(native, "causal_conv1d_fn", self_conv))
        for key, p in projections(m).items():

            def capture(m, args, y, k=key):
                outputs[k] = y

            stack.enter_context(p.register_forward_hook(capture))
        u = m.model.embed_tokens(x).detach().requires_grad_(True)
        student_h = m.model(inputs_embeds=u, use_cache=False).last_hidden_state
        lp = m.lm_head(h).float().log_softmax(-1)
        lq = m.lm_head(student_h).float().log_softmax(-1)
        kl = (lp.exp() * (lp - lq)).sum(-1)
        check((kl > 0).all(), "degenerate KL")
        root = (2 * kl).sqrt()
        loss = root.sum() if single is None else root[:, single].sum()
        grads = torch.autograd.grad(loss, list(outputs.values()))
        return kl.detach(), dict(zip(outputs, grads))


def measure(m, ids, th):
    check(m.config._attn_implementation == "sdpa", "requires native SDPA")
    data = {}
    diag = {}
    for i in range(48):
        x, h = ids[i : i + 1], th[i : i + 1]
        if i == 0:
            baseline, g = gradients(m, x, h, 127)
            g = {k: v[:, 127].float().clone() for k, v in g.items()}
        kl, grad = gradients(m, x, h)
        if i == 0:
            check(torch.equal(kl, baseline), "derivative wrapper changed forward")
            a, b = [
                torch.cat([v.flatten() for v in d.values()])
                for d in [g, {k: v[:, 127].float() for k, v in grad.items()}]
            ]
            diag = dict(
                relative_error=float((a - b).norm() / a.norm()),
                cosine=float(F.cosine_similarity(a, b, dim=0)),
            )
            print("single-token check", diag)
            check(diag["cosine"] > 0.999, "same-position VJP")
        for k, v in grad.items():
            s = v.float().square()
            tk, rk = k + ".token", k + ".row"
            if tk not in data:
                data[tk] = s.new_empty((48, 256))
                data[rk] = s.new_zeros(s.size(-1))
            data[tk][i] = s.sum(-1)[0]
            data[rk].add_((s * (2 * kl[..., None])).sum((0, 1)) / (48 * 256))
        del grad
        if i % 4 == 3:
            print("backward", i + 1)
    check(len(data) == 306, "projection count")
    report = {}
    for k, w in data.items():
        check(w.isfinite().all() and w.mean() > 0, k)
        report[k] = [float(w.min()), float(w.mean()), float(w.max())]
    save_file(data, str(TMP / "sensitivities.safetensors"))
    return dict(stats=report, check=diag, sha256=sha(TMP / "sensitivities.safetensors"))


def weights(m, beta):
    if beta == 0:
        return None
    d = load_file(str(TMP / "sensitivities.safetensors"), device="cuda:0")
    out = {}
    for k in projections(m):
        v = d[k + ".token"].pow(beta)
        out[k] = (v / v.mean(), d[k + ".row"].pow(beta))
    return out


def fit():
    _, ids = calibration()
    th = ref()
    m, t = student(), teacher()
    a = slots("A")
    cv = {0.0: read(RES / "start.json")["result"]["S1_hyper"]}
    for beta in [0.25, 0.5, 1.0]:
        install(m, a)
        d, audit = march(t, m, ids, update=True, weights=weights(m, beta))
        store("F" + str(beta), d)
        save(RES / ("F" + str(beta) + ".json"), audit)
        cv[beta] = val(m, ids, th, 48)
        print("beta", beta, cv[beta])
    beta = min(cv, key=cv.get)
    d = slots("S1" if not beta else "F" + str(beta))
    store("F1", d)
    install(m, d)
    return dict(
        hyper=cv, beta=beta, selection=val(m, ids, th, 56), sha256=sha(path("F1"))
    )


if __name__ == "__main__":
    if sys.argv[1] == "sensitivities":
        run(
            "sensitivities",
            lambda: measure(student(), calibration()[1][:48], ref()[:48]),
        )
    else:
        run("fisher", fit)
