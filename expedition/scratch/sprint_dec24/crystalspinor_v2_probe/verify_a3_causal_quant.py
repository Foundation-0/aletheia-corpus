"""Exact finite-mutation oracle for archived and repaired L6 quantization."""

import json
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from crystalspinor_v2 import CausalPrecision, CrystalSpinorL6, CrystalSpinorV2, base
import torch
from torch.nn import functional as F


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def difference(a, b):
    require(bool(torch.isfinite(a).all() and torch.isfinite(b).all()), "Non-finite logits")
    return {
        "prefix_logit_diffs": int((a.view(torch.int32) != b.view(torch.int32)).count_nonzero()),
        "max_abs_diff": (a - b).abs().max().item(),
    }


def impact(reference, actual, targets):
    require(bool(torch.isfinite(actual).all()), "Non-finite scored logits")
    ref, got = reference.double(), actual.double()
    error = (ref - got).square().sum().item()
    loss = F.cross_entropy(got.flatten(0, 1), targets.flatten()).item()
    base_loss = F.cross_entropy(ref.flatten(0, 1), targets.flatten()).item()
    return {
        "logit_snr_db": 10 * math.log10(ref.square().sum().item() / error) if error else None,
        "logit_squared_error": error, "byte_ppl": math.exp(loss),
        "fp32_byte_ppl": math.exp(base_loss), "delta_byte_ppl": math.exp(loss) - math.exp(base_loss),
        "delta_bpb": (loss - base_loss) / math.log(2), "scored_bytes": targets.numel(),
    }


def gradient_probe(net, ids, precision=None):
    linear = precision.linear if precision else base.direct_linear
    boundary = precision.boundary if precision else base.identity_boundary
    mode = precision.mode if precision else None
    anchor = net.embed(ids, boundary).detach().requires_grad_(True)
    state = anchor
    for _ in range(4):
        state = net.refine(state, anchor, linear, boundary, mode)
    logits = net.readout(state, None, linear, boundary)
    maximum = planted = 0.
    active = 0
    for t in range(ids.size(1) - 1):
        query = (logits[:, t] * torch.sin(torch.arange(256) + t)).sum()
        (grad,) = torch.autograd.grad(query, anchor, retain_graph=True)
        # The planted read uses an actual future anchor coordinate.
        (mutant,) = torch.autograd.grad(query + anchor[:, t + 1, 0].sum(), anchor,
                                        retain_graph=t < ids.size(1) - 2)
        require(bool(torch.isfinite(grad).all()), "Non-finite FP32 gradient")
        maximum = max(maximum, grad[:, t + 1:].abs().max().item())
        planted = max(planted, mutant[:, t + 1:].abs().max().item())
        active += int(grad[:, t].abs().max().item() > 0)
    require(maximum == 0 and planted > 0, "Future gradient oracle")
    if precision is None or precision.name == "w8a8":
        require(active == ids.size(1) - 1, "Active FP32/W8A8 current-token gradient")
    return {"max_future_grad": maximum, "planted_future_grad": planted, "active_vjps": active,
            "path": "Native autograd through " + (precision.name if precision else "FP32")}


@torch.no_grad()
def mutation(net, ids, depth, precision, cuts):
    original = net(ids, depth, precision=precision)
    rows = {}
    for cut in cuts:
        altered = ids.clone()
        altered[:, cut:] = (altered[:, cut:] + 73) % 256
        other = net(altered, depth, precision=precision)
        rows[str(cut)] = difference(original[:, :cut].contiguous(), other[:, :cut].contiguous())
        require(not torch.equal(original[:, cut:], other[:, cut:]), "Inactive suffix mutation")
    return rows


def verify():
    import run_stage2b_rtx3080 as stage

    torch.set_num_threads(1)
    torch.random.default_generator.manual_seed(101)
    archived = CrystalSpinorL6().eval()
    torch.random.default_generator.manual_seed(101)
    net = CrystalSpinorV2(write="delta").eval()
    require(sum(p.numel() for p in net.parameters()) == 813700, "L6 parameter count")
    require(all(torch.equal(p, q) for p, q in zip(archived.state_dict().values(),
                                                  net.state_dict().values())), "L6 initial state")
    ids = torch.arange(24).reshape(1, 24)
    alt = ids.clone()
    alt[:, 6:] += 73
    gradients = gradient_probe(archived, ids)
    row_gradients = {name: gradient_probe(net, ids, CausalPrecision(name))
                     for name in ("w8a8", "q115")}

    @torch.no_grad()
    def archived_run(batch, name):
        codec = stage.Precision(name)
        mode = stage.MODES[name]
        a = archived.embed(batch, codec.boundary)
        state = a
        for _ in range(4):
            state = archived.refine(state, a, codec.linear, codec.boundary, mode,
                                    codec.audit if mode else None)
        return archived.readout(state, None, codec.linear, codec.boundary)

    with torch.no_grad():
        fixed = net(ids, 4)
        require(torch.equal(fixed, archived_run(ids, "fp32")), "FP32 reference parity")
        out = {"status": "PASS", "seed": 101, "depth": 4, "prefix": 6, "fixture_bytes": 24,
               "gradient": gradients, "fp32": mutation(net, ids, 4, None, (1, 6, 15, 16, 17, 23))}
        for name, source, expected in (("w8a8", "w8a8", 1536), ("q115", "q115_nearest", 892)):
            global_codec = CausalPrecision(name, "global")
            a, b = [net(batch, 4, precision=global_codec) for batch in (ids, alt)]
            for batch, computed in ((ids, a), (alt, b)):
                require(torch.equal(computed, archived_run(batch, source)), "Archived codec parity")
            leak = difference(a[:, :6], b[:, :6])
            require(leak["prefix_logit_diffs"] == expected and leak["max_abs_diff"] > 0, "Astra leak")
            row = {"global": leak, "archived_global_tensor_equal": True, "row_gradient": row_gradients[name]}
            for label, codec in (("row", CausalPrecision(name)),
                                 ("row_archived_store", CausalPrecision(name, archive_q115=True, archive_w8=True))):
                cuts = mutation(net, ids, 4, codec, (1, 6, 15, 16, 17, 23))
                duo, changed = torch.cat((ids, ids)), torch.cat((ids, alt))
                companion = difference(net(duo, 4, precision=codec)[0],
                                       net(changed, 4, precision=codec)[0])
                values = [*cuts.values(), companion]
                require(all(v["prefix_logit_diffs"] == 0 and v["max_abs_diff"] == 0. for v in values),
                        "Row activation scope")
                row[label] = {"cuts": cuts, "companion": companion}
            # A Q1.15 hard RNE path has zero derivative. The independent
            # active FP32 VJP and exact forward mutation test cover both failure modes.
            target = torch.arange(1, 25).reshape_as(ids)
            row["fixture_impact"] = {
                "global": impact(fixed, a, target),
                "row": impact(fixed, net(ids, 4, precision=CausalPrecision(name)), target),
            }
            out[name] = row
        require(all(v["prefix_logit_diffs"] == 0 for v in out["fp32"].values()), "FP32 suffix")
        require(not torch.cuda.is_initialized(), "CPU fixture initialized CUDA")
        return out


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, allow_nan=False))
