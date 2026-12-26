"""Run with CUDA_VISIBLE_DEVICES='' under each registered interpreter mode."""
import ast
import hashlib
import json
import os
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import torch

import crystalspinor_model_v2b as base
from crystalspinor_l6_split import CrystalSpinorL6, track_e
import run_stage2b_rtx3080 as stage
from run_stage2b_rtx3080 import require
from test_stage1c_endpoints import cases
from test_stage2_cpu import parity
from test_stage2b_cpu import store_probe


def lambda_init(device):
    cal = stage.corpus(False)[1]
    results = {}
    for seed in stage.SEEDS:
        torch.random.default_generator.manual_seed(seed)
        net = CrystalSpinorL6().to(device).eval()
        ids = stage.probe_ids("T1", seed, cal, device, True)
        value = stage.recovery(net, ids, {})
        require(value is not None and value < -.25, f"step-0 lambda {value} at {seed}")
        results[str(seed)] = value
    return results


def isolation(net):
    x = net.embed(torch.arange(40).reshape(2, 20))
    linear, boundary = base.direct_linear, base.identity_boundary
    results = []
    for block in net.blocks:
        require((block.ewald_beta.bias == -2.).all() and (block.mix_gate == 0).all(), "bias/gate")
        require(torch.equal(block.ewald_k_conv.weight[:, 0], torch.tensor([1., 0.]).expand(96, 2))
                and torch.equal(block.ewald_qv_conv.weight[:, 0], torch.tensor([0., 1.]).expand(96, 2)),
                "initial key/qv taps")
        state = block.initial(2)._replace(history=x[:, :3], bank=torch.randn(2, 2, 48, 32)*.05)
        token = x[:, 3:4]
        def step():
            trace = {}
            bank_inputs, mix = block.bank_inputs, block.mix
            def capture_inputs(*args):
                k, q, v, g = bank_inputs(*args)
                trace.update(key=k, query=q, value=v, beta=g)
                return k, q, v, g
            def capture_read(spins, linear, boundary, read):
                trace["read"] = read
                return mix(spins, linear, boundary, read)
            with patch.object(block, "bank_inputs", capture_inputs), patch.object(block, "mix", capture_read):
                out, carry = block.event(token, token, state, 4, None, 1., False, False)
            trace.update(bank=carry.bank, output_a=out[..., :96])
            return trace, out[..., 96:]
        first, clock = step()
        for name, layer, source in (("key", block.ewald_k, x[:, 2:3, :96]),
                                    ("query", block.ewald_q, token[..., :96])):
            expected = base.project_unit_sphere(layer(source).reshape_as(first[name]))
            require(torch.equal(first[name], expected), f"wrong {name} offset")
        require(first["read"].abs().max() > 0, "empty read")
        params = tuple(block.gamma_proj.parameters())
        for name in ("key", "query", "read"):
            grad = torch.autograd.grad(first[name].sum(), params, allow_unused=True, retain_graph=True)
            require(all(g is None for g in grad), f"{name} connected to gamma_B")
        require(all(g.norm() > 0 for g in torch.autograd.grad(clock.sum(), params, retain_graph=True)),
                "chiral path inactive")
        direct = torch.autograd.grad(first["output_a"].sum(), block.ewald_res_proj.weight)[0]
        require(direct.isfinite().all() and direct.norm() > 0, "dead direct residual")
        with torch.no_grad():
            raw = block.gamma_proj(token[..., 96:])
            ga, gb = block.gamma(token[..., 96:], linear).chunk(2, -1)
            require(not ga.any() and torch.equal(gb, 2*torch.tanh(raw/2)) and gb.abs().max() <= 2, "gamma")
            saved = block.gamma_proj.bias.clone()
            block.gamma_proj.bias.add_(1.)
            second, changed = step()
            block.gamma_proj.bias.copy_(saved)
            delta = {k:(v-second[k]).abs().max().item() for k,v in first.items()}
            effect = (clock-changed).abs().max().item()
            require(max(delta.values()) == 0. and effect > 0., "single-step isolation")
            without, _ = block.event(token, token, state, 4, None, 1., True, False)
            require(torch.equal(without[..., 96:], clock), "Ewald affected clock")
            results.append(dict(max_changes=delta, clock_change=effect, d_read_d_gamma_B=0.,
                                autograd_disconnected=True, direct_gradient_norm=direct.norm().item()))
    with torch.no_grad():
        def iterate():
            y = x
            for _ in range(4):
                y = net.refine(y, x)
            return y
        full = iterate()
        saved = [b.gamma_proj.bias.clone() for b in net.blocks]
        for b in net.blocks:
            b.gamma_proj.bias.add_(1.)
        perturbed = iterate()
        for b, bias in zip(net.blocks, saved):
            b.gamma_proj.bias.copy_(bias)
        require(torch.equal(full[..., :96], perturbed[..., :96]) and
                not torch.equal(full[..., 96:], perturbed[..., 96:]), "multi-loop isolation")
    return results


def cpu():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and sys.flags.isolated and
            sys.dont_write_bytecode, "CPU-only isolated mode required")
    torch.set_num_threads(2)
    sources = {}
    for name in ("crystalspinor_l6_split.py", "test_l6_split_cpu.py", "run_l6_split_rtx3080.py"):
        path = HERE / name
        require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))), name)
        sources[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    reference = json.loads((HERE/"STAGE2B_VERDICT.json").read_text())
    require(stage.corpus(False)[3] == reference["dataset"], "corpus changed")
    counts = base.arm_counts()
    require(counts == reference["parameters"], "reference parameter mismatch")
    torch.random.default_generator.manual_seed(101)
    net = CrystalSpinorL6()
    counts["L6"] = sum(p.numel() for p in net.parameters() if p.requires_grad)
    require(all(abs(counts["L6"]/counts[k]-1) <= .05 for k in ("L1","L3","L4")), "parameter parity")
    checks = isolation(net)
    margins = store_probe(net)
    require(base.RADIUS == 1-2**-14 and base.Q411 == 2**-11 and base.Q214 == 2**-14, "store formats")
    x = cases("cpu")[:, None]
    q, scale = base.pow2_q115(x, -1)
    require((x >= -scale).all() and (x <= scale*(1-base.LSB)).all() and
            ((x-q).abs() <= scale*base.LSB/2).all(), "pow2 endpoints")
    require(base.exit_stats(net)["condition_number"] == 1., "outer exit")
    with torch.no_grad():
        for block in net.blocks:
            block.clock_exit.omega.normal_()
            rot = block.clock_exit.rotation_matrix()
            require(torch.allclose(rot.mT@rot, torch.eye(3), atol=1e-6) and
                    (torch.linalg.det(rot)-1).abs().max() < 1e-6, "SO(3) clock")
            for conv in (block.local, block.ewald_k_conv, block.ewald_qv_conv):
                conv.weight.uniform_(-10, 10)
                require(block.taps(conv).abs().sum(-1).max() <= 1., "convolution clamp")
    device = torch.device("cpu")
    errors = parity(device)
    track = track_e(device)
    initial = lambda_init(device)
    require(not torch.cuda.is_initialized(), "unexpected CUDA initialization")
    result = dict(invariants="PASS", sources=sources, counts=counts, isolation=checks,
                  lambda_init=initial, margins=margins, track_e=track, bare_asserts=0,
                  cuda_initialized=False, scan_checks=len(errors), scan_max_error=max(errors.values()))
    print(json.dumps(result, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    cpu()
