"""Deterministic CPU-only loss, attention, clock, curriculum and learning checks."""
import math
import os
import pathlib
import random
import sys

import torch
import torch.nn.functional as F

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from architecture_v3_2 import (ClusteredCertifiedArchiveV3, STAGE3_CORE_ARMS, build_arm_v3, count_params, delayed_cosine_ent_coef,
                               charged_train_flops_per_seq_v3, expected_profiled_mm_flops_per_seq_v3)
from kg_validator_v3_2 import LEDGER, PRIMARY
from tasks_v3 import (TASKS_V3_NAMES, curriculum_batch, curriculum_task, get_task_generators,
                      sample_lm_window)
from train_and_falsify_stage3_v3_2 import (build_fair_adamw_param_groups, learning_rate, sqrt_token_ce_loss,
                                           wall_fraction, benchmark_decode_static_graph_v3, score_seed)
from test_kg_validator import fixture_run
from vram_monitor import require

RAW = (b"The quick brown fox jumps over the lazy dog. A line of text for causal byte prediction.\n" * 500)


def variance_proof():
    # Independent, unit-variance token scores. The exact expectation is over
    # both independent copy spans. Conditional on lag, m is discrete uniform.
    probs = {}
    for lag in range(32, 225):
        cap = min(lag-4, 256-lag, 85)
        for n in range(10, cap-5):
            probs[n] = probs.get(n, 0.) + 1/(193*(cap-15))
    mean = math.fsum(k*v for k, v in probs.items())
    require(abs(math.fsum(probs.values())-1.) < 1e-13, "Copy span distribution")
    def vm(a, b, power):
        counts = [256]*8 + [8, 8, a, b, 1, 1, 127, 84]
        denom = math.fsum(x**power for x in counts)
        return sum(counts)*math.fsum(x**(2*power-1) for x in counts)/denom**2

    nominal = [vm(mean, mean, p) for p in (0, .5)]
    expected = [math.fsum(px*py*vm(x, y, p) for x, px in probs.items() for y, py in probs.items())
                for p in (0, .5)]
    require([round(v, 2) for v in nominal] == [21.63, 1.33], nominal)
    require(abs(expected[0]-21.803301362493375) < 1e-11 and abs(expected[1]-1.3363324765078066) < 1e-11, expected)
    rng = random.Random(370)
    rows = [sample_lm_window(RAW, rng, 256) for _ in range(8)]
    rows += [fn(rng, 256) for fn in get_task_generators().values()]
    x, y = torch.tensor(rows).transpose(0, 1)
    counts = y.ne(-100).sum(1).double()
    require(counts[:10].tolist() == [256]*8+[8, 8] and counts[-4:].tolist() == [1, 1, 127, 84], counts)
    w = counts.sqrt()/counts.sqrt().sum()
    variance = w.square()/counts
    z = torch.zeros((16, 256, 256), dtype=torch.double, requires_grad=True)
    g, = torch.autograd.grad(sqrt_token_ce_loss(z, y), z)
    energies = g.square().sum((1, 2))
    require(torch.allclose(energies, variance*255/256, rtol=1e-12, atol=0.), "Uniform CE gradient energy")
    require(torch.count_nonzero(g[y == -100]).item() == 0, "Gradient at masked target")
    require(torch.allclose(energies/energies.sum(), torch.full_like(counts, 1/16), atol=1e-15, rtol=0),
            "Each supervised row must contribute 1/16 at uniform logits")
    # Compare arbitrary logits to an independent sum of row means and its VJP.
    rand = torch.randn_like(z, requires_grad=True)
    got = sqrt_token_ce_loss(rand, y)
    ref = sum(weight*F.cross_entropy(row, labels) for weight, row, labels in zip(w, rand, y))
    require(abs(float((got-ref).detach())) < 1e-12, "Incorrect CE normalization")
    require(torch.allclose(torch.autograd.grad(got, rand)[0], torch.autograd.grad(ref, rand)[0],
                           rtol=1e-12, atol=1e-15), "Wrong supervised gradients")
    empty = torch.full_like(y, -100)
    empty_loss = sqrt_token_ce_loss(rand, empty)
    require(empty_loss.item() == 0. and torch.count_nonzero(torch.autograd.grad(empty_loss, rand)[0]) == 0,
            "Empty mask has loss or gradient")
    padded = sqrt_token_ce_loss(torch.cat([rand, rand[:1]]), torch.cat([y, empty[:1]]))
    require(abs((padded-got).item()) < 1e-12, "Empty row changed CE")
    print(f"Variance (v3.1 mix) mean counts {nominal[0]:.6f}->{nominal[1]:.6f}, "
          f"span expectation {expected[0]:.6f}->{expected[1]:.6f}. Uniform-logit energy 6.25% per row.")
    # Model gradients need not have equal energy. Measure each weighted task
    # separately. Do not treat the sum of squared norms as the squared sum.
    torch.manual_seed(370)
    model = build_arm_v3(PRIMARY)
    logits = model(x)[0]
    actual = []
    for i in (0, *range(8, 16)):
        sl = slice(0, 8) if i == 0 else slice(i, i+1)
        part = sqrt_token_ce_loss(logits[sl], y[sl]) * w[sl].sum()
        grads = torch.autograd.grad(part, tuple(model.parameters()), retain_graph=i != 15)
        actual.append(sum(t.double().square().sum().item() for t in grads))
    require(all(math.isfinite(v) and v > 0. for v in actual), actual)
    print("Step-0 parameter energy by task (%) " + " ".join(
        f"{name}={100*e/sum(actual):.4f}" for name, e in zip(("LM", *TASKS_V3_NAMES), actual)))


def clock_and_attention():
    torch.manual_seed(370)
    model = build_arm_v3(PRIMARY)
    a = model.blocks[3].attn
    h2 = slice(2*a.head_dim, 3*a.head_dim)
    require(a.induction_head == 2 and torch.equal(a.k_proj.weight[h2], a.q_proj.weight[h2])
            and a.k_conv2.weight[h2, 0, 0].eq(1).all() and a.k_conv2.weight[h2, 0, 1].eq(-1).all()
            and abs(a.log_temp[2].item() + .45) < 1e-7, "H2 previous-token initialization")
    for steps in (6771, 6710):
        require(model.set_ent_reg_progress(wall_fraction(380*140/steps, 140)) == 0., "Step 380 entropy")
    for elapsed, expected in [(0., 0.), (98., 0.), (119., .0025), (140., .005), (180., .005)]:
        require(abs(model.set_ent_reg_progress(wall_fraction(elapsed, 140))-expected) < 1e-14, "Entropy clock")
    for warm, cap in ((.69, .005), (.70, .00501)):
        try:
            delayed_cosine_ent_coef(.8, warm, cap)
        except RuntimeError:
            continue
        raise RuntimeError("Invalid entropy limits accepted")
    require(learning_rate(0, 0) < learning_rate(63, 0) == .0025 and
            abs(learning_rate(100, 1) - .00025) < 1e-15, "Warmup/cosine")
    bias = a._build_alibi_additive_mask(256, torch.device("cpu"), torch.float32)
    require(torch.equal(bias.bfloat16().float(), bias), "Lossy training mask")
    require(torch.equal(bias[0, 0, :, 1:].isneginf(), torch.ones(256, 256).bool().triu(1))
            and not bias[..., 0].any(), "Null or causal mask")
    a.double().train()
    x = torch.randn(2, 65, 128, dtype=torch.double, requires_grad=True)
    out, ent, _, _ = a(x, compute_entropy=True)
    ref, _, _, probs = a(x, return_attn_probs=True)
    p = probs[:, [0, 1, 3]]
    ref_ent = -(p*p.clamp_min(1e-100).log()).sum(-1).mean()
    eh, = torch.autograd.grad(ent, a.log_temp, retain_graph=True)
    require(eh[2].item() == 0. and all(eh[i].abs().item() > 1e-5 for i in (0, 1, 3)), "H2 exemption")
    require(a.alibi_slopes[2].item() == 0. and abs((ent-ref_ent).item()) < 1e-12, "Entropy reference")
    dy = torch.randn_like(out)
    args = (x, *a.parameters())
    actual = torch.autograd.grad((out*dy).sum()+.005*ent, args)
    gold = torch.autograd.grad((ref*dy).sum()+.005*ref_ent, args)
    fwd = (out-ref).abs().max().item()
    bwd = max((g-r).abs().max().item() for g, r in zip(actual, gold))
    require(fwd < 1e-12 and bwd < 1e-10, (fwd, bwd))
    for dtype in (torch.double, torch.bfloat16):
        a.to(dtype)
        inp = x.detach().to(dtype).requires_grad_()
        alt = inp.detach().clone()
        alt[:, 33:] += 7.
        y = a(inp)[0][:, :33]
        require(torch.equal(y, a(alt)[0][:, :33]), "Future dependence in train SDPA")
        dx, = torch.autograd.grad(y.float().sum(), inp)
        require(dx[:, 33:].abs().max().item() == 0., "Future gradient in SDPA")
    # Exercise the actual padded BF16 mask and AMP casts on CPU. Compare the
    # output and VJP with the explicit non-fused probability oracle.
    a.float()
    inp = torch.randn(2, 256, 128, requires_grad=True)
    with torch.amp.autocast("cpu", dtype=torch.bfloat16):
        sd = a(inp)[0]
        oracle = a(inp, return_attn_probs=True)[0]
        altered = inp.detach().clone()
        altered[:, 129:] *= -2
        require(torch.equal(sd[:, :129], a(altered)[0][:, :129]), "AMP future dependence")
    require(a._train_bias.dtype == torch.bfloat16 and a._train_bias.stride(-2) % 8 == 0, "SDPA alignment")
    dy = torch.randn_like(sd)
    wrt = (inp, a.log_temp, *(p for p in a.parameters() if p is not a.log_temp))
    grads = [torch.autograd.grad((data*dy).sum(), wrt) for data in (sd, oracle)]
    def relative(x, y):
        return ((x-y).float().norm()/y.float().norm().clamp_min(1e-7)).item()
    err = relative(sd, oracle)
    vjp = max(relative(x, y) for x, y in zip(*grads))
    require(err < .02 and vjp < .05, f"BF16 SDPA parity failed {err}/{vjp}")
    # The entropy exemption must leave the output path differentiable.
    require(grads[0][1][2].abs().item() > 0., "H2 lost its output gradient")
    print(f"BF16 CPU AMP SDPA relative forward/VJP {err:.2e}/{vjp:.2e}.")
    print(f"Step 380 entropy=0.0, H2 entropy gradient=0.0, SDPA max FP64 forward/VJP {fwd:.2e}/{bwd:.2e}.")


def curriculum_and_smoke():
    require(sum(curriculum_task(i) == "copy_uniform" for i in range(24000)) == 12000, "Induction quota")
    require(set(curriculum_task(i) for i in range(48)) == {"lm", *TASKS_V3_NAMES}, "Missing task")
    for start, split in ((0, 11), (5568, 15), (8960, 1), (23992, 11), (24000, 3)):
        rng = random.Random(371)
        xa, ya, ca = curriculum_batch(RAW, rng, start, split, 256, "cpu")
        xb, yb, cb = curriculum_batch(RAW, rng, start+split, 16-split, 256, "cpu")
        x, y, count = curriculum_batch(RAW, random.Random(371), start, 16, 256, "cpu")
        require(torch.equal(x, torch.cat((xa, xb))) and torch.equal(y, torch.cat((ya, yb)))
                and ca + cb == count == (8 if start < 23992 else 3), "EqW split drift")
    print("Curriculum 12,000 copy_uniform in first 24,000, then 3/16. Partial batches exact.")
    doc = fixture_run()
    require(score_seed(doc["seeds"]["370"]["arms"], 2.)["status"] == "PASS", "Validator transport")
    for arm in STAGE3_CORE_ARMS:
        torch.manual_seed(370)
        m = build_arm_v3(arm)
        ledger = (count_params(m), *(charged_train_flops_per_seq_v3(arm, 256, e) for e in (False, True)))
        require(ledger == LEDGER[arm], f"Producer/validator ledger mismatch {arm} {ledger}")
        require(expected_profiled_mm_flops_per_seq_v3(arm) ==
                doc["seeds"]["370"]["arms"][arm]["cuda_step0_profiled_mm_flops_per_seq"], "MM profile drift")
        opt = torch.optim.AdamW(build_fair_adamw_param_groups(m), lr=.0025, betas=(.9, .95), foreach=False)
        x, y, _ = curriculum_batch(RAW, random.Random(370), 0, 16, 64, "cpu")
        x, y = x[[0, 1, 8, 9]], y[[0, 1, 8, 9]]
        require(x[:2, 0].eq(242).all() and y[2:].ne(-100).all(), "Smoke batch is missing copy or LM")
        for step in range(9):
            opt.zero_grad(set_to_none=True)
            logits, aux = m(x, targets=y)
            parts = [sqrt_token_ce_loss(logits[sl], y[sl]) for sl in (slice(0, 2), slice(2, 4))]
            if step == 0:
                before = [p.item() for p in parts]
                for part in parts:
                    grad, = torch.autograd.grad(part, m.embed.weight, retain_graph=True)
                    require(torch.isfinite(grad).all().item() and grad.norm().item() > 0., "No gradient")
            if step < 8:
                (sqrt_token_ce_loss(logits, y)+aux).backward()
                torch.nn.utils.clip_grad_norm_(m.parameters(), 1., error_if_nonfinite=True)
                opt.step()
        after = [p.item() for p in parts]
        require(all(a < b for a, b in zip(after, before)), f"Loss did not drop {arm} {before} {after}")
        print(f"{arm} 8-update fixed-batch copy/LM CE {before[0]:.4f}/{before[1]:.4f} -> {after[0]:.4f}/{after[1]:.4f}")
        if arm == "llama":
            match = benchmark_decode_static_graph_v3(arm, m.bfloat16(), RAW, torch.device("cpu"),
                                                     prefill_len=256, decode_steps=128, n_repeats=2)
            require(match["graph_vs_eager_argmax_match"] == 1. and match["graph_repeat_max_diff"] == 0.
                    and match["decode_attn_backend_used"] == "math_fp32_step", match)
            print("Llama BF16 CPU static/eager 128/128, repeat max difference 0.")


def wd_csd_probe():
    # Deliberately separable, nonzero synthetic K/V fixture. This is a
    # certificate regression, never a proxy for the trained pruning rate.
    torch.manual_seed(389)
    centers = F.normalize(torch.randn(4, 128, 32), dim=-1)*math.sqrt(32)
    k = (centers.repeat_interleave(32, dim=1) + .015*torch.randn(4, 4096, 32)).bfloat16()
    v = torch.randn_like(k)
    zero = torch.zeros(4, 32, dtype=k.dtype)
    arc = ClusteredCertifiedArchiveV3(zero, zero, alibi_slopes=(.0625, .015625, 0., 0.),
                                      n_clusters=128, n_iters=4)
    arc.build_prefill_clusters(k, v, chronological=False, hybrid_alibi_chronological=True)
    info = arc.calibrate_wd_csd(centers[:, ::2].bfloat16())
    require(info["invariance_err_fp64"] < 1e-11 and info["metric_mode"] == "wd_csd", info)
    q = (centers[:, -1] * 2.5).bfloat16()
    result = arc.query(q, delta=1e-3, min_keep_clusters=2, query_pos=4096, sparse_backend="ref")
    ratio = arc.last_pruned_tokens / arc.last_total_causal_tokens
    ok, bound = arc.verify_query_certificate(q, result, delta=1e-3, query_pos=4096)
    exact = arc.query(q, delta=0., min_keep_clusters=2, query_pos=4096, sparse_backend="ref")
    require(ok and bound <= 1 and ratio >= .96 and torch.equal(result, exact), (ratio, ok, bound))
    print(f"Synthetic 4K WD-CSD {ratio:.4%} pruned, 0 violations, BF16 output exact.")


def run_proofs():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU only")
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(370)
    variance_proof()
    clock_and_attention()
    wd_csd_probe()
    curriculum_and_smoke()
    require(not torch.cuda.is_initialized(), "CUDA initialized during CPU proofs")
    print("Stage-3 v3.2 CPU proofs PASS")


if __name__ == "__main__":
    run_proofs()
