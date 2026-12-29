"""Calibrate one row multiplier per physical layer and channel. No checkpoint IO."""

from contextlib import ExitStack
import torch


def require(ok, message):
    if not ok:
        raise ValueError(message)


def projection(layer):
    name = dict(linear_attention="out_proj", full_attention="o_proj", mlp="down_proj")
    return getattr(layer.mixer, name[layer.layer_type])


def folded(scale, gain):
    require(scale.ndim == 2 and gain.shape == scale.shape[:1], "wrong gain axis")
    require(scale.dtype == torch.float16, "scale storage")
    out = (scale.float() * gain.float()[:, None]).half()
    require(torch.isfinite(out).all().item(), "scale overflow")
    return out


def install(layer, base, gain=None):
    s = projection(layer).parts[1]
    require(s.is_cuda and s.data_ptr() != base.data_ptr(), "never write to input")
    s.copy_(base if gain is None else folded(base, gain))


def estimate(x, target, bias=False):
    """Window jackknife and empirical Wiener factor. x and target are [B,T,D]."""
    n, length, width = x.shape
    require(n >= 3 and x.shape == target.shape, "window pairs")
    x = x.double()
    e = target.double() - x
    # Fit the increment over identity. Centring is only for the bias ablation.
    stats = torch.stack([x.sum(1), e.sum(1), (x * x).sum(1), (x * e).sum(1)])
    total = stats.sum(1, keepdim=True)

    def solve(values, count):
        sx, se, xx, xe = values.unbind()
        if bias:
            xx, xe = xx - sx * sx / count, xe - sx * se / count
        return torch.where(xx > 1e-18, xe / xx.clamp_min(1e-18), 0.0), xx

    delta, energy = solve(total, n * length)
    delta = delta[0]
    loo, _ = solve(total - stats, (n - 1) * length)
    noise = (loo - loo.mean(0)).square().sum(0) * ((n - 1) / n)
    # Pool similar regression energies to avoid sharing the weak channels'
    # prior variance with well-excited channels.
    order = energy[0].argsort(stable=True)
    prior = torch.empty_like(delta)
    for idx in order.chunk(min(16, max(1, width // 192))):
        prior[idx] = (delta[idx].square() - noise[idx]).mean().clamp_min(0)
    weight = prior / (prior + noise).clamp_min(1e-30)
    change = weight * delta
    offset = (
        ((total[1, 0] - change * total[0, 0]) / (n * length)).float() if bias else None
    )
    return (1 + delta).float(), (1 + change).float(), offset, weight


def permute(gains):
    rng = torch.Generator(device="cpu").manual_seed(13005)
    result = []
    for gain in gains:
        idx = torch.randperm(gain.numel(), generator=rng)
        p = gain[idx.to(gain.device)]
        require(torch.equal(p.sort().values, gain.sort().values), "null multiset")
        result.append(p)
    return result


def trace_teacher(model, ids):
    inputs, outputs = {}, []

    def capture(layer, args, out):
        i = layer.layer_idx
        if i not in inputs:
            inputs[i] = args[0].cpu()
        outputs.append((i, out.cpu()))

    with ExitStack() as stack:
        for layer in model.layers:
            stack.enter_context(layer.register_forward_hook(capture))
        model(input_ids=ids, num_loops=4)
    require(len(inputs) == 52 and len(outputs) == 124, "teacher trace")
    return inputs, outputs


def spectrum(q, t):
    q, t = q.double().flatten(0, 1), t.double().flatten(0, 1)
    e = q - t
    err = e.square().sum()
    qq, tt, qt = q.square().sum(0), t.square().sum(0), (q * t).sum(0)
    cos = qt / (qq * tt).sqrt().clamp_min(1e-30)
    attenuation = qt / tt.clamp_min(1e-30)
    summary = dict(
        rmse=(err / q.numel()).sqrt().item(),
        relative_rmse=(err / tt.sum().clamp_min(1e-30)).sqrt().item(),
        dark_fraction=(e.mean(0).square().sum() * len(q) / err.clamp_min(1e-30)).item(),
        cosine_mean=cos.mean().item(),
        attenuation_mean=attenuation.mean().item(),
        cosine_p05=cos.quantile(0.05).item(),
    )
    return summary, cos, attenuation


def bias_hook(b):
    def add(layer, args, out):
        return (out.float() + b).to(out.dtype)

    return add


def branch(layer, x, kw):
    """Evaluate the gated residual update before the BF16 skip addition."""
    h = layer.norm(x)
    cond = kw.get("cond")
    if cond is None:
        return layer.mixer(h)
    h, g = layer.loop_conditioning.modulate(h, cond)
    return (
        layer.mixer(h, loop_idx=kw.get("loop_idx", 0), num_loops=kw.get("num_loops", 1))
        * g
    )


def describe(a, w):
    return dict(
        rms_change=(a - 1).square().mean().sqrt().item(),
        min=a.min().item(),
        max=a.max().item(),
        mean_wiener=w.mean().item(),
    )


def calibrate(model, ids, trace, base):
    inputs, outputs = trace
    layers = model.layers
    plans = {name: [] for name in ("ols", "wiener", "cascade", "bias")}
    offsets = []
    audit = dict(layers=[], trajectory=[])
    # Reuse the actual model for all loop seams, state updates and skips.
    for mode in ("raw", "cascade", "bias"):
        for layer, s in zip(layers, base, strict=True):
            install(layer, s)
        visited = set()
        step = 0

        def before(layer, args, kw):
            i = layer.layer_idx
            j, target = outputs[step]
            require(i == j, "unrolled order")
            if i in visited:
                return
            require(i == len(visited), "physical order")
            visited.add(i)
            target = target.cuda().float()
            if mode == "raw":
                x = inputs[i].cuda()
                q = branch(layer, x, kw)
                y = target - x.float()
                ols, gain, _, w = estimate(q, y)
                plans["ols"].append(ols)
                plans["wiener"].append(gain)
                stats, cos, attenuation = spectrum(q, y)
                stats.update(
                    cosine=cos.float().tolist(),
                    attenuation=attenuation.float().tolist(),
                )
                audit["layers"].append(
                    dict(
                        layer=i + 1,
                        type=layer.layer_type,
                        local=stats,
                        teacher=describe(gain, w),
                        ols_rms=(ols - 1).square().mean().sqrt().item(),
                    )
                )
            else:
                x = args[0]
                q = branch(layer, x, kw)
                _, gain, b, w = estimate(q, target - x.float(), mode == "bias")
                plans[mode].append(gain)
                audit["layers"][i][mode] = describe(gain, w)
                install(layer, base[i], gain)
                if b is not None:
                    offsets.append(b)

        def after(layer, args, out):
            nonlocal step
            if mode == "raw":
                audit["trajectory"].append(
                    dict(visit=step + 1, layer=layer.layer_idx + 1)
                )
            row = audit["trajectory"][step]
            row[mode] = spectrum(out, outputs[step][1].cuda())[0]
            if step:
                row[mode]["rmse_step_ratio"] = row[mode]["rmse"] / max(
                    1e-30, audit["trajectory"][step - 1][mode]["rmse"]
                )
            step += 1

        with ExitStack() as stack:
            for layer in layers:
                stack.enter_context(
                    layer.register_forward_pre_hook(before, with_kwargs=True)
                )
                # Bias has to run before the trajectory is measured. Register it
                # here with a lookup so the pre-hook can populate its value.
                if mode == "bias":

                    def add(layer, args, out):
                        return (out.float() + offsets[layer.layer_idx]).to(out.dtype)

                    stack.enter_context(layer.register_forward_hook(add))
                stack.enter_context(layer.register_forward_hook(after))
            model(input_ids=ids, num_loops=4)
        require(step == 124 and len(visited) == 52, "missing layer")
        print("calibrated", mode, audit["trajectory"][-1][mode], flush=True)
    plans["null"] = permute(plans["cascade"])
    return plans, offsets, audit
