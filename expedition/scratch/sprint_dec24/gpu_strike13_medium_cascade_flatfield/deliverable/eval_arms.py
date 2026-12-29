"""One guarded, offline Strike 13 run. Use run.sh for guard and teardown."""

import os
import sys
import time
import signal
import hashlib
import gzip
import csv
import subprocess
from pathlib import Path
from contextlib import ExitStack

HERE = Path(__file__).resolve().parent
PRIOR = (
    HERE.parents[1] / "gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable"
)
sys.path[:0] = [str(HERE), str(PRIOR / "src")]

import torch
import torch.nn.functional as F
from models import Source, read
from textdata import free, measure, tokens
from data import save, check
from telemetry import Sample, Sampler
from meter import integrate, aggregate
from launch import release
from lens import project, extract, predict
import turbo
from calibrate_cascade import calibrate, trace_teacher, install, projection, bias_hook
from gates import CANDIDATES, best, gates

SPLITS = ("eval_in", "eval_ood")


def inputs(src, report):
    prior = read(PRIOR / "results/lens.json")
    data = {
        k: tokens(src.base.root, report, part, offset, 8, 256)
        for k, part, offset in (
            ("cal_split", "train", 32768),
            ("eval_in", "test", 180224),
            ("eval_ood", "math", 0),
        )
    }
    check(
        report["sources"] == prior["sources"] and src.revision == prior["revision"],
        "split drift",
    )
    check(
        len({row.numpy().tobytes() for y in data.values() for row in y}) == 24,
        "repeated window",
    )
    return data


def ids(y):
    return F.pad(y[:, :-1], (1, 0), value=1).cuda()


def diagonal(x, t):
    # Match Strike 12 lens.mse on the CPU, without its unrelated low-rank fits.
    x = x.double()
    e = t.double() - x
    mx, me = x.mean(0), e.mean(0)
    xc, ec = x - mx, e - me
    delta = (xc * ec).sum(0) / xc.square().sum(0).clamp_min(1.0e-12)
    return tuple(z.cuda().float() for z in (me - mx * delta, delta + 1))


def explicit_hook(g):
    def scale(mod, args, out):
        return (out.float() * g).to(out.dtype)

    return scale


def configure(model, base, gains=None):
    changed = 0
    extra = 0
    for i, layer in enumerate(model.model.layers):
        install(layer, base[i], None if gains is None else gains[i])
        scales = projection(layer).parts[1]
        extra += scales.nbytes - base[i].nbytes
        changed += (scales != base[i]).sum().item()
    return dict(changed_scales=changed, extra_weight_bytes=extra, max_logit_diff={})


def compare(a, b, w):
    diffs = []
    for x, y in zip(a.split(32), b.split(32), strict=True):
        diffs.append(
            (project(x.cuda(), w).float() - project(y.cuda(), w).float()).abs().amax()
        )
    return torch.stack(diffs).max().item()


def quality(src, data, report, out):
    test = {k: data[k] for k in SPLITS}
    cal = ids(data["cal_split"])
    teacher, _ = src.load("bf16")
    trace = trace_teacher(teacher.model, cal)
    tcal, _ = extract(teacher, {"cal": data["cal_split"]}, False)
    _, refs = extract(teacher, test, True)
    del teacher, cal
    free()
    release()
    model, layout = src.load("v4", True)
    report["layout"] = layout
    base = [projection(layer).parts[1].clone() for layer in model.model.layers]
    report["scale_count"] = sum(s.numel() for s in base)
    plans, offsets, audit = calibrate(model.model, ids(data["cal_split"]), trace, base)
    del trace
    save(out / "layer_spectrum.json", audit)
    configure(model, base)
    head = model.lm_head
    q, s, d, lut = head.parts
    w = torch.cat(
        [
            head.expand(i, j, d, lut, torch.bfloat16)
            for i, j in zip(q.split(8192), s.split(8192), strict=True)
        ]
    )
    hidden, _ = extract(model, data, False)
    check(
        torch.equal(
            project(hidden["cal_split"][:128].cuda(), w),
            head(hidden["cal_split"][:128].cuda()),
        ),
        "head parity",
    )
    diag = diagonal(hidden["cal_split"], tcal["cal"])
    quality = report["quality"] = {k: {} for k in SPLITS}
    folds = report["folds"] = {}
    for key in ("raw", "diag_affine", *CANDIDATES, "bias", "null"):
        if key in plans:
            folds[key] = configure(model, base, plans[key])
            with ExitStack() as stack:
                if key == "bias":
                    for layer, b in zip(model.model.layers, offsets, strict=True):
                        stack.enter_context(layer.register_forward_hook(bias_hook(b)))
                    folds[key]["extra_weight_bytes"] += sum(b.nbytes for b in offsets)
                hidden, _ = extract(model, test, False)
        for split in SPLITS:
            pred = predict(hidden[split], diag if key == "diag_affine" else (), w)
            metric = measure(pred, refs[split], data[split], 1.0)
            # At unit temperature the auxiliary cross entropy is redundant.
            quality[split][key] = dict(
                ppl=metric["ppl"],
                kl=metric["kl"],
                top1_pct=metric["top1"],
                nll=metric["nll"],
                windows=[[r[0], r[2], r[3]] for r in metric["windows"]],
            )
            print(key, split, metric["ppl"], metric["kl"], metric["top1"], flush=True)
            del pred
        if key in CANDIDATES:
            configure(model, base)
            with ExitStack() as stack:
                for layer, g in zip(model.model.layers, plans[key], strict=True):
                    stack.enter_context(
                        projection(layer).register_forward_hook(explicit_hook(g))
                    )
                runtime, _ = extract(model, test, False)
            folds[key]["max_logit_diff"] = {
                split: compare(hidden[split], runtime[split], w) for split in SPLITS
            }
            print(key, folds[key], flush=True)
    prior = read(PRIOR / "results/lens.json")["quality"]
    report["strike12_max_delta"] = {
        metric: max(
            abs(quality[k][a][metric] - prior[k][b][old])
            for k in SPLITS
            for a, b in (("raw", "raw_v4_turbo"), ("diag_affine", "diag_affine"))
        )
        for metric, old in (("kl", "kl"), ("ppl", "ppl"), ("top1_pct", "top1"))
    }
    return [g.cpu() for g in plans[best(quality)]]


def trial(src, sampler, prompt, name, rep, gains):
    model, _ = src.load("v4", True)
    if gains is not None:
        for layer, g in zip(model.model.layers, gains, strict=True):
            install(layer, projection(layer).parts[1].clone(), g.cuda())

    def prefill():
        return model(
            input_ids=prompt,
            use_cache=True,
            num_loops=4,
            kv_cache_mode="per_loop",
            logits_to_keep=1,
        )

    warm, pre = prefill(), prefill()
    turbo.install(model)
    model(
        input_ids=warm.logits[0, -1].argmax().view(1, 1),
        past_key_values=warm.past_key_values,
        use_cache=True,
        num_loops=4,
        kv_cache_mode="per_loop",
        logits_to_keep=1,
    )
    del warm
    model.model.precompute_loop_conditioning(4)
    scores = []
    with model.lm_head.register_forward_hook(
        lambda mod, args, out: scores.append(out.clone())
    ):
        runner = src.rt.GraphDecode(
            model, pre.logits[0, -1].argmax().view(1, 1), pre.past_key_values, 72
        )
    check(len(scores) == 1, "capture")
    z = scores[0].flatten()
    buf = z.new_empty(64, z.numel())
    for _ in range(8):
        runner.step()
    start, end = (torch.cuda.Event(enable_timing=True) for _ in range(2))
    generated = []
    torch.cuda.synchronize()
    a = time.monotonic()
    start.record()
    for dest in buf.unbind():
        generated.append(runner.step())
        dest.copy_(z)
    end.record()
    end.synchronize()
    b = time.monotonic()
    ms = start.elapsed_time(end)
    sampler.through(b)
    result = integrate(sampler.samples, a, b, 64)
    sequence = torch.cat(generated).flatten()
    check(torch.equal(sequence, buf.argmax(1)), "decode mismatch")
    result.update(
        arm=name,
        rep=rep,
        event_ms=ms,
        event_tps=64000 / ms,
        tokens_sha256=hashlib.sha256(sequence.cpu().numpy().tobytes()).hexdigest(),
    )
    print("timed", rep, name, result["event_tps"], flush=True)
    return result


@torch.no_grad()
def run(out, sampler):
    src = Source("hybrid")
    report = dict(
        revision=src.revision,
        checkpoint=src.root.name,
        weights_saved=0,
        teacher=str(src.base.root.relative_to(Path(os.environ["HF_HUB_CACHE"]))),
        inputs=read(PRIOR / "results/inputs.json"),
    )
    data = inputs(src, report)
    gains = quality(src, data, report, out)
    release()
    chosen = best(report["quality"])
    timing = []
    for rep in range(4):
        order = ("raw", chosen) if rep % 2 == 0 else (chosen, "raw")
        for arm in order:
            prompt = F.pad(data["eval_in"][rep : rep + 1, :32], (1, 0), value=1).cuda()
            timing.append(
                trial(src, sampler, prompt, arm, rep, None if arm == "raw" else gains)
            )
            del prompt
            free()
    report.update(gates(report["quality"], report["folds"], timing))
    return report, timing


def main():
    check(
        os.environ["HF_HUB_OFFLINE"] == "1"
        and os.environ["CUDA_VISIBLE_DEVICES"] == "0",
        "environment",
    )
    out = Path(sys.argv[1])
    uuid = subprocess.check_output(
        ["nvidia-smi", "--id=0", "--query-gpu=uuid", "--format=csv,noheader"], text=True
    ).strip()
    signal.alarm(885)
    start = time.monotonic()
    torch.cuda.set_device(0)
    torch.cuda.init()
    props = torch.cuda.get_device_properties(0)
    check((props.major, props.minor) == (8, 6) and "3080" in props.name, props.name)
    torch.cuda.set_per_process_memory_fraction(6400 * 2**20 / props.total_memory)
    torch.cuda.reset_peak_memory_stats()
    torch.set_float32_matmul_precision("highest")
    torch.manual_seed(20261226)
    with Sampler(uuid) as sampler:
        a = time.monotonic()
        report, timing = run(out, sampler)
        peak = torch.cuda.max_memory_allocated() / 2**20
        cleanup = release()
        b = time.monotonic()
        sampler.through(b)
    wall = time.monotonic() - start
    board = max(r.memory_mib for r in sampler.samples)
    check(board < 7680 and peak < 7680 and wall < 900, "resource limit")
    with gzip.open(out / "samples.csv.gz", "wt") as f:
        writer = csv.writer(f)
        writer.writerow(Sample._fields)
        writer.writerows(sampler.samples)
    full = integrate(sampler.samples, a, b, 1)
    nvml = dict(
        board=props.name,
        torch=str(torch.__version__),
        cuda=torch.version.cuda,
        cuda_wall_seconds=wall,
        cleanup_bytes=cleanup,
        nvml_peak_mib=board,
        pytorch_peak_mib=peak,
        monitor_samples=len(sampler.samples),
        timed=timing,
        decode=aggregate(timing),
        by_arm={
            arm: aggregate([w for w in timing if w["arm"] == arm])
            for arm in ("raw", report["best"])
        },
        session={
            k: full[k]
            for k in ("start", "end", "energy_wh_run", "nvml_avg_power_w", "max_gap_ms")
        },
    )
    save(out / "nvml.json", nvml)
    save(out / "summary.json", report)
    print(report["verdict"], report["gates"], "peak", board, "wall", wall, flush=True)


if __name__ == "__main__":
    main()
