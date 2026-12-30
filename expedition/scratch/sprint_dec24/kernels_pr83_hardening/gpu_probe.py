"""Record guarded CUDA parity and Gaussian launch timings for pinned runtime copies."""

import argparse
import gc
import importlib.util
import json
from pathlib import Path
import sys

import torch
import triton

ROOT = Path(__file__).resolve().parent
PATHS = {
    "runtime": "lut4_decode/runtime.py",
    "gemma4_lut4": "lut4_decode/gemma4_lut4.py",
}


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def layer(module, q, scales, signs, lut):
    if hasattr(module, "Packed"):
        packed = module.Packed(q.shape[0], q.shape[1] * 2, 17, q.device)
        packed.packed.copy_(q)
        packed.scales.copy_(scales)
        packed.signs.copy_(signs)
        packed.lut.copy_(lut)
        return packed
    return module.PackedLinear(q, scales, signs, lut, torch.bfloat16, True)


def run_case(module):
    gpu = dict(device="cuda")
    codes = torch.arange(16, **gpu)
    perm = (5 * codes + 3) % 16
    gaussian = torch.tensor(module.GAUSSIAN, dtype=torch.float16, **gpu)
    custom = torch.arange(16, dtype=torch.float16, **gpu) / 8 - 0.75
    scale = torch.ones((16, 4), dtype=torch.float16, **gpu)
    signs = torch.ones(256, dtype=torch.int8, **gpu)
    x = torch.zeros((64, 256), dtype=torch.bfloat16, **gpu)
    x[:, 0] = 0.125
    results = {}
    for label, lut in (("gaussian", gaussian), ("custom", custom)):
        expected = lut.to(torch.bfloat16)
        for mode, indices, levels in (
            ("original", codes, lut),
            ("relabel", perm, lut[perm.argsort()]),
        ):
            q = (17 * indices[:, None].expand(16, 128)).to(torch.uint8)
            linear = layer(module, q, scale, signs, levels)
            for m in (1, 2, 3, 4, 8, 16, 64):
                y = linear(x[:m])[0]
                error = (y.float() - expected.float()).abs()
                results.setdefault(label + "_" + mode, {})[m] = [
                    error.max().item(), (error != 0).sum().item()
                ]
    return results


def compare(before, after):
    from triton.testing import do_bench_cudagraph

    results = {}
    generator = torch.Generator(device="cuda").manual_seed(35107)
    for n, k in ((16, 256), (2048, 2048), (4096, 2560)):
        q = torch.randint(256, (n, k // 2), device="cuda", dtype=torch.uint8, generator=generator)
        scales = torch.rand((n, k // 64), device="cuda", dtype=torch.float16, generator=generator)
        signs = torch.randint(2, (k,), device="cuda", dtype=torch.int8, generator=generator) * 2 - 1
        lut = torch.tensor(before.GAUSSIAN, dtype=torch.float16, device="cuda")
        x = torch.randn((64, k), device="cuda", dtype=torch.bfloat16, generator=generator)
        prev = layer(before, q, scales, signs, lut)
        new = layer(after, q, scales, signs, lut)
        errors = {}
        bits = {}
        timings = {}
        for m in (1, 2, 3, 4, 8, 16, 64):
            xt = x[:m]
            y0, y1 = prev(xt), new(xt)
            errors[m] = (y0.float() - y1.float()).abs().max().item()
            bits[m] = torch.equal(y0.view(torch.int16), y1.view(torch.int16))
            if m <= 4:
                def baseline():
                    return prev(xt)

                def patched():
                    return new(xt)

                do_bench_cudagraph(baseline, rep=25)
                do_bench_cudagraph(patched, rep=25)
                timings[m] = [
                    [do_bench_cudagraph(fn, rep=35) * 1000 for fn in pair]
                    for pair in [(baseline, patched), (patched, baseline)] * 2
                ]
        results[f"{n}x{k}"] = dict(max_abs_diff=errors, bits_equal=bits, timed_us=timings)
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("before", "after"))
    args = parser.parse_args()
    print(torch.cuda.get_device_name(0), torch.__version__, triton.__version__)
    results = {}
    for name, path in PATHS.items():
        before = load(ROOT / "baseline" / Path(path).name, "before_" + name)
        if args.mode == "before":
            results[name] = run_case(before)
        else:
            after = load(ROOT / "repo_kernels" / path, "after_" + name)
            results[name] = {"witness": run_case(after), "gaussian": compare(before, after)}
    print(json.dumps(results, indent=2))
    if args.mode == "before":
        return int(any(error for module in results.values()
                       for values in module.values() for error, _ in values.values()))
    return int(any(
        error for module in results.values()
        for values in module["witness"].values() for error, _ in values.values()
    ) or any(
        error for module in results.values() for case in module["gaussian"].values()
        for error in case["max_abs_diff"].values()
    ) or any(
        not same for module in results.values() for case in module["gaussian"].values()
        for same in case["bits_equal"].values()
    ))


if __name__ == "__main__":
    try:
        with torch.inference_mode():
            status = main()
    finally:
        torch.cuda.synchronize()
        gc.collect()
        torch.cuda.empty_cache()
        allocated = torch.cuda.memory_allocated()
        print(f"torch.cuda.memory_allocated()={allocated}")
        if allocated:
            raise SystemExit(2)
    raise SystemExit(status)
