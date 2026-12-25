"""CPU layout checks and guarded RTX 3080 parity/bandwidth on pinned layer-0 tensors."""

import argparse
import gc
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))

import torch
import torch.nn.functional as F
import triton

from nanbeige43_compat_shim import W4A16Linear, load_nanbeige
from run_nanbeige43_rtx3080 import MIB, Nvml, default_snapshot, read_json
from triton_w4a16_gemv import (
    GROUP_SIZE, _decode_tile, _launch_gemm, _launch_gemv, decode_rms_norm, w4a16_linear,
)

ROWS = (1, 4, 16, 128, 512)
PROJECTIONS = (
    "self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj", "self_attn.o_proj",
    "mlp.gate_proj", "mlp.up_proj", "mlp.down_proj",
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_cpu():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "Hide CUDA for the CPU test.")
    torch.set_num_threads(1)
    cfg = load_nanbeige().NanbeigeConfig(**read_json(default_snapshot() / "config.json"))
    require(W4A16Linear.group_size == GROUP_SIZE == 128, "Group metadata differs.")
    with torch.device("meta"):
        layer = load_nanbeige().NanbeigeForCausalLM(cfg).model.layers[0]
    shapes = {name: list(layer.get_submodule(name).weight.shape) for name in PROJECTIONS}
    require(all(k % GROUP_SIZE == 0 for _, k in shapes.values()), "Incomplete checkpoint group.")
    codes = torch.arange(-8, 8, dtype=torch.int8).repeat(2, 8)
    packed = W4A16Linear.pack(codes)
    require(packed.dtype == torch.uint8 and packed.is_contiguous() and packed.shape == (2, 64),
            "Invalid uint8 packed layout.")
    require(packed[0, :8].tolist() == [0x98, 0xBA, 0xDC, 0xFE, 0x10, 0x32, 0x54, 0x76],
            "Packed nibble order differs.")
    require(torch.equal(W4A16Linear.unpack(packed), codes), "Signed nibbles failed round trip.")
    grid = codes.clamp_min(-7).half().repeat(1, 2) / 8
    layer = W4A16Linear.from_weight(grid)
    require(layer.scales.dtype == torch.float16 and layer.scales.shape == (2, 2)
            and layer.scales.is_contiguous() and torch.equal(layer.dequantize(torch.float16), grid),
            "Group scales or dequantization differ.")
    return {"status": "PASS", "projection_shapes": shapes, "group_size": GROUP_SIZE}


def cuda_ms(function, count, graph=False):
    for i in range(3):
        function(i)
    torch.cuda.synchronize()
    if graph:
        capture = torch.cuda.CUDAGraph()
        with torch.cuda.graph(capture):
            for i in range(count):
                function(i)
        run = capture.replay
    else:
        def run():
            for i in range(count):
                function(i)

    start, stop = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
    samples = []
    for _ in range(3 if graph else 1):
        start.record()
        run()
        stop.record()
        stop.synchronize()
        samples.append(start.elapsed_time(stop) / count)
    return sorted(samples)[len(samples) // 2]


def projection_tests(quant, name, tune):
    n, pairs = quant.packed.shape
    k = pairs * 2
    weight = quant.dequantize(torch.float16)
    # Rotate through >= 48 MiB of weights to keep the M=1 bandwidth test outside L2.
    packed_bytes = quant.packed.nbytes + quant.scales.nbytes
    payload_bytes = packed_bytes + (n + k) * 2
    copies = math.ceil(48 * MIB / packed_bytes)
    weights = [(quant.packed, quant.scales)]
    weights.extend((quant.packed.clone(), quant.scales.clone()) for _ in range(copies - 1))
    rows = []
    configs = ((4, 256, 4), (8, 256, 4), (8, 512, 4), (16, 512, 4),
               (4, 1024, 4), (8, 1024, 4), (16, 1024, 4), (4, 2048, 4),
               (8, 256, 8), (4, 512, 4), (4, 512, 8), (8, 512, 8), (8, 128, 4),
               (8, 512, 2), (8, 1024, 2), (4, 256, 2), (4, 512, 2), (16, 256, 4))
    for m in ROWS:
        x = torch.randn(m, k, device=weight.device, dtype=torch.float16) * 0.25
        expected = F.linear(x, weight)
        fp32 = F.linear(x.float(), weight.float())
        actual = quant(x)
        max_abs = (actual - expected).abs().max().item()
        actual_fp32 = torch.empty_like(fp32)
        if m <= 8:
            _launch_gemv(x, quant.packed, quant.scales, None, actual_fp32, *_decode_tile(n, k, m))
        else:
            _launch_gemm(x, quant.packed, quant.scales, None, actual_fp32)
        rel = ((actual_fp32 - fp32).norm() / fp32.norm()).item()

        # A different FP32 reduction order can move a rounding tie by one FP16 ULP.
        # Check that larger, unit-normal inputs still stay within that bound.
        large = quant(x * 4)
        large_expected = F.linear(x * 4, weight)
        ulp = (torch.nextafter(large_expected.abs(), torch.full_like(large_expected, float("inf")))
               - large_expected.abs()).float()
        large_error = (large.float() - large_expected.float()).abs()
        excess = (large_error - ulp).clamp_min(0).max().item()
        require(max_abs < 5e-3 and rel < 1e-3 and excess < 5e-5,
                f"{name} M={m} N={n} K={k} max_abs={max_abs:g} fp32_relative_l2={rel:g} unit_normal_excess_over_ulp={excess:g}")
        fused = cuda_ms(lambda i: w4a16_linear(x, *weights[i % copies]), max(128, copies), graph=True)
        fused_eager = cuda_ms(lambda i: w4a16_linear(x, *weights[i % copies]), 16)
        naive = cuda_ms(lambda _i: quant.forward_reference(x), 5)
        row = dict(M=m, N=n, K=k, max_abs_err=max_abs, fp32_relative_l2=rel,
                   unit_normal_max_abs_err=large_error.max().item(),
                   unit_normal_excess_over_ulp=excess,
                   fused_graph_us=fused * 1000, fused_eager_us=fused_eager * 1000,
                   naive_eager_us=naive * 1000, speedup=naive / fused_eager,
                   logical_gb_s=(packed_bytes + m * (n + k) * 2) / fused / 1e6)
        if m == 1 and tune:
            y = torch.empty_like(expected)
            candidates = []
            for bn, bp, warps in configs:
                ms = cuda_ms(lambda i: _launch_gemv(x, *weights[i % copies], None, y, bn, bp, warps),
                             max(128, copies), graph=True)
                candidates.append({"config": [bn, bp, warps], "logical_gb_s": payload_bytes / ms / 1e6})
            row["tuning"] = sorted(candidates, key=lambda item: -item["logical_gb_s"])
        rows.append(row)
    print(name, json.dumps(rows[0]), flush=True)
    return rows


def check_extra_gpu():
    # Cover incomplete N tile, noncontiguous batched input, bias and both dispatch branches.
    weight = torch.randn(37, 384, dtype=torch.float16, device="cuda") / 32
    bias = torch.randn(37, dtype=torch.float16, device="cuda") / 32
    layer = W4A16Linear.from_weight(weight, bias)
    for m in (1, 4, 8, 9, 16, 17, 49):
        x = torch.randn(2, 384, m, dtype=torch.float16, device="cuda").transpose(1, 2)[0:1]
        delta = (layer(x) - F.linear(x, layer.dequantize(torch.float16), bias)).abs().max().item()
        require(delta < 5e-3, f"Biased, strided GPU input M={m} exceeded the tolerance: {delta:g}.")
    for m in (1, 4, 8):
        x = torch.randn(m, 3072, dtype=torch.float16, device="cuda")
        w = torch.randn(3072, dtype=torch.float16, device="cuda")
        xf = x.float()
        expected = w * (xf * torch.rsqrt(xf.square().mean(-1, keepdim=True) + 1e-5)).half()
        actual = decode_rms_norm(x, w, 1e-5)
        require(torch.allclose(actual, expected, rtol=2e-3, atol=1e-5),
                f"Fused decode RMSNorm exceeded the tolerance at M={m}.")


@torch.inference_mode()
def gpu_worker(tune):
    from safetensors import safe_open

    require(torch.cuda.get_device_capability() == (8, 6) and "RTX 3080" in torch.cuda.get_device_name(),
            "Use the Ampere RTX 3080 for GPU verification.")
    torch.set_num_threads(min(8, len(os.sched_getaffinity(0))))
    torch.manual_seed(43128)
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
    torch.backends.cuda.matmul.fp32_precision = "ieee"
    snapshot = default_snapshot()
    index = read_json(snapshot / "model.safetensors.index.json")["weight_map"]
    results = {}
    for name in PROJECTIONS:
        key = f"model.layers.0.{name}.weight"
        with safe_open(snapshot / index[key], framework="pt", device="cpu") as shard:
            quant = W4A16Linear.from_weight(shard.get_tensor(key)).to("cuda")
        results[name] = projection_tests(quant, name, tune)
        del quant
    check_extra_gpu()
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    allocated, reserved = torch.cuda.memory_allocated(), torch.cuda.memory_reserved()
    require(allocated == reserved == 0, f"GPU teardown left {allocated} allocated / {reserved} reserved bytes.")
    under_target = [name for name, rows in results.items() if rows[0]["logical_gb_s"] < 140]
    return {
        "status": "TUNE" if under_target else "PASS",
        "gpu": torch.cuda.get_device_name(), "torch": str(torch.__version__), "triton": triton.__version__,
        "bandwidth_method": "logical packed weights + scales + activations + output per CUDA-graph time",
        "weight_working_set_min_mib": 48,
        "speedup_method": "eager CUDA-event time against chunked PyTorch unpack plus F.linear",
        "parity_activation_stddev": 0.25,
        "projection_results": results, "m1_below_140_gb_s": under_target,
        "torch_teardown_allocated_bytes": allocated, "torch_teardown_reserved_bytes": reserved,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gpu", action="store_true")
    parser.add_argument("--tune", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not args.gpu:
        print(json.dumps(check_cpu()))
        return 0
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Use host_resource_guard.py.")
    if args.worker:
        args.worker.write_text(json.dumps(gpu_worker(args.tune), allow_nan=False))
        return 0

    from tempfile import TemporaryDirectory

    with Nvml() as nvml, TemporaryDirectory(prefix="nanbeige43_triton_test_") as temp:
        nvml.device(index=int(os.environ["CUDA_VISIBLE_DEVICES"]))
        baseline = nvml.memory().used
        path = Path(temp) / "results.json"
        command = [sys.executable, "-I", "-B", __file__, "--gpu", "--worker", str(path)]
        if args.tune:
            command.append("--tune")
        subprocess.run(command, check=True)
        results = read_json(path)
        deadline = time.monotonic() + 10
        while nvml.memory().used - baseline >= 50 * MIB and time.monotonic() < deadline:
            time.sleep(.1)
        delta = max(0, nvml.memory().used - baseline)
        require(delta < 50 * MIB, f"NVML teardown was {delta / MIB:.2f} MiB above baseline.")
    results["nvml_teardown_delta_bytes"] = delta
    if args.output:
        args.output.write_text(json.dumps(results, indent=2, allow_nan=False) + "\n")
    print(json.dumps({key: value for key, value in results.items() if key != "projection_results"}))
    return int(results["status"] != "PASS")


if __name__ == "__main__":
    raise SystemExit(main())
