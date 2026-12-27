"""Guarded, read-only parity gate on real packed projections."""
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from quantize_nanbeige43_v2 import ROOT, gpu_setup, cleanup
import nanbeige_spheremap as sp
import torch
from torch.nn import functional as F


def check_edges():
    # Non-contiguous activations, bias, zero groups, tail masking, both IH-4
    # rotation settings and the prefill fallback. Use a separate generator.
    rng = torch.Generator(device="cuda").manual_seed(41)
    n, k = 19, 192
    for kind, rotate in [(2, True), (2, False), (8, False)]:
        spec = sp.PackedSpec("test", (n, k), kind, rotate, ())
        if kind == 2:
            data, aux = torch.randint(256, (2, n, k//4), device="cuda", generator=rng,
                                      dtype=torch.uint8)
        else:
            data = torch.randint(-127, 128, (n, k), device="cuda", generator=rng, dtype=torch.int8)
            aux = None
        scales = torch.full((n, k//64), .01, device="cuda", dtype=torch.float16)
        scales[:, 1] = 0
        bias = torch.nn.Parameter(torch.linspace(-1, 1, n, device="cuda"), requires_grad=False)
        layer = sp.PackedLinear(spec, data, scales, aux, torch.float32, bias)
        weight = sp.torch_decode(data, scales, aux, kind, rotate, torch.float32)
        for m in (1, 4, 5):
            x = torch.randn(m, k * 2, device="cuda", generator=rng)[:, ::2]
            torch.testing.assert_close(layer(x), F.linear(x, weight, bias), atol=1e-4, rtol=0)


def oracle_weights(layer, weight):
    # Recover the exact signed integer Walsh sums before applying the codec
    # scale in FP64. Unit-scale decoding avoids division by tiny/zero scales.
    if layer.kind == 8:
        # The INT8 format explicitly rounds through FP16 then activation dtype.
        return weight
    unit = torch.ones_like(layer.scales)
    y = sp.decode_block(layer.data, unit, layer.aux, 2, layer.rotate, torch.float32)
    factor = 0.0065 if layer.rotate else 0.052
    codes = (y / factor).round()
    sp.require(torch.equal(codes * factor, y), "nonintegral reconstructed codes")
    return (codes.view(*unit.shape, 64).double()
            * layer.scales.double().clamp_min(0).unsqueeze(-1) * factor).view_as(y)


def check_ulp(x, actual, ref, weights):
    # ULP at each unrounded oracle value, including powers of two,
    # subnormals and zero. BF16 has 7 explicit fraction bits.
    oracle = torch.cat([F.linear(x.double(), w.double()) for w in weights.split(8192)], -1)
    sp.require(torch.isfinite(oracle).all().item(), "nonfinite FP64 oracle")
    _, exponent = torch.frexp(oracle.abs())
    exp = torch.where(oracle == 0, -133, (exponent - 8).clamp_min(-133))
    ulp = torch.ldexp(torch.ones_like(oracle), exp)
    error = (actual.double() - oracle).abs() / ulp
    token, row = divmod(error.argmax().item(), actual.shape[-1])
    pos = (0, token, row)
    return dict(max_oracle_ulp=error.max().item(), over_one_ulp=(error > 1).sum().item(),
                outputs=error.numel(), worst_coordinate=dict(token=token, row=row,
                    oracle=oracle[pos].item(), ulp=ulp[pos].item(),
                    reference=ref[pos].item(), fused=actual[pos].item()))


@torch.inference_mode()
def run():
    torch.manual_seed(20261226)
    torch.use_deterministic_algorithms(True)
    eye = torch.eye(64, device="cuda")
    h = torch.empty_like(eye)
    sp.cuda_kernels()[1][(64,)](eye, h, num_warps=1)
    sp.require(torch.equal(h, sp.finish_rotation(eye, True, torch.float32))
               and torch.equal(h.T, h) and torch.equal(h @ h, eye), "H64 convention")
    check_edges()
    tier = sp.TIERS[1]
    results = []
    with sp.safe_open(ROOT/tier/"model.safetensors", framework="pt", device="cpu") as ck:
        sp.inventory(tier, ck)
        for spec in sp.layout(tier):
            if spec.kind == 16 or spec.name == "model.embed_tokens":
                continue
            data, scales, *fine = [ck.get_tensor(k).cuda() for k in spec.keys]
            layer = sp.PackedLinear(spec, data, scales, fine[0] if fine else None, torch.bfloat16)
            n, k = spec.shape
            for dtype in (torch.float32, torch.bfloat16):
                weight = layer.decode_rows(0, n, dtype)
                bf = dtype == torch.bfloat16
                oracle = oracle_weights(layer, weight) if bf else None
                for m in (1, 2, 3, 4):
                    x = torch.randn(1, m, k, device="cuda").to(dtype)
                    ref = F.linear(x, weight, layer.bias)
                    actual = layer(x)
                    sp.require(actual.shape == ref.shape and actual.dtype == dtype, spec.name)
                    err = (actual.double()-ref.double()).abs().max().item()
                    cos = F.cosine_similarity(actual.double(), ref.double(), dim=-1).min().item()
                    results.append(dict(name=spec.name, shape=spec.shape, kind=spec.kind, rotate=spec.rotate,
                                        dtype=str(dtype), m=m, max_abs=err, min_cos=cos,
                                        passed=err < 1e-4 and cos > 0.999999))
                    if bf:
                        metrics = check_ulp(x, actual, ref, oracle)
                        results[-1].update(**metrics, passed=metrics["max_oracle_ulp"] <= 1 and cos > 0.99999)
                    if spec.kind == 8:
                        # The original runtime tiles the vocabulary, which can
                        # change the cuBLAS reduction. Require both references.
                        tiled = torch.cat([F.linear(x, tile) for tile in weight.split(8192)], -1)
                        err_tile = (actual.double() - tiled.double()).abs().max().item()
                        cos_tile = F.cosine_similarity(actual.double(), tiled.double(), dim=-1).min().item()
                        results[-1].update(tiled_max_abs=err_tile, tiled_min_cos=cos_tile)
                        results[-1]["passed"] &= (cos_tile > 0.99999 if bf else
                                                  err_tile < 1e-4 and cos_tile > 0.999999)
                del weight, oracle
            if spec.name.startswith("model.layers.0.") or spec.kind == 8:
                print(spec.name, [(r["max_abs"], round(r["min_cos"], 8)) for r in results[-8:]])
    return results


if __name__ == "__main__":
    props = gpu_setup()
    results = run()
    allocated = cleanup()
    out = dict(gpu=props.name, runtime_sha256=sp.sha256(Path(sp.__file__)), seed=20261226,
               post_cleanup_allocated_bytes=allocated, torch=torch.__version__,
               input="CUDA randn FP32 cast to test dtype, shape (1, M, K)",
               fp32_gate="max_abs < 1e-4 and min_cos > 0.999999 including tiled head",
               bf16_gate="abs(fused - FP64 dot) <= 2^max(-133,floor(log2(abs(dot)))-7) per output, zero spacing 2^-133, dense min_cos > 0.99999",
               oracle="IH4 integer Walsh sums times FP16 scale times 0.0065 in FP64. INT8 FP16 then BF16 weights. FP64 reductions.",
               H64_basis=True, edge_checks=True, cases=results, passed=all(r["passed"] for r in results))
    for dtype in ("torch.float32", "torch.bfloat16"):
        rows = [r for r in results if r["dtype"] == dtype]
        print(dtype, "failed", sum(not r["passed"] for r in rows), "of", len(rows),
              "min cosine", min(r["min_cos"] for r in rows), "worst", max(rows, key=lambda r: r["max_abs"]))
    Path(sys.argv[1]).write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    sp.require(len(results) == 155 * 8 and out["passed"], "numerical parity failed")
