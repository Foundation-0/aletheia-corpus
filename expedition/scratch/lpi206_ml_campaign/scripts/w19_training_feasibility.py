#!/usr/bin/env python3
"""W19 from-scratch training feasibility arithmetic (exact FLOPs, stated wall-clock assumptions).

FLOPs = 6 N D + 12 L d s D   (parameter term + attention term, forward+backward)
N params, D tokens, L layers, d model width, s sequence length.

Effective throughput assumptions (explicit, not measured here):
  RTX 3080 8 GB : 20 TFLOP/s base  (range 10-35)
  M1 Max 32/64  :  3 TFLOP/s base  (range 2-6, PyTorch MPS)
  Modal H200    : 400 TFLOP/s base (range 300-500, ~40% MFU of 989 bf16)
H200 price: $4.54 per hour (task-stated).
"""
from __future__ import annotations

import json
from fractions import Fraction as F

H200_USD_PER_HOUR = F(454, 100)
HARDWARE = {
    "rtx3080_tflops": (F(20), F(10), F(35)),
    "m1max_tflops": (F(3), F(2), F(6)),
    "h200_tflops": (F(400), F(300), F(500)),
}

D1_SIZES = {
    "25M":  {"N": 25_000_000,  "L": 6,  "d": 384, "s": 1024},
    "50M":  {"N": 50_000_000,  "L": 8,  "d": 512, "s": 1024},
    "124M": {"N": 124_000_000, "L": 12, "d": 768, "s": 1024},
}
D2_RUNS = {
    "D2a_cifar10_32px":        {"N": 20_000_000, "L": 8, "d": 384, "s": 256,
                                "tokens": 50_000 * 256 * 200},
    "D2b_navier_stokes_64":    {"N": 25_000_000, "L": 8, "d": 512, "s": 1024,
                                "tokens": 160_000 * 1024 * 100},
    "D2c_sphere_s2_flow":      {"N": 15_000_000, "L": 6, "d": 384, "s": 512,
                                "tokens": 100_000 * 512 * 100},
    "D2d_cifar10_100M":        {"N": 100_000_000, "L": 12, "d": 768, "s": 256,
                                "tokens": 50_000 * 256 * 200},
}


def flops(n: int, l: int, d: int, s: int, tokens: int) -> int:
    return 6 * n * tokens + 12 * l * d * s * tokens


def seconds(flop: int, tflops: Fraction) -> Fraction:
    return F(flop, 1) / (tflops * 10**12)


def dec(x: Fraction, digits: int = 3) -> str:
    scaled = x * 10**digits
    q = (scaled.numerator * 2 + scaled.denominator) // (2 * scaled.denominator)
    whole, frac = divmod(q, 10**digits)
    return f"{whole}.{frac:0{digits}d}"


def hours(x: Fraction) -> Fraction:
    return x / 3600


def cost_h200(x: Fraction) -> Fraction:
    return hours(x) * H200_USD_PER_HOUR


def main() -> int:
    out = {"schema": "w19.training_feasibility.v1", "hardware": {}, "d1": {}, "d2": {}}
    for name, (base, lo, hi) in HARDWARE.items():
        out["hardware"][name] = {"base": str(base), "range": [str(lo), str(hi)]}

    d1_sweep = 0
    for size, cfg in D1_SIZES.items():
        for budget_name, mult in (("lean_D10N", 10), ("standard_D20N", 20)):
            tokens = mult * cfg["N"]
            fl = flops(cfg["N"], cfg["L"], cfg["d"], cfg["s"], tokens)
            row = {"tokens": tokens, "flops": fl}
            for hw, (base, lo, hi) in HARDWARE.items():
                sec = seconds(fl, base)
                row[hw] = {"hours": dec(hours(sec)), "cost_usd_h200": None}
                if hw == "h200_tflops":
                    row[hw]["cost_usd"] = dec(cost_h200(sec))
                row[hw]["hours_range"] = [dec(hours(seconds(fl, hi))),
                                          dec(hours(seconds(fl, lo)))]
            out["d1"][f"{size}_{budget_name}"] = row
            if budget_name == "lean_D10N":
                d1_sweep += fl
    # 3 architectures x 3 sizes, one seed, lean budget
    out["d1"]["sweep_3arch_3size_lean"] = {
        "flops": 3 * d1_sweep,
        "h200_hours": dec(hours(seconds(3 * d1_sweep, HARDWARE["h200_tflops"][0]))),
        "h200_usd": dec(cost_h200(seconds(3 * d1_sweep, HARDWARE["h200_tflops"][0]))),
        "rtx3080_hours": dec(hours(seconds(3 * d1_sweep, HARDWARE["rtx3080_tflops"][0]))),
        "m1max_hours": dec(hours(seconds(3 * d1_sweep, HARDWARE["m1max_tflops"][0]))),
    }

    d2_total = 0
    d2_core = 0
    for name, cfg in D2_RUNS.items():
        fl = flops(cfg["N"], cfg["L"], cfg["d"], cfg["s"], cfg["tokens"])
        d2_total += fl
        if name != "D2d_cifar10_100M":
            d2_core += fl
        row = {"tokens": cfg["tokens"], "flops": fl}
        for hw, (base, lo, hi) in HARDWARE.items():
            sec = seconds(fl, base)
            row[hw] = {"hours": dec(hours(sec))}
            if hw == "h200_tflops":
                row[hw]["cost_usd"] = dec(cost_h200(sec))
        out["d2"][name] = row
    out["d2"]["sweep_core_D2a_b_c"] = {
        "flops": d2_core,
        "h200_hours": dec(hours(seconds(d2_core, HARDWARE["h200_tflops"][0]))),
        "h200_usd": dec(cost_h200(seconds(d2_core, HARDWARE["h200_tflops"][0]))),
        "rtx3080_hours": dec(hours(seconds(d2_core, HARDWARE["rtx3080_tflops"][0]))),
        "m1max_hours": dec(hours(seconds(d2_core, HARDWARE["m1max_tflops"][0]))),
    }
    out["d2"]["sweep_all_four"] = {
        "flops": d2_total,
        "h200_hours": dec(hours(seconds(d2_total, HARDWARE["h200_tflops"][0]))),
        "h200_usd": dec(cost_h200(seconds(d2_total, HARDWARE["h200_tflops"][0]))),
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
