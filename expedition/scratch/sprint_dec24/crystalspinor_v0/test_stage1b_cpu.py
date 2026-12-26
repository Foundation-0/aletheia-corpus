#!/usr/bin/env python3
"""Use the prescribed isolated Python with CUDA_VISIBLE_DEVICES set to empty."""
from __future__ import annotations

import argparse
import ast
from decimal import Decimal, localcontext
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import numpy as np
import torch
from torch.nn import functional as F

import crystalspinor_model as reference
import crystalspinor_model_v1b as model
import run_stage1b_rtx3080 as runner

CHECKS = 0


def check(condition, detail):
    global CHECKS
    if not condition:
        raise ValueError(detail)
    CHECKS += 1


def precise_beta(y, phi):
    with localcontext() as ctx:
        ctx.prec = 75
        y, angle = Decimal.from_float(y), Decimal.from_float(phi)
        radius = (-y).exp()
        term_cos, term_sin = Decimal(1), angle
        cosine, sine = term_cos, term_sin
        for j in range(1, 58):
            term_cos *= -angle * angle / ((2 * j - 1) * (2 * j))
            term_sin *= -angle * angle / ((2 * j) * (2 * j + 1))
            cosine += term_cos
            sine += term_sin
        return float(1 - radius * cosine), float(-radius * sine)


def beta_checks():
    steps = torch.logspace(-9., math.log10(5.0), 13, dtype=torch.float64)
    angles = torch.cat((torch.logspace(-8., 0., 17, dtype=torch.float64),
                        torch.linspace(1.1, math.pi, 17, dtype=torch.float64),
                        torch.tensor([math.nextafter(math.pi, 0), math.pi], dtype=torch.float64)))
    expected = torch.tensor([[precise_beta(y, phi) for phi in angles.tolist()] for y in steps.tolist()],
                            dtype=torch.float64)
    for dtype, tolerance in ((torch.float64, 5e-15), (torch.float32, 3e-7)):
        y, phi = steps.to(dtype)[:, None], angles.to(dtype)[None, :]
        target = expected if dtype == torch.float64 else torch.tensor(
            [[precise_beta(a, b) for b in phi.flatten().tolist()] for a in y.flatten().tolist()],
            dtype=torch.float64)
        out = model.stable_beta(y, phi).double()
        relative = ((out - target).abs() / target.abs().clamp_min(1e-15)).amax().item()
        check(relative < tolerance, f"beta {dtype} relative error {relative}")
        check(bool((out[..., 0] > 0).all()), f"Cancellation or antipodal pole in {dtype}")
    zero = model.stable_beta(torch.zeros(4), torch.zeros(4))
    check(torch.equal(zero, torch.zeros_like(zero)), "Zero field must produce identity")
    y = torch.tensor([0., 1e-9, 5.], requires_grad=True)
    phi = torch.tensor([1e-8, math.pi / 2, math.pi], requires_grad=True)
    model.stable_beta(y, phi).sum().backward()
    check(bool(y.grad.isfinite().all() and phi.grad.isfinite().all()), "Nonfinite beta derivative")
    check(model.stable_beta(torch.tensor(0.), torch.tensor(1e-8))[0].item() > 0,
          "Angular-only small phase was lost")


def pcs_inputs(batch, length, spins, dt, seed=5):
    random = torch.Generator().manual_seed(seed)
    field = torch.randn((batch, length, spins, 3), generator=random)
    field[:, ::19] = 0
    alpha = torch.full(field.shape[:-1], .7)
    gamma = torch.full_like(alpha, .2)
    start = F.normalize(torch.randn((batch, spins, 3), generator=random), dim=-1)
    u, beta, _ = model.build_pcs_factors(field, alpha, gamma, dt)
    return field, alpha, gamma, start, u, beta


def wy_checks():
    single_peak, double_peak = 0., 0.
    for length, chunk, dt in ((1, 16, .2), (7, 1, .2), (17, 4, .2), (128, 16, .18),
                              (129, 31, .13), (257, 64, .05), (512, 16, .06)):
        h, a, g, s, u, b = pcs_inputs(2, length, 16, dt)
        result, last = model.pcs_wy_scan_chunked(u, b, model.lift(s), chunk)
        initial = reference.bloch_to_spinor_lift(s)
        original, old_last = reference.pcs_wy_scan_chunked(
            *reference.build_pcs_factors(h, a, g, dt), initial, chunk)
        exact, exact_last = reference.pcs_wy_scan_chunked(
            *reference.build_pcs_factors(h.double(), a.double(), g.double(), dt),
            reference.bloch_to_spinor_lift(s.double()), chunk)
        single_peak = max(single_peak, (result - original).abs().amax().item())
        double_peak = max(double_peak, (result - exact).abs().amax().item())
        check((result - original).abs().amax().item() < 1e-5, f"complex64 WY parity failed at {length}/{chunk}")
        check((result - exact).abs().amax().item() < 1e-5, f"complex128 WY parity failed at {length}/{chunk}")
        check((last - torch.view_as_real(old_last)).abs().amax().item() < 1e-5
              and (last - torch.view_as_real(exact_last)).abs().amax().item() < 1e-5,
              f"PCS carry parity failed at {length}/{chunk}")
    h, a, g, s, _, _ = pcs_inputs(2, 128, 32, .5)
    u, b, _ = model.build_pcs_factors(h, a, g, .5)
    wide, _ = model.pcs_wy_scan_chunked(u, b, model.lift(s))
    exact, _ = reference.pcs_wy_scan_sequential(
        *reference.build_pcs_factors(h.double(), a.double(), g.double(), .5),
        reference.bloch_to_spinor_lift(s.double()))
    check((wide - exact).abs().max().item() < 1e-5, "Stage dt failed against FP64 sequential")
    compiled = torch.compile(model.pcs_wy_scan_chunked, backend="eager", fullgraph=True)
    small = u[:, :17], b[:, :17], model.lift(s)
    first, carry = compiled(*small, 4)
    expected, expected_carry = model.pcs_wy_scan_chunked(*small, 4)
    check(torch.equal(first, expected) and torch.equal(carry, expected_carry), "Compiled PCS graph parity")
    differentiable = h[:, :9].requires_grad_(True)
    u, b, _ = model.build_pcs_factors(differentiable, a[:, :9], g[:, :9], .5)
    path, _ = model.pcs_wy_scan_chunked(u, b, model.lift(s), 4)
    path.square().mean().backward()
    check(bool(differentiable.grad.isfinite().all()), "Nonfinite real PCS gradient")
    return single_peak, double_peak


def ewald_checks():
    gen = torch.Generator().manual_seed(7)
    key = F.normalize(torch.randn(2, 31, 2, 7, generator=gen, dtype=torch.float64), dim=-1)
    query = F.normalize(torch.randn(key.shape, generator=gen, dtype=key.dtype), dim=-1)
    values = torch.randn(2, 31, 2, 5, generator=gen, dtype=key.dtype)
    beta = torch.rand(key.shape[:-1], generator=gen, dtype=key.dtype)
    bank = torch.randn(2, 2, 5, 7, generator=gen, dtype=key.dtype)
    for chunk in (1, 7, 16, 31, 64):
        out, carry = model.ewald_delta_chunked(key, query, values, beta, chunk, bank)
        precise, last = reference.ewald_delta_sequential(key, query, values, beta, bank)
        check((out - precise).abs().max().item() < 1e-12, f"Ewald read parity at chunk {chunk}")
        check((carry - last).abs().max().item() < 1e-12, f"Ewald carry parity at chunk {chunk}")
    slow, last = [], bank
    for k, q, v, g in zip(*(x.unbind(1) for x in (key, query, values, beta))):
        read, last = model.ewald_write(k, q, v, g, last, .85)
        slow.append(read)
    out, carry = model.ewald_delta_chunked(key, query, values, beta, 7, bank, .85)
    check((out - torch.stack(slow, 1)).abs().max().item() < 1e-12, "Ewald decay output parity")
    check((carry - last).abs().max().item() < 1e-12, "Ewald padded decay carry parity")


def mod_checks():
    for modulus in (2, 5):
        transition = np.array([[sum(runner.mod_step(state, leaf, modulus) == label
                                    for leaf in range(modulus)) for label in range(modulus)]
                               for state in range(modulus)])
        check(np.array_equal(transition, np.ones((modulus, modulus), dtype=int)),
              f"Nonuniform transitions mod {modulus}")
    for depth in range(1, 9):
        x, y, positions = runner.math_batch(runner.rng("T3", 101, depth), 10_000, (depth, depth), 32)
        for parity, modulus in ((0, 5), (1, 2)):
            selected = y[parity::2] - 120
            prefix = x[parity::2, :2 * depth + 1]
            values = np.where(prefix >= 120, prefix - 120, 0).sum(-1) % modulus
            check(np.array_equal(values, selected), f"Incorrect arithmetic labels at depth {depth}")
            check(np.all(x[parity::2, 2 * depth + 1] == 119 - parity), "Incorrect task markers")
            counts = np.bincount(selected, minlength=modulus)
            chi_square = ((counts - len(selected) / modulus) ** 2 / (len(selected) / modulus)).sum()
            check(chi_square < (22 if modulus == 5 else 15), f"Label imbalance at depth {depth}: {counts}")
        check(np.all(positions == 2 * depth + 1), "Labels must be predicted from marker positions")
    x, y, pos = runner.recall_batch(runner.rng("T2", 101, 1), 128, 128, 1)
    drop, dy, _ = runner.recall_batch(runner.rng("T2", 101, 1), 128, 128, 1, True)
    check(np.array_equal(y, dy) and np.array_equal(x[:, pos], drop[:, pos]), "Decoy changed query or old label")
    write = (x[:, 8:41] == x[:, pos, None]).argmax(1) + 8
    check(np.array_equal(x[np.arange(128), write + 1], y), "Recall target has no binding")
    check(np.mean(drop[np.arange(128), write + 1] == y) < .15, "Decoy retained old binding")


def quant_checks():
    probe = runner.sticking_probe(torch.device("cpu"))["fixture_codes"]
    for mode, count in ((model.NEAREST, 5), (model.TRUNCATE, 1)):
        check(probe[mode]["fixed_count"] == count, f"Wrong PCS fixed count for {mode}")
    check(probe[model.TRUNCATE]["final_codes"] == [0] * 5, "Truncation did not extinguish all signed LSBs")
    check(probe[model.NEAREST]["final_codes"] == [-2, -1, 0, 1, 2], "Nearest-even lost signed sticky states")
    ties = torch.tensor([-3.5, -2.5, -.5, .5, 2.5, 3.5]) * model.LSB
    check(torch.equal(model.q115(ties) / model.LSB, torch.tensor([-4, -2, 0, 0, 2, 4.])),
          "Ties must round to even on both signs")
    k = torch.ones(1, 1, 1)
    v, g = torch.zeros_like(k), torch.full((1, 1), .2)
    bank = torch.full((1, 1, 1, 1), 2 * model.LSB)
    even, truncated = bank, bank
    for _ in range(4):
        _, even = model.ewald_write(k, k, v, g, even, mode=model.NEAREST)
        _, truncated = model.ewald_write(k, k, v, g, truncated, mode=model.TRUNCATE)
    check(torch.equal(even, bank) and torch.count_nonzero(truncated).item() == 0,
          "Ewald recurrence did not feed back its quantized write")
    for dtype in (torch.float32, torch.float64):
        huge = torch.linspace(-13, 13, 65_537, dtype=dtype)
        next_pole = torch.nextafter(torch.tensor(1 - model.LSB, dtype=dtype), torch.tensor(1., dtype=dtype))
        for source in (huge, huge.neg(), huge * 1e-20, huge * 1e20,
                       next_pole.reshape(1), torch.tensor([-1.0], dtype=dtype), huge[:2] * 0):
            quantized, scale = model.pow2_q115(source)
            unit = source / scale
            check(bool(torch.all((unit >= -1) & (unit <= 1 - model.LSB))), "Scaled linear saturation")
            checks_lsb = ((source - quantized).abs() / (scale * model.LSB)).amax().item()
            check(checks_lsb <= .5001, f"Scaled linear residual {checks_lsb} LSB")
            check(math.frexp(scale.item())[0] == .5, "Linear scale is not dyadic")
        old = ((huge - model.q115(huge)).abs() / model.LSB).max().item()
        check(old > 2.3e5, "Fixture must hit historical unscaled overflow")


def smoke_check():
    with tempfile.TemporaryDirectory(prefix=".stage1b-test-", dir=HERE) as directory:
        flags = ["-I", "-B"]
        if sys.flags.optimize:
            flags.append("-O")
        if "error" in sys.warnoptions:
            flags.extend(("-W", "error"))
        command = [sys.executable, *flags, str(HERE / "run_stage1b_rtx3080.py"),
                   "--cpu-smoke", "--output-dir", directory]
        completed = subprocess.run(command, capture_output=True, text=True, timeout=180)
        check(completed.returncode == 0, f"Smoke failed with stderr\n{completed.stderr}")
        root = Path(directory)
        data = json.loads((root / runner.VERDICT).read_text())
        report = (root / runner.REPORT).read_text()
        check(data["status"] == "CPU_SMOKE_PASSED" and data["device"] == "cpu", "Invalid smoke verdict")
        check(data["initial_gpu"] is None and "telemetry" not in data, "CPU path touched GPU")
        check(data["parameters"] == {"L1": 815304, "L2": 815304, "L3": 815808,
                                     "L4": 815612, "L5": 815304}, "Parameter count regression")
        check(sum(data["budgets_seconds"].values()) == 870 and data["training_slot_seconds"] == 36,
              "Budget contract changed")
        check(set(data["track_e"]) == {f"E{i}" for i in range(5)}
              and all(p["passed"] for p in data["track_e"].values()), "Track E smoke incomplete")
        check(len(data["calibration"]["101"]["grid"]) == 21, "L4 calibration grid missing")
        check(len(data["runs"]) == len(model.ARMS), "CPU smoke dropped an arm")
        for row in data["runs"]:
            check(row["steps"] == dict.fromkeys(runner.TASKS, 1), f"Unbalanced updates in {row['arm']}")
            check((root / row["checkpoint"]).is_file(), f"Checkpoint missing for {row['arm']}")
            check(set(row["eval"]) == set(runner.MODES), f"Missing eval mode for {row['arm']}")
            for mode, results in row["eval"].items():
                check({"16", "32", "64"} == set(results["T1"]), f"Incomplete T1 in {row['arm']}/{mode}")
                check({"recall_1", "decoy_1"} == set(results["T2"]), f"Incomplete T2 in {row['arm']}/{mode}")
                check({"1", "4", "8", "12"} == set(results["T3"]["ood"]), "Incomplete T3 depth sweep")
                if mode.startswith("q115"):
                    for boundary in ("linear_input", "linear_weight", "linear_output"):
                        audit = results["audit"][boundary]
                        check(audit["saturation"] == 0 and audit["max_residual_lsb"] <= .5001,
                              f"Scaled linear regression for {row['arm']}/{mode}/{boundary}")
                    if row["arm"] != "L3":
                        check(results["audit"]["pcs_store"]["values"] > 0, "Strict PCS writes missing")
                        check(results["audit"]["r_stick"]["rates"] > 0, "Learned PCS rate audit missing")
                        if row["arm"] != "L2":
                            check(results["audit"]["ewald_store"]["values"] > 0, "Strict Ewald writes missing")
            check(set(row["q115_bpb_delta_nearest_minus_truncate"]) == {"16", "32", "64"},
                  "Paired recurrence BPB metric missing")
        check("CPU_SMOKE_PASSED" in report and all(f"| {arm} |" in report for arm in model.ARMS),
              "Report does not cover every arm")


def benchmark():
    _, _, _, s, u, b = pcs_inputs(4, 128, 64, .2)
    initial = model.lift(s)
    complex_args = tuple(torch.view_as_complex(x.contiguous()) for x in (u, b, initial))
    with tempfile.TemporaryDirectory(prefix=".stage1b-bench-", dir=HERE) as cache:
        os.environ["TORCHINDUCTOR_CACHE_DIR"] = str(Path(cache) / "inductor")
        os.environ["TRITON_CACHE_DIR"] = str(Path(cache) / "triton")
        os.environ["TORCHINDUCTOR_COMPILE_THREADS"] = "2"
        tempfile.tempdir = cache
        try:
            compiled = torch.compile(model.pcs_wy_scan_chunked, fullgraph=True, dynamic=False)
            entries = {
                "complex64_eager": lambda: reference.pcs_wy_scan_chunked(*complex_args),
                "real_eager": lambda: model.pcs_wy_scan_chunked(u, b, initial),
                "real_compiled": lambda: compiled(u, b, initial),
            }
            rates = {key: [] for key in entries}
            with torch.inference_mode():
                for fn in entries.values():
                    for _ in range(5):
                        fn()
                for lap in range(31):
                    order = list(entries) if lap % 2 else reversed(entries)
                    for name in order:
                        start = time.perf_counter()
                        entries[name]()
                        rates[name].append(512 / (time.perf_counter() - start))
            median = {k: statistics.median(v) for k, v in rates.items()}
            print(json.dumps({"batch": 4, "length": 128, "spins": 64, "threads": 2,
                              "repeats": 31, "median_tokens_per_s": median,
                              "compiled_speedup": median["real_compiled"] / median["complex64_eager"],
                              "eager_speedup": median["real_eager"] / median["complex64_eager"]}))
        finally:
            tempfile.tempdir = None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
        raise ValueError("CPU tests require CUDA_VISIBLE_DEVICES=''")
    torch.set_num_threads(2)
    if args.benchmark:
        benchmark()
        return
    for name in ("crystalspinor_model_v1b.py", "run_stage1b_rtx3080.py", "test_stage1b_cpu.py"):
        syntax = ast.parse((HERE / name).read_text())
        check(not any(isinstance(node, ast.Assert) for node in ast.walk(syntax)), f"Bare assert in {name}")
    beta_checks()
    peaks = wy_checks()
    ewald_checks()
    mod_checks()
    quant_checks()
    smoke_check()
    print(f"{CHECKS}/{CHECKS} checks passed, complex64 WY max {peaks[0]:.8g}, "
          f"FP64 WY max {peaks[1]:.8g}, optimize={sys.flags.optimize}, warnings={sys.warnoptions}")


if __name__ == "__main__":
    main()
