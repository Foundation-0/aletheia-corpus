"""Packed H64 codecs and frozen, document-paired M3 decision rule."""
import ast
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import torch

GROUP = 64
LUT = (-1, -.73, -.54, -.40, -.29, -.19, -.10, 0, .08, .16,
       .25, .35, .47, .61, .78, 1)
BOOTSTRAP_SEED = 421
BOOTSTRAP_B = 10000
CONTROLS = ("markov_h64_lut4", "scalar_gain_h64_lut4", "shuffled_lag_422",
            "current_ridge_64x64", "single_slot_8bit_h64_gain")
TRACK_B = Path(__file__).resolve().parent.parent / "track_b_astra"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def budgets(width=1536, positions=256, residual_itemsize=2, vocab_size=151936, chunk=8):
    groups = width // GROUP
    kept = groups - 1
    full = positions * width * residual_itemsize
    # Component sizes. Memory allocator telemetry also covers model activations and workspace.
    return {
        "two_slot_lut4": {"bytes_per_slot_token": kept * 36,
                          "bytes_per_token": 2 * kept * 36,
                          "bytes_per_window": 2 * kept * 36 * positions},
        "single_slot_uniform8": {"bytes_per_token": kept * 68,
                                 "bytes_per_window": kept * 68 * positions},
        "h64_only_one_slot_bytes_per_window": groups * 36 * positions,
        "persistent_kv_bytes": 0,
        "extra_candidate_block_calls": 3,
        "transient_components_bytes": {
            "one_full_residual": full,
            "lag_outer_residuals_max_three": 3 * full,
            "entry_retained_by_caller": full,
            "teacher_references_four_boundaries": 4 * full,
            "fp32_retained_group_work_array": positions * kept * GROUP * 4,
            "fp32_full_lifted_correction": positions * width * 4,
            "one_q_group": positions * GROUP * residual_itemsize,
            "one_retained_fp64_codec_array": positions * kept * GROUP * 8,
            "one_full_fp64_codec_array": positions * width * 8,
            "one_fp32_logit_array": chunk * vocab_size * 4,
            "logit_chunk_explicit_tensor_upper_bound": 12 * chunk * vocab_size * 4,
        },
    }


def fwht64(x):
    """Sylvester-order normalized FWHT, with six out-of-place butterfly stages."""
    size = 1
    while size < GROUP:
        pairs = x.reshape(*x.shape[:-1], -1, 2, size)
        left, right = pairs.unbind(-2)
        x = torch.stack((left + right, left - right), dim=-2).reshape(x.shape)
        size *= 2
    return x * 0.125


class H64:
    def __init__(self, device):
        self.lut = torch.tensor(LUT, dtype=torch.float64, device=device)
        self.inverse = fwht64(torch.eye(GROUP, dtype=torch.float64, device=device)).T
        self.midpoints = (self.lut[:-1] + self.lut[1:]) * .5

    def encode(self, groups, bits=4):
        require(groups.shape[-1] == GROUP and bits in (4, 8), "Invalid H64 input")
        rotated = fwht64(groups.to(torch.float64))
        scale = rotated.abs().amax(dim=-1, keepdim=True).clamp_min(1e-12).float()
        z = rotated / scale
        if bits == 8:
            return ((z + 1) * 127.5).round().clamp(0, 255).to(torch.uint8), scale
        ids = torch.searchsorted(self.midpoints, z, right=False).to(torch.uint8)
        return ids[..., ::2] | (ids[..., 1::2] << 4), scale

    def decode(self, packed, dtype):
        payload, scale = packed
        if payload.shape[-1] == GROUP:
            levels = 2.0 * payload.to(torch.float64) / 255 - 1
        else:
            ids = torch.stack((payload & 15, payload >> 4), dim=-1).flatten(-2)
            levels = self.lut[ids.long()]
        return ((levels * scale) @ self.inverse).to(dtype)


def reference_defs(path, names, namespace):
    # Execute the original definitions in isolation, without the M1 study driver.
    tree = ast.parse(path.read_bytes(), filename=str(path))
    selected = [node for node in tree.body if
                (isinstance(node, ast.FunctionDef) and node.name in names) or
                (isinstance(node, ast.Assign) and any(
                    isinstance(t, ast.Name) and t.id in names for t in node.targets)) or
                (isinstance(node, ast.For) and "H" in names and node.lineno == next(
                    n.lineno + 1 for n in tree.body if isinstance(n, ast.Assign) and
                    any(isinstance(t, ast.Name) and t.id == "H" for t in n.targets)))]
    exec(compile(ast.Module(body=selected, type_ignores=[]), str(path), "exec"), namespace)
    return namespace


def parity():
    path = TRACK_B / "exp_m1_mori_zwanzig_quant.py"
    ref = reference_defs(path, {"H", "lut", "pack", "unpack"}, {"np": np})
    codec = H64("cpu")
    require(np.array_equal(codec.lut.numpy(), ref["lut"]), "Track B LUT mismatch")
    require(np.array_equal(fwht64(torch.eye(64, dtype=torch.float64)).numpy(), ref["H"]),
            "FWHT basis does not match Track B H64")
    rng = np.random.default_rng(421)
    # Include basis, zeros, signed extrema, near-floor scales, and live BF16 input.
    random = torch.from_numpy(rng.normal(size=(2048, 64)).astype(np.float32)).bfloat16().float()
    groups = np.vstack((random.numpy(), np.eye(64), np.zeros((1, 64)),
                        np.full((1, 64), -3.), rng.normal(size=(64, 64)) * 3e-13))
    payload, scale = codec.encode(torch.from_numpy(groups))
    ref_payload, ref_scale = ref["pack"](groups, "Hlut")
    require(payload.numpy().tobytes() == ref_payload.tobytes(), "Packed payload bit mismatch")
    require(scale.numpy().tobytes() == ref_scale.tobytes(), "Packed scale bit mismatch")
    actual = codec.decode((payload, scale), torch.float64).numpy()
    expected = ref["unpack"]((ref_payload, ref_scale), "Hlut")
    require(actual.tobytes() == expected.tobytes(), "Decoded binary64 bit mismatch")
    # Direct midpoint test, independent of the forward/inverse reconstruction.
    midpoint = codec.midpoints
    probes = torch.stack((torch.nextafter(midpoint, torch.full_like(midpoint, -torch.inf)),
                          midpoint,
                          torch.nextafter(midpoint, torch.full_like(midpoint, torch.inf))))
    require(np.array_equal(torch.searchsorted(midpoint, probes).numpy(),
                           np.searchsorted((ref["lut"][:-1] + ref["lut"][1:]) / 2,
                                           probes.numpy())), "Midpoint tie mismatch")
    eight_payload, eight_scale = codec.encode(torch.from_numpy(groups), 8)
    rotated = groups @ ref["H"]
    eight_ref = np.rint((rotated / ref_scale + 1) * 255 / 2).clip(0, 255).astype(np.uint8)
    require(np.array_equal(eight_payload.numpy(), eight_ref) and
            np.array_equal(eight_scale.numpy(), ref_scale), "Uniform 8-bit codec mismatch")
    require(torch.isfinite(codec.decode((eight_payload, eight_scale), torch.float32)).all(),
            "Uniform 8-bit decode failed")
    return {"reference_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "vectors": len(groups), "decoded_float64_bit_exact": True,
            "packed_bytes_and_fp32_scales_bit_exact": True, "midpoint_probes": probes.numel(),
            "decoded_float64_sha256": hashlib.sha256(actual.tobytes()).hexdigest(),
            "payload_and_scale_sha256": hashlib.sha256(payload.numpy().tobytes() +
                                                       scale.numpy().tobytes()).hexdigest()}


def paired_contrast(x, y, nll_delta, indices):
    wins, losses = int(np.sum(x < y)), int(np.sum(x > y))
    n = wins + losses
    p = sum(math.comb(n, i) for i in range(wins, n + 1)) / 2**n
    sums = y[indices].sum(axis=1)
    ratio = float(x.sum() / y.sum()) if y.sum() > 0 else None
    ci = None
    if np.all(sums > 0):
        ci = np.quantile(x[indices].sum(axis=1) / sums, [.025, .975]).tolist()
    return dict(kl_ratio=ratio, kl_ratio_ci95=ci, sign_p=p, wins=wins, losses=losses,
                ties=len(x)-n, nll_delta_upper95=float(np.quantile(
                    nll_delta[indices].mean(axis=1), .975)))


def holm(contrasts):
    p = 0.0
    for i, row in enumerate(sorted(contrasts.values(), key=lambda row: row["sign_p"])):
        p = max(p, min(1.0, (len(contrasts) - i) * row["sign_p"]))
        row["holm_sign_p"] = p


def decision(metrics, fast, timing, nonfinite):
    failures = []
    for block, row in fast.items():
        if row["flagged"]:
            failures.append(f"fast_memory_block_{block}")
    if nonfinite:
        failures.append("nonfinite_values")
    candidate = metrics["mz1_h64_lut4"]
    contrasts = {}
    if not nonfinite:
        n = len(candidate)
        indices = np.random.default_rng(BOOTSTRAP_SEED).integers(0, n, (BOOTSTRAP_B, n))
        x, x_nll = np.asarray(candidate, dtype=np.float64)[:, :2].T
        for name in CONTROLS:
            y, y_nll = np.asarray(metrics[name], dtype=np.float64)[:, :2].T
            contrasts[name] = paired_contrast(x, y, x_nll-y_nll, indices)
        holm(contrasts)
        for name, row in contrasts.items():
            gates = {
                "mean_kl": row["kl_ratio"] is not None and row["kl_ratio"] <= .95,
                "bootstrap_kl": row["kl_ratio_ci95"] is not None and row["kl_ratio_ci95"][1] < 1,
                "holm_sign": row["holm_sign_p"] <= .05,
                "nll": row["nll_delta_upper95"] <= .005,
            }
            row["gates"] = gates
            failures.extend(f"{name}:{gate}" for gate, passed in gates.items() if not passed)
    if timing["overhead"] > .20:
        failures.append("prefill_overhead")
    return {"verdict": "STOP_KILL_GATE_TRIPPED" if failures else "PROMOTE",
            "failures": failures, "contrasts": contrasts, "nonfinite_count": nonfinite}


def stats_parity():
    ref = reference_defs(TRACK_B / "paired.py", {"contrast", "holm"},
                         {"np": np, "math": math, "require": require, "N": 24,
                          "indices": np.random.default_rng(421).integers(0, 24, (4096, 24)),
                          "tests": {}})
    x = np.linspace(.5, 2., 24)
    comparisons = {"strict": x * 2, "tie": x, "mixed": x[::-1]}
    ours = {}
    for name, y in comparisons.items():
        ref["contrast"](name, x, y)
        ours[name] = paired_contrast(x, y, np.zeros_like(x), ref["indices"])
    ref["holm"]()
    holm(ours)
    for name, result in ours.items():
        expected = ref["tests"][name]
        actual = (result["kl_ratio"], result["kl_ratio_ci95"], result["sign_p"],
                  result["wins"], result["ties"], result["holm_sign_p"])
        require(actual == tuple(expected[k] for k in ("ratio", "ci", "p", "wins", "ties", "holm")),
                f"Track B statistics mismatch for {name}")
    return True


if __name__ == "__main__":
    print(json.dumps({"codec": parity(), "track_b_stats_parity": stats_parity()}, sort_keys=True))
