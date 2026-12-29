"""Audit the pinned SphereMap study and release sources with CPU-only PyTorch.

Run with CUDA_VISIBLE_DEVICES="" and Python -I -B. The implementation is loaded
from the study. The Fraction oracle uses dense Walsh characters and IEEE rounding.
"""
import argparse
import ast
from fractions import Fraction as F
from hashlib import sha256
import importlib.util
from itertools import chain, product
import json
import os
from pathlib import Path
import re

STUDY = "gpu_strike20_gauss_seidel_deconv"
GAUSSIAN = tuple(F(x, 4096) for x in (
    -11192, -8472, -6628, -5144, -3860, -2690, -1589, -526,
    526, 1589, 2690, 3860, 5144, 6628, 8472, 11192,
))
HALF, BF16 = (11, -14), (8, -126)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def load_source(study, name, symbols):
    path = study / name
    content = path.read_bytes()
    entries = (line.split(maxsplit=1) for line in (study / "SHA256SUMS").read_text().splitlines())
    pin = {p.lstrip("*").removeprefix("./"): h for h, p in entries}
    digest = sha256(content).hexdigest()
    require(pin.get(name) == digest, f"Unpinned source {name}")
    tree = ast.parse(content, filename=str(path))
    nodes = {node.name: node for node in ast.walk(tree)
             if isinstance(node, (ast.ClassDef, ast.FunctionDef))}
    spec = importlib.util.spec_from_file_location(path.stem, path)
    require(spec is not None and spec.loader is not None, f"Cannot load {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    locations = {s: nodes[s].lineno for s in symbols}
    return module, nodes, {"sha256": digest, "lines": locations}


def ieee(value, precision, min_exp):
    """Round an exact rational to a finite binary format, ties to even."""
    if not value:
        return F(0)
    magnitude = abs(value)
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < F(2) ** exponent:
        exponent -= 1
    quantum = F(2) ** (max(exponent, min_exp) - precision + 1)
    return round(value / quantum) * quantum


def pack(codes):
    return bytes(lo + 16 * hi for lo, hi in zip(codes[::2], codes[1::2], strict=True))


def walsh(values):
    return [sum(-v if (i & j).bit_count() % 2 else v
                for i, v in enumerate(values)) / 8 for j in range(64)]


def decode_oracle(rows, scales, levels, signs, output=None):
    result = []
    for packed, row_scales in zip(rows, scales, strict=True):
        codes = list(chain.from_iterable(divmod(byte, 16)[::-1] for byte in packed))
        for group, scale in enumerate(row_scales):
            start = 64 * group
            values = [ieee(scale * levels[c], *HALF) for c in codes[start:start + 64]]
            if signs is not None:
                values = [v * s for v, s in zip(walsh(values), signs[start:start + 64],
                                                strict=True)]
            result.extend(ieee(v, *output) if output else v for v in values)
    return result


def maximum(actual, expected):
    return max(abs(a - b) for a, b in zip(actual, expected, strict=True))


def pt_lookup(node):
    """Interpret the integer PTX LUT on CPU. The pinned function has no other ops."""
    literal, = (n.value for n in ast.walk(node)
                if isinstance(n, ast.Constant) and isinstance(n.value, str)
                and ".reg .b32" in n.value)
    instructions = [s.strip() for s in literal.strip().strip("{}").split(";")
                    if s.strip() and not s.strip().startswith(".reg")]

    def one(code):
        reg = {"$1": code}
        for instruction in instructions:
            op, operands = instruction.split(maxsplit=1)
            dst, *src = (s.strip() for s in operands.split(","))
            args = [int(s, 0) if s[0].isdigit() else reg[s] for s in src]
            a, b = args[:2]
            if op == "prmt.b32":
                lanes = (a & 0xffffffff) | ((b & 0xffffffff) << 32)
                selector = args[2]
                # This source uses only selectors 0..7 (general byte extraction).
                selectors = [(selector >> (4 * i)) & 15 for i in range(4)]
                require(max(selectors) < 8, "Unsupported PTX sign-replication selector")
                value = sum(((lanes >> (8 * lane)) & 255) << (8 * i)
                            for i, lane in enumerate(selectors))
            else:
                value = {"sub.s32": lambda: a - b, "shr.s32": lambda: a >> b,
                         "xor.b32": lambda: a ^ b, "and.b32": lambda: a & b,
                         "or.b32": lambda: a | b}[op]()
            reg[dst] = value
        # The repository truncates the PTX word to uint16 before bitcasting.
        half = reg["$0"] & 0xffff
        exponent, mantissa = divmod(half & 0x7fff, 1024)
        require(exponent < 31, "Non-finite PTX centroid")
        magnitude = F(mantissa, 2**24) if exponent == 0 else (1024 + mantissa) * F(2)**(exponent - 25)
        return -magnitude if half & 0x8000 else magnitude

    return tuple(one(code) for code in range(16))


def quant_oracle(signal, levels):
    """Exact RMS=1 fixture with repository's lower-bin tie convention."""
    require(sum(x * x for x in signal) == 64, "Quantizer fixture RMS must be one")
    codes = [min(range(16), key=lambda i: (abs(x - levels[i]), i)) for x in signal]
    centers = [levels[i] for i in codes]
    fit = sum(x * c for x, c in zip(signal, centers, strict=True)) / sum(c*c for c in centers)
    # Guard against FP32 reduction/division uncertainty in these fixtures.
    lo, hi = fit * (1 - F(1, 2**17)), fit * (1 + F(1, 2**17))
    scale = ieee(fit, *HALF)
    require(ieee(lo, *HALF) == ieee(hi, *HALF) == scale, "Unstable FP16 fit oracle")
    return codes, scale


def fold_oracle(base, gain):
    offset = base * min(abs(gain), F(1, 4))
    upper = base + offset
    # Find binary16 neighbors with independently enumerated exponent boundaries.
    unit = max(F(2) ** (e - 10) for e in range(-14, 17) if e == -14 or upper >= F(2)**e)
    high = min(round(upper / unit) * unit, (base * F(5, 4) // unit) * unit, F(65504))
    step = max(F(0), high - base) * (1 if gain >= 0 else -1)
    return base + step, base - step


def audit(torch, module):
    errors, observations = {}, {}

    def record(name, error):
        errors[name] = str(error)
        require(error == 0, f"{name}: oracle mismatch {error}")

    def tensor(values, dtype):
        return torch.tensor(values, dtype=dtype, device="cpu")

    def numbers(tensor_value):
        return list(map(F, tensor_value.flatten().tolist()))

    def expand(rows, scales, levels, signs, output=None):
        return numbers(module.expand(
            tensor([list(x) for x in rows], torch.uint8),
            tensor([[float(s) for s in row] for row in scales], torch.float16),
            None if signs is None else tensor(signs, torch.int8),
            tensor(list(map(float, levels)), torch.float16),
            torch.bfloat16 if output else torch.float64,
        ))

    def compare(name, rows, scales, levels=GAUSSIAN, signs=None, output=None):
        result = expand(rows, scales, levels, signs, output)
        record(name, maximum(result, decode_oracle(rows, scales, levels, signs, output)))
        return result

    # All 256 bytes, with unequal low/high nibbles, across two rows of four groups.
    rows = [bytes(range(start, start + 128)) for start in (0, 128)]
    scales = [[F(1), F(1, 2), F(2), F(1, 4)], [F(2), F(1), F(0), F(1, 2)]]
    signs = tuple(-1 if i % 5 in (0, 3) else 1 for i in range(256))
    ones = (1,) * 256
    fingerprints = {"fixed_packed_sha256": sha256(b"".join(rows)).hexdigest()}
    require(tuple(map(F, module.GAUSSIAN)) == GAUSSIAN, "Gaussian format constants")
    raw = compare("all_byte_values", rows, [[F(1)] * 4] * 2)
    compare("scale_baseline", rows, scales)
    for label, alpha in (("positive", 2), ("negative", -2)):
        changed = [[alpha * s for s in row] for row in scales]
        got = compare(f"scale_{label}", rows, changed)
        record(f"scale_{label}_equivariance", maximum(got, [alpha * x for x in
               decode_oracle(rows, scales, GAUSSIAN, None)]))

    perm = tuple((5 * i + 3) % 16 for i in range(16))
    relabeled = [bytes(perm[b % 16] + 16 * perm[b // 16] for b in row) for row in rows]
    new_lut = tuple(GAUSSIAN[perm.index(i)] for i in range(16))
    for label, q, lut, rotation in (
        ("original", rows, GAUSSIAN, None), ("lut_only", rows, new_lut, None),
        ("relabel", relabeled, new_lut, None), ("rotate_sign", rows, GAUSSIAN, signs),
    ):
        payload = ([r.hex() for r in q], list(map(str, lut)),
                   [[str(s) for s in row] for row in scales], rotation)
        fingerprints[label] = sha256(json.dumps(payload, separators=(",", ":")).encode()).hexdigest()
    changed = compare("lut_only_fixed_bytes", rows, [[F(1)] * 4] * 2, new_lut)
    observations["lut_only_max_change"] = str(maximum(changed, raw))
    one_level = (*GAUSSIAN[:15], GAUSSIAN[15] + F(1, 2))
    changed_one = compare("single_lut_entry_fixed_bytes", rows, [[F(1)] * 4] * 2, one_level)
    observations["single_lut_entry_max_change"] = str(maximum(changed_one, raw))
    renamed = compare("lut_and_nibble_relabel", relabeled, [[F(1)] * 4] * 2, new_lut)
    record("lut_relabel_equivariance", maximum(raw, renamed))

    hadamard = compare("hadamard", rows, scales, signs=ones)
    signed = compare("hadamard_then_signs", rows, scales, signs=signs)
    record("output_sign_equivariance", maximum(signed, [x*s for x, s in
           zip(hadamard, signs * 2, strict=True)]))
    compare("bf16_output", rows, scales, signs=signs, output=BF16)
    compare("negative_scale_rotated", rows, [[-s for s in row] for row in scales], signs=signs)
    compare("zero_scale_rows", rows, [[F(0)] * 4] * 2, signs=signs)
    # Deliberately compare against the wrong order, so commuting/symmetric test data cannot pass.
    reference_raw = decode_oracle(rows, scales, GAUSSIAN, None)
    wrong = [v*s for v, s in zip(reference_raw, signs * 2, strict=True)]
    wrong = [x for i in range(0, len(wrong), 64) for x in walsh(wrong[i:i + 64])]
    observations["wrong_rotation_order_max_change"] = str(maximum(signed, wrong))
    require(signed != wrong, "Rotation-order fixture does not discriminate")

    tails = [rows[0][:96], rows[1][:96]]
    compare("three_full_groups_per_row", tails, [row[:3] for row in scales], signs=signs[:192])
    try:
        module.Packed(2, 190, 17, "cpu")
    except ValueError as exc:
        require(str(exc) == "group width", "Wrong partial-tail rejection")
        observations["partial_64_column_tail"] = "rejected"
    else:
        raise ValueError("Partial 64-column tail was accepted")

    unit = [[F(1)] * 4] * 2
    scaled = compare("off_grid_scale_3_over_2", rows, [[F(3, 2)] * 4] * 2)
    observations["off_grid_vs_unrounded_equivariance"] = str(maximum(
        scaled, [F(3, 2) * x for x in decode_oracle(rows, unit, GAUSSIAN, None)]))
    compare("half_subnormal", rows, [[F(1, 2**24)] * 4] * 2, signs=ones)
    midpoint_levels = (F(1025, 1024), F(1027, 1024), *GAUSSIAN[2:])
    compare("half_round_to_even", rows, [[F(3, 2)] * 4] * 2, midpoint_levels)
    midpoint_levels = (F(257, 256), F(259, 256), *GAUSSIAN[2:])
    compare("bf16_round_to_even", rows, unit, midpoint_levels, output=BF16)

    base_grid = (F(0), F(1, 2**24), F(1023, 2**24), F(1, 2**14), F(2047, 2048),
                 F(1), F(1025, 1024), F(2047, 1024), F(65504))
    gains = (F(-1, 2), F(-1, 4), F(-1, 2048), F(0), F(1, 2048), F(1, 4), F(1, 2))
    pairs = list(product(base_grid, gains))
    center, gain = zip(*pairs, strict=True)
    require(all(ieee(x, *HALF) == x for x in center), "Scale fixtures must be stored exactly")
    folded, reflected = module.fold_pair(tensor(list(map(float, center)), torch.float16),
                                         tensor(list(map(float, gain)), torch.float64))
    expected_fold, expected_reflect = zip(*(fold_oracle(a, d) for a, d in pairs), strict=True)
    record("deconv_fold_scale_oracle", maximum(numbers(folded) + numbers(reflected),
                                                expected_fold + expected_reflect))
    record("deconv_stored_scale_mirror", maximum(
        [a + b for a, b in zip(numbers(folded), numbers(reflected), strict=True)],
        [2 * x for x in center]))
    trio = []
    for name, s in (("fold_center", F(1)), ("fold_plus", F(5, 4)), ("fold_minus", F(3, 4))):
        trio.append(compare(name, rows, [[s] * 4] * 2, signs=signs))
    observations["decoded_scale_mirror_gap"] = str(maximum(
        [2*x for x in trio[0]], [a+b for a, b in zip(*trio[1:], strict=True)]))

    def quantize(levels, signals, name):
        layer = module.Packed(len(signals), 64, 17, "cpu")
        signs = tuple(-1 if i % 5 == 0 else 1 for i in range(64))
        layer.signs.copy_(tensor(signs, torch.int8))
        layer.lut.copy_(tensor(list(map(float, levels)), torch.float16))
        weights = [[float(v*s) for v, s in zip(walsh(x), signs, strict=True)] for x in signals]
        layer.quantize(tensor(weights, torch.float32))
        predicted = [quant_oracle(x, levels) for x in signals]
        packed = [bytes(x) for x in layer.packed.tolist()]
        record(f"{name}_packed_bytes", maximum(list(chain.from_iterable(packed)),
               list(chain.from_iterable(pack(c) for c, _ in predicted))))
        record(f"{name}_fitted_scale", maximum(numbers(layer.scales), [s for _, s in predicted]))
        decoded = numbers(layer.rows(0, len(signals), torch.float64))
        record(f"{name}_decoded", maximum(decoded, decode_oracle(
            packed, [[s] for _, s in predicted], levels, signs)))
        return packed, decoded

    # Integer normalized values with sum of squares 64 put column zero on each edge.
    midpoints = []
    for x in range(-7, 8):
        remaining = 60 - x*x
        midpoints.append([F(x), F(2)] + [F(1)] * remaining + [F(0)] * (62 - remaining))
    quantize(tuple(F(i) - F(15, 2) for i in range(16)), midpoints, "all_midpoints")
    signal = [F(8)] + [F(0)] * 63
    packed, decoded = quantize(GAUSSIAN, [signal, [-x for x in signal]], "gaussian_endpoints_zero_ties")
    require((packed[0][0], packed[1][0]) == (0x7f, 0x70), "Gaussian tie/saturation witness")
    observations["gaussian_midpoint_code_complement_failures"] = sum(
        a + b != 15 for byte_a, byte_b in zip(*packed, strict=True)
        for a, b in zip(divmod(byte_a, 16), divmod(byte_b, 16), strict=True))
    observations["gaussian_quantize_decode_oddness_gap"] = str(maximum(decoded[:64],
                                                                       [-x for x in decoded[64:]]))
    zero = module.Packed(1, 64, 17, "cpu")
    zero.quantize(torch.zeros((1, 64), device="cpu"))
    record("quantized_zero_scale_and_decode", max(map(abs, numbers(zero.scales) +
                                                  numbers(zero.rows(0, 1, torch.float64)))))
    record("quantized_zero_tie_bytes", maximum(zero.packed[0].tolist(), [0x77] * 32))
    return errors, observations, fingerprints


def forward_basis(torch, module, codes, levels):
    # Fused shape predicates are satisfied for a one-token activation on GPU.
    layer = module.Packed(16, 256, 17, "cpu")
    layer.packed.copy_(torch.tensor([[17*c] * 128 for c in codes],
                                    device="cpu", dtype=torch.uint8))
    layer.scales.fill_(1)
    layer.signs.fill_(1)
    layer.lut.copy_(torch.tensor(list(map(float, levels)), device="cpu", dtype=torch.float16))
    x = torch.zeros((1, 256), device="cpu", dtype=torch.bfloat16)
    x[0, 0] = 0.125
    return list(map(F, layer(x).flatten().tolist()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", type=Path, default=Path(__file__).resolve().parents[2] / STUDY / "deliverable")
    args = parser.parse_args()
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "Set CUDA_VISIBLE_DEVICES to an empty string")
    import torch

    require(torch.version.cuda is None and torch.version.hip is None, "Use CPU-only PyTorch")
    torch.set_num_threads(1)
    result = {}
    symbols = ("expand", "fwht", "Packed", "quantize", "forward", "fold_pair", "lut4_h64_d64")
    for name in ("lut4.py", "runtime.py"):
        module, nodes, source = load_source(args.study, name, symbols)
        errors, observations, fingerprints = audit(torch, module)
        require(not module.triton, "Triton must be absent in the audit environment")
        result[name] = {"source": source, "oracle_max_abs": errors,
                        "observations": observations, "decode_tuple_sha256": fingerprints}
        perm = tuple((5 * i + 3) % 16 for i in range(16))
        perm_lut = tuple(GAUSSIAN[perm.index(i)] for i in range(16))
        reference = [ieee(v, *BF16) for v in GAUSSIAN]
        cpu_forward = forward_basis(torch, module, perm, perm_lut)
        errors["whole_cpu_forward_relabel_bf16_basis"] = str(maximum(cpu_forward, reference))
        require(cpu_forward == reference, "CPU forward failed the BF16 relabel oracle")
        if name == "runtime.py":
            lookup = pt_lookup(nodes["_level"])
            fused = nodes["lut4_h64_d64"]
            require("LUT" not in [arg.arg for arg in fused.args.args], "Fused LUT contract changed")
            source["lines"]["_level"] = nodes["_level"].lineno
            errors["fused_ptx_default_lut_all_16"] = str(maximum(lookup, GAUSSIAN))
            require(lookup == GAUSSIAN, "Fused PTX default lookup mismatch")
            # A valid fused dispatch shape is 16 x 256. A single basis input with
            # x[0]=1/8 reads the represented level from a constant-code first group.
            fused_basis = [ieee(lookup[i], *BF16) for i in perm]
            observations["fused_ptx_relabel_bf16_basis_gap"] = str(maximum(fused_basis, reference))
            observations["fused_ptx_relabel_mismatching_codes"] = sum(
                a != b for a, b in zip(fused_basis, reference, strict=True))
            i = max(range(16), key=lambda c: abs(fused_basis[c] - reference[c]))
            observations["fused_witness"] = {"code": i, "relabeled_code": perm[i],
                                             "exact_bf16": str(reference[i]),
                                             "modeled_fused_bf16": str(fused_basis[i])}
    defect = any(F(r["observations"]["gaussian_quantize_decode_oddness_gap"])
                 for r in result.values()) or bool(
                     F(result["runtime.py"]["observations"]["fused_ptx_relabel_bf16_basis_gap"]))
    print(json.dumps({"verdict": "DEFECT_FOUND" if defect else "PASS",
                      "torch": torch.__version__, "accelerator_build": False,
                      "sources": result}, indent=2, sort_keys=True))
    return 1 if defect else 0


if __name__ == "__main__":
    raise SystemExit(main())
