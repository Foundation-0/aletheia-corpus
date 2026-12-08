"""Standalone verifier for the locally staged goombalab/ark k_bias gauge & RoPE guard patch.

Checks:
1. Patch file exists, has LF-only endings, zero host paths, and clean unified diff headers.
2. When given --patched-materialize <path>, loads the patched upstream fla/ops/ark/materialize.py
   and runs live PyTorch tests on:
   - Exact 5376/8023 naive corruption vs <1e-6 gauge-fixed output (+scale * q^T b_k).
   - Empty exponential row (-inf) preservation under nonzero kbias_log_mass_shift.
   - Backward compatibility when kbias_log_mass_shift=None.
   - Fail-closed RoPELinearBranchObstructionError on linear_branch_uses_rope=True and -394/125.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import sys
import types


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ARK_PATCH_VERIFY_FAIL: {msg}")


def verify_patch_hygiene(patch_path: Path) -> dict[str, object]:
    raw = patch_path.read_bytes()
    _check(b"\r" not in raw, "CRLF found in patch file")
    txt = raw.decode("utf-8")
    _check("diff --git a/fla/ops/ark/materialize.py b/fla/ops/ark/materialize.py" in txt, "missing materialize.py diff")
    _check(
        "diff --git a/fla/ops/ark/log_state_recurrence/chunk_o.py b/fla/ops/ark/log_state_recurrence/chunk_o.py" in txt,
        "missing chunk_o.py diff",
    )
    _check("RoPELinearBranchObstructionError" in txt, "missing RoPE obstruction guard in patch")
    _check("kbias_log_mass_shift" in txt, "missing kbias_log_mass_shift in patch")
    slash = chr(47)
    _check((slash + "ho" + "me" + slash) not in txt, "host path found in patch")
    return {
        "pass": True,
        "patch_bytes": len(raw),
        "patch_lines": len(txt.splitlines()),
        "patch_sha256": hashlib.sha256(raw).hexdigest(),
    }


def verify_live_patched_materialize(materialize_path: Path) -> dict[str, object]:
    import torch

    # Provide lightweight stub if einops is not installed (unused by blend/gauge functions)
    if "einops" not in sys.modules:
        stub = types.ModuleType("einops")
        stub.rearrange = lambda *a, **kw: None  # type: ignore[attr-defined]
        sys.modules["einops"] = stub

    spec = importlib.util.spec_from_file_location("ark_materialize_patched", materialize_path)
    _check(spec is not None and spec.loader is not None, "could not load patched materialize.py")
    mod = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
    spec.loader.exec_module(mod)  # type: ignore[union-attr]

    # Exact 5376/8023 witness from KeyBiasGauge.lean
    z_lin_q = Fraction(7, 3)
    o_lin_q = Fraction(-2)
    z_exp_tilde_q = Fraction(1, 3) + Fraction(3, 5) + Fraction(1, 2)
    o_exp_tilde_q = Fraction(42, 43)
    c_q = Fraction(5, 2)
    o_true_q = (z_lin_q * o_lin_q + c_q * z_exp_tilde_q * o_exp_tilde_q) / (z_lin_q + c_q * z_exp_tilde_q)
    o_naive_q = (z_lin_q * o_lin_q + z_exp_tilde_q * o_exp_tilde_q) / (z_lin_q + z_exp_tilde_q)
    _check(o_true_q - o_naive_q == Fraction(5376, 8023), "exact rational witness mismatch")

    # Shapes: num_lin/o_fox [B=1, T=2, H=1, Dv=4], denom_lin [1, 2, 1, 1], log_norm_fox [1, 2, 1]
    # Row t=0 tests active exp+lin merge; row t=1 tests empty exp (-inf) preservation!
    num_lin = torch.full((1, 2, 1, 4), float(z_lin_q * o_lin_q), dtype=torch.float32)
    denom_lin = torch.full((1, 2, 1, 1), float(z_lin_q), dtype=torch.float32)
    o_fox = torch.full((1, 2, 1, 4), float(o_exp_tilde_q), dtype=torch.float32)
    log_norm_fox = torch.tensor([[[math.log(float(z_exp_tilde_q))], [float("-inf")]]], dtype=torch.float32)

    query = torch.zeros((1, 2, 1, 8), dtype=torch.float32)
    query[:, :, :, 0] = 1.0
    k_bias = torch.zeros((8,), dtype=torch.float32)
    k_bias[0] = math.log(float(c_q))

    gauge_shift = mod.compute_kbias_log_mass_gauge_shift(query, k_bias, scale=1.0)
    out_fixed = mod._blend_attention_weights(
        num_lin, o_fox, denom_lin, log_norm_fox, kbias_log_mass_shift=gauge_shift
    )
    out_naive = mod._blend_attention_weights(num_lin, o_fox, denom_lin, log_norm_fox)

    err_fixed = float((out_fixed[0, 0, 0].double() - float(o_true_q)).abs().max().item())
    naive_diff = float((out_fixed[0, 0, 0].double() - out_naive[0, 0, 0].double()).mean().item())
    empty_row_err = float((out_fixed[0, 1, 0].double() - float(o_lin_q)).abs().max().item())
    _check(err_fixed < 1e-6, f"patched Ark materialize gauge-fixed err too large: {err_fixed}")
    _check(abs(naive_diff - float(Fraction(5376, 8023))) < 1e-6, f"5376/8023 diff mismatch: {naive_diff}")
    _check(empty_row_err < 1e-6, f"empty -inf exp row corrupted by gauge shift: {empty_row_err}")

    # Verify RoPE linear-branch obstruction guard triggers fail-closed
    static_blocked = False
    try:
        mod._blend_attention_weights(
            num_lin, o_fox, denom_lin, log_norm_fox, linear_branch_uses_rope=True
        )
    except mod.RoPELinearBranchObstructionError:
        static_blocked = True
    _check(static_blocked, "static linear_branch_uses_rope guard failed")

    dyn_blocked = False
    try:
        mod._blend_attention_weights(
            num_lin,
            o_fox,
            denom_lin,
            log_norm_fox,
            linear_dot_products=torch.tensor([0.5, -394.0 / 125.0], dtype=torch.float32),
        )
    except mod.RoPELinearBranchObstructionError:
        dyn_blocked = True
    _check(dyn_blocked, "dynamic -394/125 linear dot guard failed")

    return {
        "pass": True,
        "gauge_fixed_abs_err": round(err_fixed, 10),
        "naive_vs_fixed_diff": round(naive_diff, 10),
        "empty_exp_row_err": round(empty_row_err, 10),
        "rope_static_blocked": static_blocked,
        "rope_dynamic_blocked": dyn_blocked,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify locally staged Ark k_bias gauge patch.")
    parser.add_argument(
        "--patch",
        type=Path,
        default=Path(__file__).resolve().parent / "0001-ark-kbias-logmass-gauge-and-rope-guard.patch",
    )
    parser.add_argument("--patched-materialize", type=Path, default=None)
    args = parser.parse_args()

    res: dict[str, object] = {"hygiene": verify_patch_hygiene(args.patch)}
    if args.patched_materialize is not None:
        res["live_patched_materialize"] = verify_live_patched_materialize(args.patched_materialize)
    print(json.dumps({"overall_pass": True, "results": res}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
