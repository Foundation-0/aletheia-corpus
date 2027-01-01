"""Deterministic CPU verification for Disc.cos_sin overflow and non-finite guards."""

import math
import subprocess
import sys
import types

import torch


def _load_covers(repo_root: str):
    for name in list(sys.modules):
        if name == "nsorbit" or name.startswith("nsorbit."):
            del sys.modules[name]
    flint_stub = types.ModuleType("flint")
    flint_stub.ctx = None
    sys.modules["flint"] = flint_stub
    cert_dir = f"{repo_root}/certificate"
    sys.path.insert(0, cert_dir)
    try:
        from nsorbit.arith import range_monitor_torch as monitor
        from nsorbit.holds.covers import Disc
        return monitor, Disc
    finally:
        sys.path.remove(cert_dir)


def _check_all(label: str, repo_root: str, expect_guarded: bool) -> list[str]:
    monitor, Disc = _load_covers(repo_root)
    failures: list[str] = []
    cases = [
        ("normal", 0.5 + 0.1j, 1e-6),
        ("zero", 0.0 + 0.0j, 0.0),
        ("neg_imag", -1.25 - 2.5j, 1e-4),
        ("large_imag_710", 0.0 + 710.0j, 0.0),
        ("overflow_imag_711", 0.0 + 711.0j, 0.0),
        ("overflow_imag_709_rad2", 0.0 + 709.0j, 2.0),
        ("inf_real_rad0", float("inf") + 0j, 0.0),
        ("inf_imag_rad0", 0.0 + float("inf") * 1j, 0.0),
        ("nan_rad0", float("nan") + 0j, 0.0),
        ("rad_inf", 0.5 + 0.0j, float("inf")),
        ("rad_nan", 0.5 + 0.0j, float("nan")),
        ("large_real_1e65", 1e65 + 0j, 0.0),
    ]
    with monitor.state(False, False):
        for name, c_val, r_val in cases:
            c = torch.tensor([c_val], dtype=torch.complex128)
            r = torch.tensor([r_val], dtype=torch.float64)
            d = Disc(c, r)
            ops_before = monitor._ops[0]
            dc, ds = d.cos_sin()
            cs_ops = monitor._ops[0] - ops_before
            cc, cr = dc.centre.item(), dc.radius.item()
            sc, sr = ds.centre.item(), ds.radius.item()
            is_bad_case = name in {
                "overflow_imag_711",
                "overflow_imag_709_rad2",
                "inf_real_rad0",
                "inf_imag_rad0",
                "nan_rad0",
                "rad_inf",
                "rad_nan",
                "large_real_1e65",
            }
            if expect_guarded:
                if cs_ops != 3:
                    failures.append(f"{label}/{name}: expected cs_ops=3 got {cs_ops}")
                if is_bad_case:
                    if not (cc == 0j and math.isinf(cr) and sc == 0j and math.isinf(sr)):
                        failures.append(
                            f"{label}/{name}: expected (0, inf) got cos=({cc},{cr}) sin=({sc},{sr})"
                        )
                else:
                    if not (math.isfinite(cc.real) and math.isfinite(cc.imag) and math.isfinite(cr)):
                        failures.append(f"{label}/{name}: finite case produced non-finite cos")
                    if not (math.isfinite(sc.real) and math.isfinite(sc.imag) and math.isfinite(sr)):
                        failures.append(f"{label}/{name}: finite case produced non-finite sin")
            print(
                f"{label} {name}: cs_ops={cs_ops} "
                f"cos_fin={math.isfinite(cc.real) and math.isfinite(cc.imag)} cos_r={cr:.3g} "
                f"sin_fin={math.isfinite(sc.real) and math.isfinite(sc.imag)} sin_r={sr:.3g}"
            )
    return failures


def _check_normal_parity(unpatched: str, patched: str) -> list[str]:
    failures: list[str] = []
    m_old, D_old = _load_covers(unpatched)
    with m_old.state(False, False):
        pts = torch.tensor(
            [0.0 + 0j, 0.5 + 0.1j, -1.25 - 2.5j, 0.0 + 710.0j, 1e10 + 0j],
            dtype=torch.complex128,
        )
        rads = torch.tensor([0.0, 1e-6, 1e-4, 0.0, 0.0], dtype=torch.float64)
        c_old, s_old = D_old(pts, rads).cos_sin()
        out_old = (c_old.centre.clone(), c_old.radius.clone(), s_old.centre.clone(), s_old.radius.clone())
    m_new, D_new = _load_covers(patched)
    with m_new.state(False, False):
        c_new, s_new = D_new(pts, rads).cos_sin()
        out_new = (c_new.centre.clone(), c_new.radius.clone(), s_new.centre.clone(), s_new.radius.clone())
    labels = ("cos.centre", "cos.radius", "sin.centre", "sin.radius")
    for name, a, b in zip(labels, out_old, out_new):
        if not torch.equal(a, b):
            failures.append(f"parity mismatch on {name}")
    print("normal_parity:", "BIT_EXACT" if not failures else "FAIL")
    return failures


def main() -> int:
    unpatched = sys.argv[1]
    patched = sys.argv[2]
    print("--- BEFORE ---")
    _check_all("BEFORE", unpatched, expect_guarded=False)
    print("--- AFTER ---")
    fails = _check_all("AFTER", patched, expect_guarded=True)
    fails.extend(_check_normal_parity(unpatched, patched))
    print(f"failures={len(fails)}")
    for f in fails:
        print("FAIL:", f)
    return 0 if not fails else 1


if __name__ == "__main__":
    raise SystemExit(main())
