"""Deterministic CPU verification for Disc.__init__ non-finite sentinel guard."""

import math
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


def _run_suite(label: str, repo_root: str, expect_guarded: bool) -> list[str]:
    monitor, Disc = _load_covers(repo_root)
    failures: list[str] = []
    cases = [
        ("zero_inv", 0.0 + 0.0j, 0.0, "inv"),
        ("inf_imag_inv", 0.0 + float("inf") * 1j, 0.0, "inv"),
        ("nan_inv", float("nan") + 0.0j, 0.0, "inv"),
        ("nan_sqrt", float("nan") + 0.0j, 0.0, "sqrt"),
        ("rad_nan_upper", 0.5 + 0.0j, float("nan"), "upper"),
        ("rad_nan_ellipse", 0.5 + 0.0j, float("nan"), "ellipse"),
        ("scalar_rad_inf", 0.5 + 0.0j, float("inf"), "self"),
        ("normal_inv", 0.5 + 0.1j, 1e-6, "inv"),
        ("big_1e200_sqrt", 1e200 + 0.0j, 0.0, "sqrt"),
    ]
    with monitor.state(False, False):
        for name, c_val, r_val, op in cases:
            c = torch.tensor([c_val], dtype=torch.complex128)
            r = r_val if name == "scalar_rad_inf" else torch.tensor([r_val], dtype=torch.float64)
            ops_before = monitor._ops[0]
            d = Disc(c, r)
            init_ops = monitor._ops[0] - ops_before
            is_bad = name not in {"normal_inv", "big_1e200_sqrt"}
            if op == "self":
                cc, cr = d.centre.item(), d.radius.item()
                if expect_guarded and not (cc == 0j and math.isinf(cr)):
                    failures.append(f"{label}/{name}: expected (0, inf) got ({cc}, {cr})")
                print(f"{label} {name}: init_ops={init_ops} c={cc!r} r={cr!r}")
            elif op in ("inv", "sqrt"):
                out = d.inv() if op == "inv" else d.sqrt()
                cc, cr = out.centre.item(), out.radius.item()
                if expect_guarded:
                    if init_ops != 1:
                        failures.append(f"{label}/{name}: expected init_ops=1 got {init_ops}")
                    if is_bad and not (cc == 0j and math.isinf(cr)):
                        failures.append(f"{label}/{name}: expected (0, inf) got ({cc}, {cr})")
                    if (not is_bad) and not (math.isfinite(cc.real) and math.isfinite(cc.imag) and math.isfinite(cr)):
                        failures.append(f"{label}/{name}: expected finite got ({cc}, {cr})")
                print(f"{label} {name}: init_ops={init_ops} c={cc!r} r={cr!r}")
            else:
                val = (d.upper() if op == "upper" else d.ellipse()).item()
                if expect_guarded and not math.isinf(val):
                    failures.append(f"{label}/{name}: expected inf got {val}")
                print(f"{label} {name}: init_ops={init_ops} val={val!r}")
    return failures


def _check_normal_parity(unpatched: str, patched: str) -> list[str]:
    failures: list[str] = []
    pts = torch.tensor(
        [0.0 + 0j, 0.5 + 0.1j, -1.25 - 2.5j, 1e10 + 0j, 1e200 + 0j],
        dtype=torch.complex128,
    )
    rads = torch.tensor([0.0, 1e-6, 1e-4, 0.0, 0.0], dtype=torch.float64)
    m_old, D_old = _load_covers(unpatched)
    with m_old.state(False, False):
        d_old = D_old(pts, rads)
        old_pair = (d_old.centre.clone(), d_old.radius.clone())
        old_up, old_el = d_old.upper().clone(), d_old.ellipse().clone()
    m_new, D_new = _load_covers(patched)
    with m_new.state(False, False):
        d_new = D_new(pts, rads)
        new_pair = (d_new.centre.clone(), d_new.radius.clone())
        new_up, new_el = d_new.upper().clone(), d_new.ellipse().clone()
    for name, a, b in (
        ("centre", old_pair[0], new_pair[0]),
        ("radius", old_pair[1], new_pair[1]),
        ("upper", old_up, new_up),
        ("ellipse", old_el, new_el),
    ):
        if not torch.equal(a, b):
            failures.append(f"parity mismatch on {name}")
    print("normal_parity:", "BIT_EXACT" if not failures else "FAIL")
    return failures


def main() -> int:
    unpatched, patched = sys.argv[1], sys.argv[2]
    print("--- BEFORE ---")
    _run_suite("BEFORE", unpatched, expect_guarded=False)
    print("--- AFTER ---")
    fails = _run_suite("AFTER", patched, expect_guarded=True)
    fails.extend(_check_normal_parity(unpatched, patched))
    print(f"failures={len(fails)}")
    for f in fails:
        print("FAIL:", f)
    return 0 if not fails else 1


if __name__ == "__main__":
    raise SystemExit(main())
