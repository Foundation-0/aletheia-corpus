#!/usr/bin/env python3
"""Full reproduction: theory checks, coupled benchmark with 2x grid refinement, independent verification.
python3 -I -B run_all.py [--keep]   exit 0 iff every stage passes. Fresh results go to a temporary directory
and are compared with the shipped JSON; --keep overwrites the shipped results instead."""
import json, os, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))


def same(a, b, tol=1e-7):
    if isinstance(a, dict): return isinstance(b, dict) and a.keys() == b.keys() and all(same(a[k], b[k], tol) for k in a)
    if isinstance(a, list): return isinstance(b, list) and len(a) == len(b) and all(same(x, y, tol) for x, y in zip(a, b))
    if isinstance(a, bool) or not isinstance(a, (int, float)) or b is None: return a == b
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def main():
    t0 = time.time(); ok = True; keep = "--keep" in sys.argv
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    with tempfile.TemporaryDirectory() as tmp:
        out = HERE if keep else tmp
        f = lambda n: os.path.join(out, n)
        for cmd in (["second_law_icp_theory.py", f("theory_results.json")], ["coupled_oaro_zld_solver.py", out],
                    ["independent_thermo_verifier.py", f("profiles.json"), f("verification_results.json")]):
            t = time.time(); print(f"\n=== {cmd[0]}", flush=True)
            r = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, cmd[0])] + cmd[1:], env=env)
            ok &= r.returncode == 0; print(f"=== exit {r.returncode} in {time.time() - t:.1f} s", flush=True)
        if not keep:
            for n in ("theory_results.json", "benchmark_results.json", "profiles.json"):
                g = same(json.load(open(f(n))), json.load(open(os.path.join(HERE, n)))); ok &= g
                print(f"shipped {n} reproduced: {g}")
    left = [d for d, _, _ in os.walk(HERE) if d.endswith("__pycache__")]; ok &= not left
    print(f"\nALL {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s; __pycache__ directories: {len(left)}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
