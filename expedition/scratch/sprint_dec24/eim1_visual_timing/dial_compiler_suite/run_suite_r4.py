#!/usr/bin/env python3
"""Master verification driver. Runs every step in three interpreter modes and requires byte-identical stdout, builds and runs the C++
tests, compares C++ with Python, and checks the Lean file under a hard 200 MiB / 5 s limit. Writes nothing outside a temp directory.

  $HOME/.venvs/aletheia-gpu/bin/python3 -I -B run_suite_r4.py [JOBS]        JOBS parallel processes, default 4; output does not depend on it
"""
import ast, glob, hashlib, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
STEPS = (("0 calibration gate", "copy_engine_calibrator.py", "selftest"), ("1 schedule compiler", "dial_compiler.py", "selftest"),
         ("5 bank-stride lint", "bank_stride_lint.py", "selftest"), ("6 wire codec", "event_wire_codec.py", "selftest"),
         ("7 credit arbiter", "sim_credit_arbiter.py"), ("B multipliers", "compute_multipliers.py"))
GXX = ("g++", "-std=c++20", "-O2", "-Wall", "-Wextra", "-Wconversion", "-Werror")
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean")
SV_TOOLS = ("verilator", "iverilog", "vcs", "xsim", "vsim", "xrun", "slang", "yosys")
ENV = {**os.environ, "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}


def run(cmd, **k):
    return subprocess.run(cmd, capture_output=True, cwd=HERE, env=ENV, timeout=600, **k)


def fail(what, p=None):
    print("FAIL", what)
    if p is not None:
        print((p.stdout + p.stderr).decode(errors="replace")[-3000:])
    sys.exit(1)


def checks_in(out, what):
    n = re.search(rb"ALL (\d+) CHECKS PASSED\n\Z", out)
    if not n:
        fail(f"{what}: no pass line")
    return int(n[1])


def report(step, out):
    n = checks_in(out, step)
    print(f"ok   step {step:<22} {n:>3} checks  sha256 {hashlib.sha256(out).hexdigest()[:16]}")
    return n


def main():
    print("DIAL COMPILER SUITE: every result is about an exact model; no hardware was timed")
    total, files = 0, sorted(glob.glob(os.path.join(HERE, "*.py")))
    bare = []
    for f in files:
        with open(f, encoding="utf8") as h:
            bare += [f"{os.path.basename(f)}:{x.lineno}" for x in ast.walk(ast.parse(h.read())) if isinstance(x, ast.Assert)]
    if bare:
        fail(f"assert statements: {bare}")
    print(f"ok   no assert statements in {len(files)} Python files")

    with tempfile.TemporaryDirectory() as tmp:
        exe = {}
        for t in ("verifier", "telemetry"):
            exe[t] = os.path.join(tmp, t)
            p = run([*GXX, f"test_dial_{t}.cpp", "-o", exe[t]])
            if p.returncode or p.stderr:
                fail(f"compile {t}", p)
        print("ok   C++20 builds clean:", " ".join(GXX))
        jobs = [(name, [sys.executable, *mode, *cmd]) for name, *cmd in (*STEPS, ("2 C++/Python parity", "cpp_parity.py", exe["verifier"])) for mode in MODES]
        with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
            done = list(pool.map(lambda j: (j[0], run(j[1])), jobs))
        for name in dict.fromkeys(n for n, _ in done):
            ps = [p for n, p in done if n == name]
            for mode, p in zip(MODES, ps):
                if p.returncode or p.stderr:
                    fail(f"{name} {' '.join(mode)}", p)
            if len({p.stdout for p in ps}) != 1:
                fail(f"{name}: stdout differs between modes")
            total += report(name, ps[0].stdout)
        for name, t in (("2 C++ verifier", "verifier"), ("3 C++ telemetry", "telemetry")):
            p = run([exe[t]])
            if p.returncode or p.stderr:
                fail(name, p)
            total += report(name, p.stdout)
    print("ok   all Python steps byte-identical in modes:", " | ".join(" ".join(m) for m in MODES))

    if os.path.exists(LEAN) and shutil.which("systemd-run"):
        p = run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=200M", "-p", "MemorySwapMax=0", "timeout", "5", LEAN, "-j1", "DialScheduleCert.lean"])
        text = p.stdout.decode()
        if p.returncode or "sorry" in text or "warning" in text or text.count("depends on axioms: [propext, Classical.choice, Quot.sound]") != 4:
            fail("Lean", p)
        print("ok   step 4 Lean 4.37.1: DialScheduleCert.lean accepted, no sorry, standard axioms only (cgroup cap 200 MiB, 5 s)")
    else:
        print("SKIP step 4 Lean: NOT CHECKED here (needs Lean 4.37.1 and systemd-run)")
    tools = [t for t in SV_TOOLS if shutil.which(t)]
    print("NOTE step 7 SystemVerilog: NOT simulated or synthesized;", f"found {tools} but no run is wired up" if tools else "no SV tool is installed")
    print(f"SUITE PASSED: {total} checks")
    return 0


if __name__ == "__main__":
    sys.exit(main())
