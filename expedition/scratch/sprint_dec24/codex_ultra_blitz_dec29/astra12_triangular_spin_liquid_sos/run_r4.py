"""Execute all verification modes. Elapsed times and sampled RSS stay out of the proof."""

from pathlib import Path
import os, time, subprocess, hashlib, resource

root = Path(__file__).resolve().parent
os.chdir(root)
out = root / "r4"
out.mkdir(exist_ok=True)
env = dict(
    os.environ,
    CUDA_VISIBLE_DEVICES="",
    OMP_NUM_THREADS="4",
    OPENBLAS_NUM_THREADS="4",
    MKL_NUM_THREADS="4",
)
modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]


def tree(pid, seen):
    if pid in seen:
        return 0
    seen.add(pid)
    d = Path("/proc") / str(pid)
    try:
        s = (d / "status").read_text().splitlines()
        total = sum(int(x.split()[1]) for x in s if x.startswith("VmRSS:"))
        for f in (d / "task").glob("*/children"):
            for t in f.read_text().split():
                total += tree(int(t), seen)
        return total
    except (FileNotFoundError, ProcessLookupError):
        return 0


def go(script, tag):
    expect = None
    for i, flags in enumerate(modes):
        t = time.monotonic_ns()
        fn = out / (tag + str(i) + ".out")
        err = fn.with_suffix(".err")
        cmd = ["python3", *flags, script]
        print("RUN", " ".join(cmd), flush=True)
        with fn.open("wb") as f, err.open("wb") as e:
            p = subprocess.Popen(cmd, stdout=f, stderr=e, env=env)
            peak = 0
            while p.poll() is None:
                peak = max(peak, tree(p.pid, set()))
                try:
                    p.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    pass
        data = fn.read_bytes()
        print(
            "rc",
            p.returncode,
            "stdout",
            len(data),
            "sha256",
            hashlib.sha256(data).hexdigest(),
            "stderr",
            err.stat().st_size,
            "wall_ms",
            (time.monotonic_ns() - t) // 1000000,
            "sampled_tree_RSS_KiB",
            peak,
            flush=True,
        )
        if p.returncode or err.stat().st_size or b"PASS" not in data or peak > 4194304:
            raise RuntimeError(tag + str(i))
        if expect is not None and data != expect:
            raise RuntimeError("stdout differs")
        expect = data
    print(tag, "byte-identical PASS", flush=True)


go("verify_handoff.py", "handoff")
go("verify_triangular_exact.py", "main")
print(
    "Maximum single child RSS KiB",
    resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
)
