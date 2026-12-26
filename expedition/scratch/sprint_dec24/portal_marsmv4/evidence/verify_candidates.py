"""Exercise the five PI-review candidates with generated CPU inputs."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
os.environ.update(CUDA_VISIBLE_DEVICES="", HIP_VISIBLE_DEVICES="", OMP_NUM_THREADS="1")
INITIAL = "...........................OX......XO..........................."
BLACK = (1 << 28) | (1 << 35)
WHITE = (1 << 27) | (1 << 36)
LEGAL = (1 << 19) | (1 << 26) | (1 << 37) | (1 << 44)
PROBE = struct.pack("<4QfBB2x65f4x", BLACK, WHITE, LEGAL, LEGAL, 0.25, 19, 60,
                    *([0.0] * 65))
CHECKPOINT = struct.pack("<4I", 0x474D4F4C, 4, 32666, 11 | (3 << 8) | (6 << 16) | (4 << 24))
CHECKPOINT += bytes(32666 * 4)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


@contextmanager
def memory_input(name, data):
    fd = os.memfd_create(name, flags=os.MFD_CLOEXEC)
    try:
        require(os.write(fd, data) == len(data), f"short write: {name}")
        os.lseek(fd, 0, os.SEEK_SET)
        yield fd, f"/proc/self/fd/{fd}"
    finally:
        os.close(fd)


def run(binary, *args, pass_fds=()):
    p = subprocess.run([str(BUILD / binary), *map(str, args)], cwd=HERE.parent,
                       capture_output=True, text=True, pass_fds=pass_fds, check=False, timeout=30)
    return p.returncode, p.stdout, p.stderr


def parse_board_status(stdout):
    return next(s.strip() for s in stdout.splitlines() if "| Turn:" in s)


def verify_native():
    for mode in ("parity", "decay"):
        before = run("oracle-upstream", mode)
        after = run("oracle-all", mode)
        require(before[0] == 1 and after[0] == 0,
                f"{mode}: before/after mismatch: {before!r} {after!r}")
        print(f"{mode} native before={before[0]} after={after[0]}")
        for result in (before, after):
            for line in result[1].splitlines():
                if line.startswith(("INT8 oracle", "zero gradient", "nonzero gradient")):
                    print(" ", line)
    before = run("oracle-upstream", "audit")
    after = run("oracle-all", "audit")
    require(before[0] == after[0] == 0 and before[1] == after[1], f"Audit changed: {before!r} {after!r}")
    print("native reusable operator audit: identical before/after")


def verify_cli():
    with memory_input("synthetic-checkpoint", CHECKPOINT) as (ckfd, ckpath):
        for name in ("cli-upstream", "cli-turn", "cli-all"):
            white = run(name, "eval", "--turn", "W", "--ckpt", ckpath, pass_fds=(ckfd,))
            explicit = run(name, "eval", "--turn", "W", "--board", INITIAL, "--ckpt", ckpath, pass_fds=(ckfd,))
            black = run(name, "eval", "--turn", "B", "--ckpt", ckpath, pass_fds=(ckfd,))
            require(white[0] == explicit[0] == black[0] == 0, f"eval failed: {name}")
            implicit_status = parse_board_status(white[1])
            explicit_status = parse_board_status(explicit[1])
            require(implicit_status.endswith("Black(X)" if name == "cli-upstream" else "White(O)"),
                    f"wrong implicit turn: {name} {implicit_status}")
            require(explicit_status.endswith("White(O)") and parse_board_status(black[1]).endswith("Black(X)"),
                    f"explicit board or default black changed: {name}")
            if name != "cli-upstream":
                best = lambda lines: next(line for line in lines.splitlines() if line.startswith("Best move:"))
                require(best(white[1]) == best(explicit[1]), f"white board changed: {name}")
            print(f"{name} implicit White: {implicit_status}")

        for count in (0, 1):
            data = struct.pack("<4I", 0, 0, count, 304) + PROBE * count
            with memory_input("synthetic-probe", data) as (pfd, ppath):
                for name in ("cli-upstream", "cli-empty", "cli-all"):
                    rc, stdout, stderr = run(name, "bench", "--iters", 2, "--ckpt", ckpath,
                                             "--probe", ppath, pass_fds=(ckfd, pfd))
                    if count == 0 and name != "cli-upstream":
                        require(rc == 1 and "No probe positions" in stderr and not stdout,
                                f"empty probe accepted by {name}: {rc} {stdout} {stderr}")
                    else:
                        require(rc == 0 and f"Probe-{count}" in stdout, f"bench failed: {name}")
                        has_nan = bool(re.search(r"\bnan\b", stdout, flags=re.I))
                        require(has_nan == (count == 0), f"wrong NaN scope: {name}")
                    print(f"{name} {count}-position bench rc={rc}")

        for name in ("cli-upstream", "cli-all"):
            rc, stdout, stderr = run(name, "test", "--ckpt", ckpath, "--probe", "/dev/null-synthetic-probe",
                                     pass_fds=(ckfd,))
            require(rc == 0 and "ALL PASS" in stdout and "skipped" in stdout,
                    f"normal CPU test build failed: {name} {stderr} {stdout}")
            print(f"{name} built-in test gates 1–4 PASS on initialized test fixture; packaged probe absent")


def verify_trainer_plan():
    for count, batch, accepted in ((0, 32, False), (499, 32, False), (500, 32, False),
                                   (531, 32, False), (532, 32, True), (1523, 1024, False),
                                   (1524, 1024, True), (680608, 1024, True), (690000, 128, True)):
        base = run("preflight-upstream", count, batch)
        fixed = run("preflight-batch", count, batch)
        require(base[0] == 0, f"upstream extract failed: {base}")
        if accepted:
            require(base == fixed, f"supported sampler config changed: {count} {batch}")
        else:
            require(fixed[0] == 1 and "needs a full batch" in fixed[2] and not fixed[1],
                    f"invalid sampler domain accepted: {count} {batch}")
        print(f"training split rows={count} batch={batch} upstream={base[1].strip()} patched_rc={fixed[0]}")


print(f"Python isolated={sys.flags.isolated} optimize={sys.flags.optimize} "
      f"dont_write_bytecode={sys.dont_write_bytecode} warnoptions={sys.warnoptions}")
verify_native()
verify_cli()
verify_trainer_plan()
print("R4 CPU candidate checks PASS")
