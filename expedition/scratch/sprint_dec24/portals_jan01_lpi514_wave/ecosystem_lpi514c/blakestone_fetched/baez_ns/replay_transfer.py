#!/usr/bin/env python3
"""Verify source provenance, rebuild the selected OpenAI Lean imports and
check the downstream theorems. See UPSTREAM.md for prerequisites and scope.

No network download is made by this program. Use a clean checkout and
an installed, pinned Lean with Mathlib and its dependencies already built.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
RELEASE = "a2bbc6fd79ca59f967fa6599169d1e688ca75185"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "5045d0056413266e57c625dcd7c365b10e377c52"
NS = "OAI.MathematicalPhysics.NavierStokes."
RP = NS + "ReturningProfiles."
CT = RP + "CubeTransfer."

PROJECT = ("Simultaneous", "UniformReturn", "PhysicalInput",
           "DyadicLaunch", "ReturnDivergence", "PathUnique", "WallComparison",
           "WallPaths", "WallLaws", "WallTransfer", "WallLoss", "CubeFlow",
           "Sampling")
IMPORT = re.compile(r"^(?:(?:public|meta|private) +)*import +(?:all +)?(OAI\.[^\s]+)", re.M)
RUNS = [
    ("Sampling,PathUnique,DyadicLaunch,Simultaneous", CT + "failure_of_stable",
     CT + "PositiveFailure.not_ae", CT + "PositiveFailure.unforced", CT + "draw_probability",
     CT + "maximal_of_smooth",
     CT + "smooth_of_physical", CT + "uniform_of_stable",
     CT + "dense_smooth_launches", CT + "physical_of_uniform",
     "CubePreparation.prepare", "Simultaneous.joint_target", "Simultaneous.every_interval")
]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def output(*args):
    return subprocess.check_output(args, text=True, encoding="utf8").strip()


def rel(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def source_graph(oai):
    require(output("git", "-C", oai, "rev-parse", "HEAD") == RELEASE,
            "wrong openai/math revision")
    tree = output("git", "-C", oai, "ls-tree", "-r", RELEASE, "--",
                  "lean/OAI", "lean/lake-manifest.json", "lean/lean-toolchain")
    blob_ids = {}
    for line in tree.splitlines():
        meta, path = line.split("\t", 1)
        blob_ids[path] = meta.split()[2]

    def check(name):
        data = (oai / name).read_bytes()
        obj = b"blob " + str(len(data)).encode() + b"\x00" + data
        require(hashlib.sha1(obj).hexdigest() == blob_ids[name],
                f"source mismatch: {name} (check line endings)")
        return data

    pkg = json.loads(check("lean/lake-manifest.json"))["packages"]
    require([p["rev"] for p in pkg if p["name"] == "mathlib"] == [MATHLIB],
            "unexpected Mathlib revision")
    require(check("lean/lean-toolchain").strip() == b"leanprover/lean4:v4.34.1",
            "unexpected Lean toolchain")
    project = PROJECT
    todo = [name for mod in project for name in
            IMPORT.findall((HERE / (mod + ".lean")).read_text(encoding="utf8"))]
    graph = {}
    count = 0
    hashes = {}
    while todo:
        mod = todo.pop()
        if mod in graph:
            continue
        path = "lean/" + rel(mod, ".lean").as_posix()
        data = check(path)
        hashes[path] = hashlib.sha256(data).hexdigest()
        count += len(data)
        graph[mod] = set(IMPORT.findall(data.decode("utf8")))
        todo.extend(graph[mod])
    for name in project:
        f = HERE / (name + ".lean")
        require(set(IMPORT.findall(f.read_text(encoding="utf8"))) <= set(graph),
                "missing OAI import in " + name)
    manifest = "".join(hashes[x] + "  " + x + "\n" for x in sorted(hashes))
    digest = hashlib.sha256(manifest.encode()).hexdigest()
    print(f"OpenAI Lean sources: {len(graph)}, {count} bytes")
    print("Sorted source manifest SHA-256:", digest, flush=True)
    require(digest == "aeeedb0d9517d596432283b8f7e44904430c798b27dc213f5f4a1a7a54850ad5", "wrong bridge source manifest")
    return graph


def compile_upstream(lean, oai, build, env, graph, n, resume):
    trace = build / "built.txt"
    if resume:
        require(trace.is_file(), "missing build journal")
        done = set(trace.read_text().splitlines())
        require(done <= set(graph) and all((build / rel(m, ".olean")).is_file()
                                           and graph[m] <= done for m in done),
                "invalid partial build")
    else:
        require(not any(build.iterdir()), "choose an empty build directory")
        done = set()
    work = set(graph) - done
    running = {}
    start = time.monotonic()

    def compile_one(name):
        dest = build / rel(name, ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-j1", "-DautoImplicit=false", "-R", ".",
                        "-o", dest, rel(name, ".lean")],
                       env=env, cwd=oai / "lean", check=True)
        require(dest.is_file(), f"missing output for {name}")

    with ThreadPoolExecutor(max_workers=n) as jobs, trace.open("a") as log:
        while work or running:
            for m in sorted(k for k in work if graph[k] <= done):
                if len(running) >= n:
                    break
                work.remove(m)
                running[jobs.submit(compile_one, m)] = m
            require(running, "unsatisfied dependencies")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in finished:
                job.result()
                name = running.pop(job)
                log.write(name + "\n")
                log.flush()
                done.add(name)
                if len(done) % 50 == 0 or len(done) == len(graph):
                    print(len(done), "/", len(graph), f"{time.monotonic()-start:.0f}s",
                          flush=True)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("openai", type=Path, help="root of pinned openai/math checkout")
    a.add_argument("--mathlib", type=Path, help="root of built Mathlib checkout")
    a.add_argument("--lean", default="lean", help="Lean binary (absolute path or on PATH)")
    a.add_argument("--build", type=Path, help="separate empty output directory")
    a.add_argument("--audit-only", action="store_true", help="only verify OpenAI sources")
    a.add_argument("--jobs", type=int, default=1, help="concurrent upstream workers")
    a.add_argument("--resume", action="store_true",
                   help="trust existing products from an interrupted run")
    a.add_argument("--kernels", action="store_true",
                   help="also run a fresh kernel replay of twelve selected roots")
    args = a.parse_args()
    oai = args.openai.resolve()
    graph = source_graph(oai)
    if args.audit_only:
        return
    require(args.mathlib and args.build and args.jobs >= 1,
            "set --build and --mathlib, and use a positive number of jobs")
    ml = args.mathlib.resolve()
    require(output("git", "-C", ml, "rev-parse", "HEAD") == MATHLIB,
            "wrong Mathlib revision")
    lean = args.lean
    version = output(lean, "--version")
    print(version, flush=True)
    require(TOOLCHAIN in version and "4.34.1" in version, "wrong Lean toolchain")
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    packages = ml / ".lake" / "packages"
    paths = [build, ml / ".lake/build/lib/lean"] + [
        p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in paths),
               LEAN_NUM_THREADS="1")
    compile_upstream(lean, oai, build, env, graph, args.jobs, args.resume)
    for mod in PROJECT:
        print("Checking", mod, flush=True)
        subprocess.run([lean, "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-R", ".", "-o", build / (mod + ".olean"), mod + ".lean"],
                       env=env, cwd=HERE, check=True)
    if args.kernels:
        for run in RUNS:
            subprocess.run([lean, "-s131072", "-j1", "-DwarningAsError=true",
                            "--run", "KernelReplay.lean", *run],
                           env=env, cwd=HERE, check=True)


if __name__ == "__main__":
    main()
