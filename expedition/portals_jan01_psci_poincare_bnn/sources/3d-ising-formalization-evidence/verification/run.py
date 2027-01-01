#!/usr/bin/env python3
"""Run or review one clean, sandboxed Lean comparator job for this source snapshot."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "3d-ising-lean"
MANIFEST = HERE / "SHA256SUMS"
PROFILES = {
    "all": ("comparator.json", 20),
    "paper-I": ("Verification/paper-I.json", 10),
    "paper-II": ("Verification/paper-II.json", 10),
}
STEPS = ("resolve_dependencies", "build_challenge", "export_challenge", "build_solution",
         "export_solution", "compare_statements", "check_axioms")
LEAN_REV = "0b77e12952ad39077d80d8bd6b66d601f225c321"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


class Failure(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Failure(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def read_json(path):
    def unique(pairs):
        result = {}
        for key, val in pairs:
            need(key not in result, f"Duplicate JSON key {key} in {path.name}")
            result[key] = val
        return result
    value = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)
    need(isinstance(value, dict), f"Expected JSON object in {path.name}")
    return value


def inventory():
    need(SOURCE.is_dir() and not SOURCE.is_symlink(), "Missing source directory or symlink")
    entries = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        row = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", line)
        need(row, "Invalid checksum row")
        digest, name = row.groups()
        path = PurePosixPath(name)
        need(not path.is_absolute() and path.as_posix() == name and ".." not in path.parts
             and ".lake" not in path.parts and ".git" not in path.parts and name not in entries,
             f"Unexpected path {name}")
        entries[name] = digest
    need("comparator.json" in entries and "tools/check.py" in entries, "Incomplete checksums")
    return entries


def verify(root, entries):
    for name, digest in entries.items():
        path = root / name
        need(path.is_file() and not path.is_symlink() and path.resolve() == path.absolute(),
             f"Missing or linked source file {name}")
        need(sha(path) == digest, f"Checksum mismatch for {name}")


def verify_source():
    entries = inventory()
    verify(SOURCE, entries)
    # No hidden workspace is copied. Refuse additional source files outside local caches.
    for directory, subdirs, files in os.walk(SOURCE):
        subdirs[:] = [d for d in subdirs if d not in (".lake", ".git", "__pycache__")]
        for d in subdirs:
            need(not (Path(directory) / d).is_symlink(), f"Linked directory {d}")
        for item in files:
            name = (Path(directory) / item).relative_to(SOURCE).as_posix()
            need(item == ".DS_Store" or name in entries, f"Unexpected file {name}")
    print(f"Verified {len(entries)} files. Source manifest SHA-256 {sha(MANIFEST)}", flush=True)
    return entries


def profile(key):
    path, count = PROFILES[key]
    cfg = read_json(SOURCE / path)
    names = cfg["theorem_names"]
    need(len(names) == len(set(names)) == count, "Unexpected number of target names")
    need(cfg["definition_names"] == [] and cfg["permitted_axioms"] == AXIOMS,
         "Unexpected definition holes or permitted axioms")
    return path, cfg


def check_report(data, target):
    need(data.get("sandboxed") is True, "Unsandboxed report")
    need(data.get("judgement") == "accepted", "Top-level judgement is not accepted")
    report = data["report"]
    need(report["config"] == target, "Comparator configuration differs from the frozen profile")
    for key in STEPS:
        need(report[key].get("judgement") == "success", f"Unsuccessful stage {key}")
    kernels = report["kernel_reports"]
    need("Lean default" in kernels, "Missing Lean default kernel")
    for name, result in kernels.items():
        need(result.get("judgement") == "success", f"Unsuccessful kernel {name}")


def check_run_fields(run, key, path):
    # In Python, a boolean compares equal to 0 or 1. These fields are JSON integers.
    need(run["profile"] == key, "Select the same --profile as in the returned run")
    need(run["system"] == "Linux" and type(run["euid"]) is int and run["euid"] > 0,
         "Expected an unprivileged Linux account")
    need(type(run["threads"]) is int and run["threads"] > 0, "Expected a positive thread count")
    need(isinstance(run["lean"], str) and re.search(r"\b" + LEAN_REV + r"\b", run["lean"]),
         "Expected the pinned Lean compiler")
    need(run["command"] == ["lake", "comparator", "--config", path, "--json"],
         "Unexpected invocation")
    need(type(run["exit_code"]) is int and run["exit_code"] == 0,
         "Expected integer exit code zero")


def review(folder, key):
    run = read_json(folder / "run.json")
    path, target = profile(key)
    need(run["manifest"] == sha(MANIFEST) == sha(folder / "SHA256SUMS"),
         "Run refers to a different source snapshot")
    check_run_fields(run, key, path)
    need(sha(folder / "report.json") == run["report_sha256"], "Report checksum mismatch")
    need(read_json(folder / "config.json") == target, "Wrong configuration copy")
    check_report(read_json(folder / "report.json"), target)
    print(f"Accepted sandboxed report for {key} ({len(target['theorem_names'])} theorems).")


def version(args, wd, env):
    result = subprocess.run(args, cwd=wd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    need(result.returncode == 0, f"{args[0]} failed\n{result.stdout[-1200:]}")
    return result.stdout.strip()


def collect_evidence(output):
    archive = output / "evidence.zip"
    with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED) as bundle:
        for name in ("SHA256SUMS", "config.json", "run.json", "report.json", "stderr.log"):
            bundle.write(output / name, arcname=name)
    print(f"Run evidence saved to {archive}", flush=True)


def launch(args, entries):
    need(platform.system() == "Linux", "Formal runs require Linux. No unsandboxed fallback.")
    need(os.geteuid() != 0, "Use an unprivileged Linux account")
    for cmd in ("bwrap", "lake", "lean", "git"):
        need(shutil.which(cmd), f"Missing {cmd} on PATH")
    path, cfg = profile(args.profile)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "ELAN_TOOLCHAIN",
                "COMPARATOR_BWRAP", "LAKE_CHECK_EXPORT", "LAKE_PACKAGES_DIR", "LAKE_CONFIG"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = str(args.threads)
    version(["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
             "--unshare-all", "--die-with-parent", "--new-session", "--", "/bin/true"],
            HERE, env)
    output = args.out.expanduser().resolve()
    need(output != SOURCE and SOURCE not in output.parents, "Keep output outside the source tree")
    need(not output.exists(), "Choose a new --out path. Existing results are never overwritten")
    output.mkdir(parents=True, mode=0o700)
    wd = output / "work"
    wd.mkdir()
    for name in entries:
        dest = wd / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SOURCE / name, dest)
    verify(wd, entries)
    shutil.copyfile(MANIFEST, output / "SHA256SUMS")
    shutil.copyfile(wd / path, output / "config.json")
    subprocess.run([sys.executable, "-I", str(wd / "tools/check.py")], cwd=wd, env=env,
                   check=True)
    command = ["lake", "comparator", "--config", path, "--json"]
    run = dict(profile=args.profile, command=command, system=platform.system(),
               architecture=platform.machine(), euid=os.geteuid(), threads=args.threads,
               manifest=sha(MANIFEST), lean=version(["lean", "--version"], wd, env),
               lake=version(["lake", "--version"], wd, env),
               bwrap=version(["bwrap", "--version"], wd, env),
               git=version(["git", "--version"], wd, env), started_utc=now())
    need(LEAN_REV in run["lean"], f"Unexpected compiler version: {run['lean']}")
    need(not (wd / ".lake").exists(), "Refusing a non-clean workspace")
    write_json(output / "run.json", run)
    print(f"Starting {args.profile} with {len(cfg['theorem_names'])} targets in {output}", flush=True)
    print("The comparator writes JSON only when it finishes.", flush=True)
    start = time.monotonic()
    with (output / "report.json").open("xb") as stdout, (output / "stderr.log").open("xb") as stderr:
        result = subprocess.run(command, cwd=wd, env=env, stdout=stdout, stderr=stderr)
    import resource
    run.update(ended_utc=now(), elapsed_seconds=round(time.monotonic() - start, 2),
               exit_code=result.returncode, report_sha256=sha(output / "report.json"),
               max_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    write_json(output / "run.json", run)
    collect_evidence(output)
    verify(wd, entries)
    review(output, args.profile)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify-only", action="store_true", help="portable snapshot checks only")
    group.add_argument("--review", type=Path, metavar="DIR", help="check returned evidence")
    group.add_argument("--out", type=Path, metavar="NEW_DIR", help="start a clean Linux run")
    parser.add_argument("--profile", choices=PROFILES, default="all")
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    need(args.threads > 0, "--threads must be positive")
    entries = verify_source()
    if args.verify_only:
        for name in PROFILES:
            profile(name)
        subprocess.run([sys.executable, "-I", str(SOURCE / "tools/check.py")], cwd=SOURCE,
                       check=True)
        print("Source verification passed. No comparator job was run.")
    elif args.review:
        review(args.review.expanduser().resolve(), args.profile)
    else:
        launch(args, entries)


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError, ValueError, TypeError, KeyError, AttributeError,
            subprocess.CalledProcessError) as exc:
        sys.exit(f"Verification failed: {exc}")
