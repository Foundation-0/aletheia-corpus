"""Check or reseal a closed nine-file study directory."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from time import perf_counter_ns


PRIMARY = "verify_f3_coxeter_mark.py"
ORACLE = "independent_oracle.py"
MUTATION = "mutate_f3_coxeter_mark.py"
SELF = "verify_bundle.py"
CERT = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
INPUTS = {"README.md", "MANUSCRIPT.md", PRIMARY, ORACLE, MUTATION, SELF}
OUTPUTS = {CERT, RECEIPT, MANIFEST}
MODES = {
    "isolated": ("-I", "-B"),
    "optimized": ("-I", "-O", "-B"),
    "warning_error": ("-I", "-B", "-W", "error"),
}


class Rejected(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def reject_float(_value):
    raise Rejected("noninteger JSON number")


def decode(raw):
    return json.loads(raw, parse_float=reject_float, parse_constant=reject_float)


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode()


def safe_path(path):
    full = Path(path).absolute()
    location = Path(full.anchor)
    mode = os.lstat(location).st_mode
    for name in full.parts[1:]:
        require(stat.S_ISDIR(mode), "non-directory path component")
        location = location.parent if name == ".." else location.joinpath(name)
        mode = os.lstat(location).st_mode
        require(not stat.S_ISLNK(mode), "symbolic path component")
    return location


def outside_scratch(root):
    supplied = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        raw = os.environ.get(name)
        if raw:
            directory = safe_path(raw)
            require(not directory.is_relative_to(root), "temporary path inside root")
            require(directory.is_dir(), "temporary path directory")
            supplied.append(directory)
    if supplied:
        return supplied[0]
    for candidate in (Path("/tmp"), Path("/dev/shm")):
        if candidate.is_dir():
            directory = safe_path(candidate)
            if not directory.is_relative_to(root) and os.access(directory, os.W_OK):
                return directory
    raise Rejected("external temporary directory")


def inventory(root, seal):
    with os.scandir(root) as entries:
        by_name = {entry.name: entry.stat(follow_symlinks=False).st_mode for entry in entries}
    names = set(by_name)
    require(INPUTS <= names <= INPUTS | OUTPUTS and (seal or names == INPUTS | OUTPUTS),
            "bundle file inventory")
    require(all(stat.S_ISREG(mode) for mode in by_name.values()), "regular bundle files")
    return names


def lint(root):
    for filename in (PRIMARY, ORACLE, MUTATION, SELF):
        tree = ast.parse(root.joinpath(filename).read_bytes(), filename=filename)
        for node in ast.walk(tree):
            banned_kind = type(node).__name__ in ("Pow", "Div", "Assert")
            banned_number = isinstance(node, ast.Constant) and type(node.value).__name__ in (
                "float", "complex")
            banned_call = isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and (
                node.func.id in ("pow", "float", "complex"))
            banned_import = isinstance(node, ast.Import) and any(
                module.name == "fractions" for module in node.names)
            require(not (banned_kind or banned_number or banned_call or banned_import),
                    "exact arithmetic syntax")


def digest(data):
    return sha256(data).hexdigest()


def manifest_bytes(root):
    return "".join(f"{digest(root.joinpath(name).read_bytes())}  {name}\n"
                   for name in sorted(INPUTS | {CERT, RECEIPT})).encode()


def verify_manifest(root):
    raw = root.joinpath(MANIFEST).read_bytes()
    require(b"\r" not in raw and raw.endswith(b"\n"), "manifest requires binary LF")
    require(raw == manifest_bytes(root), "manifest digest mismatch")


def invoke(root, filename, flags, *args):
    command = [sys.executable, *flags, str(root.joinpath(filename)), "--root", str(root), *args]
    return subprocess.run(command, capture_output=True, check=False, timeout=60)


def successful(root, filename, flags, *args):
    start = perf_counter_ns()
    result = invoke(root, filename, flags, *args)
    elapsed = perf_counter_ns() - start
    if result.returncode or result.stderr:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise Rejected(f"{filename} exit {result.returncode} {detail}")
    return result.stdout, elapsed


def derive_certificate(root):
    payload, measurements = {}, {}
    for filename in (PRIMARY, ORACLE):
        raw, elapsed = successful(root, filename, MODES["isolated"], "--derive")
        require(canonical(decode(raw)) == raw, "canonical derived certificate")
        payload[filename] = raw
        measurements[filename] = elapsed
    require(payload[PRIMARY] == payload[ORACLE], "independent derivations disagree")
    return payload[PRIMARY], measurements


def replay_mode(root, flags):
    records, timings = {}, {}
    for filename in (PRIMARY, ORACLE, MUTATION):
        records[filename], timings[filename] = successful(root, filename, flags)
    return records, timings


def replay(root):
    first, observations = None, {}
    with ThreadPoolExecutor(max_workers=len(MODES)) as pool:
        pending = {mode: pool.submit(replay_mode, root, flags) for mode, flags in MODES.items()}
    for mode, task in pending.items():
        records, timings = task.result()
        for filename in (PRIMARY, ORACLE):
            require(records[filename] == b"EXACT CERTIFICATE PASS\n", "certificate replay")
        if first is None:
            first = records
        require(first == records, "isolated, optimized and warning-error replay differ")
        observations[mode] = timings
    controls = decode(first[MUTATION])
    require(controls["crash_as_kill"] == controls["semantic_crashes"] == 0 and
            controls["semantic_kills"] == 2 * controls["paired_mutations"] and
            controls["staged_crashes"] == controls["wrong_scorer_crash_kills"] and
            controls["sleeper_pid_deaths"] == 2 * controls["live_timeouts"], "mutation report")
    return controls, observations, {name: digest(raw) for name, raw in first.items()}


def manifest_controls(root, scratch):
    probe = scratch.joinpath("manifest_probe")
    probe.mkdir()
    for name in inventory(root, seal=False):
        shutil.copyfile(root.joinpath(name), probe.joinpath(name))
    target = probe.joinpath(MANIFEST)
    original = target.read_bytes()
    bad_digit = b"0" if original[:1] != b"0" else b"1"
    variants = {
        "binary_crlf": (original.replace(b"\n", b"\r\n"), b"manifest requires binary LF"),
        "digest_mismatch": (bad_digit + original[1:], b"manifest digest mismatch"),
    }
    counts = {}
    for label, (raw, message) in variants.items():
        target.write_bytes(raw)
        result = invoke(probe, SELF, MODES["isolated"], "--check")
        require((result.returncode, result.stdout, result.stderr) ==
                (3, b"", b"REJECTED " + message + b"\n"), "manifest tamper rejection")
        counts[label] = counts.get(label, 0) + 1
    return counts


def positive_integer(value):
    return type(value) is int and value > 0


def check_receipt(root, controls, hashes, manifest_tests):
    raw = root.joinpath(RECEIPT).read_bytes()
    receipt = decode(raw)
    require(raw == canonical(receipt), "canonical receipt")
    current = {"certificate_sha256": digest(root.joinpath(CERT).read_bytes()),
               "manifest_controls": manifest_tests, "mutation_controls": controls,
               "replay_stdout_sha256": hashes}
    require(set(receipt) == set(current) | {"measurements_ns"} and
            all(receipt[key] == value for key, value in current.items()), "receipt replay")
    measurements = receipt["measurements_ns"]
    require(set(measurements) == {"derive", "replay", "manifest_controls"} and
            set(measurements["derive"]) == {PRIMARY, ORACLE} and
            set(measurements["replay"]) == set(MODES) and
            all(set(row) == {PRIMARY, ORACLE, MUTATION} for row in measurements["replay"].values()) and
            all(positive_integer(v) for v in (*measurements["derive"].values(),
                                             measurements["manifest_controls"],
                                             *(n for row in measurements["replay"].values()
                                               for n in row.values()))), "receipt measurements")


def report(root, controls, manifest_tests):
    summary = {"certificate_sha256": digest(root.joinpath(CERT).read_bytes()),
               "manifest_controls": manifest_tests, "mutation_controls": controls,
               "files": len(inventory(root, seal=False)),
               "manifest_entries": len(root.joinpath(MANIFEST).read_bytes().splitlines())}
    sys.stdout.buffer.write(canonical(summary))


def check_bundle(root, scratch):
    verify_manifest(root)
    lint(root)
    controls, _, hashes = replay(root)
    manifest_tests = manifest_controls(root, scratch)
    check_receipt(root, controls, hashes, manifest_tests)
    report(root, controls, manifest_tests)


def install_seal(stage, root):
    # The sibling keeps replacements on one filesystem and keeps temporary
    # files outside the sealed directory. The manifest is committed last.
    with tempfile.TemporaryDirectory(prefix=".f3-seal-", dir=root.parent) as directory:
        sibling = Path(directory)
        for name in (CERT, RECEIPT, MANIFEST):
            shutil.copyfile(stage.joinpath(name), sibling.joinpath(name))
        for name in (CERT, RECEIPT, MANIFEST):
            os.replace(sibling.joinpath(name), root.joinpath(name))


def seal_bundle(root, scratch):
    stage = scratch.joinpath("study")
    stage.mkdir()
    for name in INPUTS:
        shutil.copyfile(root.joinpath(name), stage.joinpath(name))
    lint(stage)
    raw, derivation = derive_certificate(stage)
    stage.joinpath(CERT).write_bytes(raw)
    controls, replay_times, hashes = replay(stage)
    stage.joinpath(RECEIPT).write_bytes(b"{}\n")
    stage.joinpath(MANIFEST).write_bytes(manifest_bytes(stage))
    start = perf_counter_ns()
    manifest_tests = manifest_controls(stage, scratch)
    control_time = perf_counter_ns() - start
    receipt = {"certificate_sha256": digest(raw), "manifest_controls": manifest_tests,
               "mutation_controls": controls, "replay_stdout_sha256": hashes,
               "measurements_ns": {"derive": derivation, "replay": replay_times,
                                   "manifest_controls": control_time}}
    stage.joinpath(RECEIPT).write_bytes(canonical(receipt))
    stage.joinpath(MANIFEST).write_bytes(manifest_bytes(stage))
    require(all(stage.joinpath(name).read_bytes() == root.joinpath(name).read_bytes()
                for name in INPUTS), "input changed during seal")
    verify_manifest(stage)
    check_receipt(stage, controls, hashes, manifest_tests)
    install_seal(stage, root)
    verify_manifest(root)
    report(root, controls, manifest_tests)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--seal", action="store_true")
    args = parser.parse_args()
    try:
        safe_path(__file__)
        root = safe_path(args.root)
        require(root.is_dir(), "root directory")
        staging = outside_scratch(root)
        descriptor = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX if args.seal else fcntl.LOCK_SH)
            inventory(root, seal=args.seal)
            # Reject bad manifests before launching a subprocess or creating scratch.
            if args.check:
                verify_manifest(root)
            with tempfile.TemporaryDirectory(prefix="f3-bundle-", dir=staging) as scratch:
                action = seal_bundle if args.seal else check_bundle
                action(root, Path(scratch))
        finally:
            os.close(descriptor)
        return 0
    except (Rejected, OSError, UnicodeError, json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        detail = str(error) if isinstance(error, Rejected) else type(error).__name__
        print("REJECTED " + detail, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
