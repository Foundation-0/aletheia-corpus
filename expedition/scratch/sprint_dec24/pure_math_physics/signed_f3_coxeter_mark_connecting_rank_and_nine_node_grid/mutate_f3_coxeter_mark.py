"""Paired source mutations and live verifier controls."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
import tempfile


PRIMARY = "verify_f3_coxeter_mark.py"
ORACLE = "independent_oracle.py"
BUNDLE = "verify_bundle.py"
SELF = "mutate_f3_coxeter_mark.py"
CERTIFICATE = "CERTIFICATES.json"


class Failure(ValueError):
    pass


def demand(condition, label):
    if not condition:
        raise Failure(label)


def reject_float(value):
    raise Failure("noninteger JSON number")


def decode(data):
    return json.loads(data, parse_float=reject_float, parse_constant=reject_float)


def inspected(path):
    path = Path(path).absolute()
    clean = Path(path.anchor)
    mode = os.lstat(clean).st_mode
    for name in path.parts[1:]:
        demand(stat.S_ISDIR(mode), "non-directory path component")
        clean = clean.parent if name == ".." else clean.joinpath(name)
        mode = os.lstat(clean).st_mode
        demand(not stat.S_ISLNK(mode), "symbolic path component")
    return clean


def scratch_parent(root):
    checked = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        if os.environ.get(name):
            path = inspected(os.environ[name])
            demand(not path.is_relative_to(root), "temporary path inside root")
            demand(path.is_dir(), "temporary path directory")
            checked.append(path)
    if checked:
        return checked[0]
    for name in ("/tmp", "/dev/shm"):
        path = inspected(name)
        if not path.is_relative_to(root) and os.access(path, os.W_OK):
            return path
    raise Failure("external temporary directory")


def interpreter():
    flags = ["-I"]
    if sys.flags.optimize:
        flags.append("-O")
    flags.append("-B")
    if "error" in sys.warnoptions:
        flags.extend(("-W", "error"))
    return [sys.executable, *flags]


def command(script, *args):
    return [*interpreter(), str(script), *map(str, args)]


def run(argv, env=None):
    return subprocess.run(argv, capture_output=True, timeout=30, env=env, check=False)


def source(root, name):
    filename = inspected(root.joinpath(name))
    demand(stat.S_ISREG(os.lstat(filename).st_mode), "regular input file")
    return filename


# Each row targets one mathematical rule in both implementations.
PAIRS = (
    ("cohomology", ("coxeter", (9,), "(3 if j == i + 1 else 2)",
                     "(4 if j == i + 1 else 2)", "Coxeter action"),
     ("cohomology_size", (9,), "order = 3 if j - i == 1 else 2",
      "order = 2", "involutive lift relator")),
    ("cohomology", ("coxeter", (9,), "u - vector[-2]", "u + vector[-2]", "Coxeter action"),
     ("cohomology_size", (9,), "n - 1 - int(diagonal_in_augmentation)",
      "n - 1", "")),
    ("branch_rows", ("branch_cases", (), "len(f) - k)[::-1]",
                     "len(f) - k)", ""),
     ("branch_columns", (), "defect != 0 and sign == -s",
      "defect != 0 and sign == s", "")),
    ("cycles", ("cycles", (), "len(a) - rank(shifted(a, sign))",
                "len(a) - rank(shifted(a, 1))", ""),
     ("cycle_inventory", (), "plus = len(parts) - 2", "plus = len(parts) - 1", "")),
    ("symplectic", ("symplectic", (), "compose(backward[x], backward[y])",
                     "compose(tx, ty)", "orthogonal transvection identity"),
     ("symplectic_counts", (), "2 * form(axis, b)", "form(axis, b)", "rank one tensor identity")),
    ("margins", ("margins", (), "else x or y or -d", "else x or y or d", "margin sums"),
     ("margin_inventory", (), "result[3 * edge[0] + edge[1] - 3] = residual[vertex]",
      "result[3 * edge[0] + edge[1] - 3] = abs(residual[vertex])", "")),
    ("geometry", ("geometry", (), "parity_images[parity].add(target)",
                   "parity_images[0].add(target)", "parity triples"),
     ("geometry_counts", (), "(parity(a) + parity(b) + parity(p)) % 2",
      "(parity(a) + parity(p)) % 2", "permutation support parity")),
    ("grid_groups", ("grid_groups", (), "actions[g][p] == p for g in h",
                      "actions[g][p] != p for g in h", "orbit stabilizer"),
     ("grid_group_inventory", (), "len(h) // stabilizer", "stabilizer", "grid stabilizer")),
)

WORKER = """
import json
import runpy
import sys

module = runpy.run_path(sys.argv[1])
name, args, exception = json.loads(sys.argv[2])
try:
    output = module[name](*args)
except module[exception] as failure:
    print("MATH REJECTION " + str(failure))
    sys.exit(3)
print(json.dumps(output, allow_nan=False, separators=(",", ":")))
"""

# A ready message traverses the actual parent-to-descendant pipe before timeout.
SLEEPER = """
import os
import subprocess
import sys
import time

sleeper = 'import os,time; print(os.getpid(), flush=True); time.sleep(90)'
child = subprocess.Popen([sys.executable, '-I', '-B', '-c', sleeper],
                         stdout=subprocess.PIPE)
print(os.getpid(), int(child.stdout.readline()), flush=True)
time.sleep(90)
"""


def clean_result(result):
    if result.returncode or result.stderr:
        return None
    try:
        return decode(result.stdout)
    except (Failure, UnicodeError, json.JSONDecodeError):
        return None


def semantic_score(result, expected, explanation):
    if explanation:
        if (result.returncode, result.stdout, result.stderr) == (
                3, ("MATH REJECTION " + explanation + "\n").encode(), b""):
            return "kill"
    observed = clean_result(result)
    if observed is None:
        return "crash"
    if type(observed) is not type(expected):
        return "crash"
    return "survived" if observed == expected else "kill"


def source_mutations(root, scratch, certificate):
    results = {"paired_mutations": 0, "semantic_kills": 0, "semantic_crashes": 0,
               "crash_as_kill": 0}
    sources = [source(root, name).read_text(encoding="utf-8") for name in (PRIMARY, ORACLE)]
    for idx, (field, *edits) in enumerate(PAIRS):
        expected = certificate[field]
        if field == "cohomology":
            expected = next(row for row in expected if row[0] == 9)
        for index, (name, inputs, before, after, reason) in enumerate(edits):
            code = sources[index]
            demand(code.count(before) == 1, "mutation anchor")
            filename = scratch.joinpath(f"mutation_{idx}_{index}.py")
            filename.write_text(code.replace(before, after, 1), encoding="utf-8")
            out = run([*interpreter(), "-c", WORKER, str(filename),
                       json.dumps([name, inputs, ("Invalid", "Rejected")[index]])])
            outcome = semantic_score(out, expected, reason)
            results["semantic_kills"] += int(outcome == "kill")
            results["semantic_crashes"] += int(outcome == "crash")
            demand(outcome == "kill", f"semantic mutation {idx + 1}/{index + 1} {outcome}")
        results["paired_mutations"] += 1
    return results


def crash_controls(metrics):
    crashes = (
        "raise RuntimeError('staged failure')",
        "import sys; print('[1]'); sys.exit(7)",
        "import os,signal; os.kill(os.getpid(), signal.SIGTERM)",
        "print('invalid result')",
    )
    rejected = [run([*interpreter(), "-c", code]) for code in crashes]
    statuses = [semantic_score(out, [0], "") for out in rejected]
    wrong = [bool(out.returncode or out.stderr or clean_result(out) != [0]) for out in rejected]
    metrics["staged_crashes"] = sum(status == "crash" for status in statuses)
    metrics["crash_as_kill"] = sum(status == "kill" for status in statuses)
    metrics["wrong_scorer_crash_kills"] = sum(wrong)
    demand(all(status == "crash" for status in statuses) and all(wrong), "crash accounting")
    clean = run([*interpreter(), "-c", "print('[0]')"])
    demand(semantic_score(clean, [0], "") == "survived", "survivor scorer control")
    metrics["survivor_controls"] = 1


def live(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def timeout_control(metrics):
    # Adopt the orphaned grandchild so PID death includes removal of its
    # zombie entry, even in a container whose process 1 does not reap it.
    libc = ctypes.CDLL(None, use_errno=True)
    saved = ctypes.c_int()
    demand(libc.prctl(37, ctypes.byref(saved), 0, 0, 0) == 0, "read subreaper")
    demand(libc.prctl(36, 1, 0, 0, 0) == 0, "enable subreaper")
    proc = None
    pids = ()
    timed_out = 0
    try:
        proc = subprocess.Popen([*interpreter(), "-c", SLEEPER],
                                start_new_session=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        with selectors.DefaultSelector() as selector:
            selector.register(proc.stdout, selectors.EVENT_READ)
            demand(bool(selector.select(timeout=5)), "descendant handshake")
        pids = tuple(map(int, proc.stdout.readline().split()))
        demand(len(pids) == 2 and pids[0] == proc.pid and pids[0] != pids[1] and
               all(live(pid) and os.getpgid(pid) == proc.pid for pid in pids),
               "live child and grandchild")
        try:
            proc.communicate(timeout=1)
        except subprocess.TimeoutExpired:
            timed_out = 1
    finally:
        if proc is not None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            _, errors = proc.communicate(timeout=5)
            # The group contains only the control's own child and grandchild.
            while True:
                try:
                    os.waitpid(-proc.pid, 0)
                except ChildProcessError:
                    break
        libc.prctl(36, saved.value, 0, 0, 0)
    demand(timed_out and not errors and proc.returncode == -signal.SIGKILL,
           "live timeout and group kill")
    deaths = sum(not live(pid) for pid in pids)
    demand(deaths == len(pids), "child and grandchild PID death")
    metrics["live_timeouts"] = timed_out
    metrics["sleeper_pid_deaths"] = deaths


def tamper_controls(root, scratch, raw, certificate):
    altered = dict(certificate)
    altered["symplectic"] = list(altered["symplectic"])
    altered["symplectic"][0] += 1
    canonical_alteration = (json.dumps(altered, sort_keys=True, separators=(",", ":")) + "\n").encode()
    variants = (
        (canonical_alteration, 4, b"CERTIFICATE MISMATCH\n"),
        (raw.replace(b"\n", b"\r\n"), 4, b"CERTIFICATE MISMATCH\n"),
        (b'{"tamper":1.5}\n', 3, None),
        (b'{"tamper":NaN}\n', 3, None),
        (b'{"tamper":\n', 3, None),
    )
    controlled = scratch.joinpath("certificate")
    controlled.mkdir()
    target = controlled.joinpath(CERTIFICATE)
    count = 0
    for changed, code, diagnostic in variants:
        target.write_bytes(changed)
        for name in (PRIMARY, ORACLE):
            result = run(command(source(root, name), "--root", controlled))
            demand(result.returncode == code and not result.stdout and
                   (result.stderr == diagnostic if diagnostic else result.stderr.startswith(b"REJECTED ")),
                   "certificate tamper rejection")
            count += 1
    return count


def path_controls(root, scratch):
    backing = scratch.joinpath("backing")
    backing.mkdir()
    backing.joinpath("target").mkdir()
    alias = scratch.joinpath("alias")
    alias.symlink_to(backing.joinpath("target"), target_is_directory=True)
    decoy = scratch.joinpath("decoy")
    decoy.mkdir()
    malformed = str(alias) + "/../decoy"
    names = (PRIMARY, ORACLE, SELF, BUNDLE)
    cases = 0
    files = {name: source(root, name) for name in names}
    for name in names:
        flag = ("--check",) if name == BUNDLE else ()
        out = run(command(files[name], "--root", malformed, *flag))
        demand(out.returncode == 3 and out.stderr == b"REJECTED symbolic path component\n",
               "unresolved symbolic root component")
        cases += 1
        for variable in ("TMPDIR", "TEMP", "TMP"):
            env = {k: v for k, v in os.environ.items() if k not in ("TMPDIR", "TEMP", "TMP")}
            env[variable] = str(root)
            out = run(command(files[name], "--root", root, *flag), env)
            demand(out.returncode == 3 and out.stderr == b"REJECTED temporary path inside root\n",
                   "temporary environment inside root")
            cases += 1
    demand(not tuple(decoy.iterdir()), "path guard wrote to decoy")
    return cases


def suite(root, scratch):
    raw = source(root, CERTIFICATE).read_bytes()
    certificate = decode(raw)
    metrics = source_mutations(root, scratch, certificate)
    crash_controls(metrics)
    timeout_control(metrics)
    metrics["certificate_tampers"] = tamper_controls(root, scratch, raw, certificate)
    metrics["path_controls"] = path_controls(root, scratch)
    return metrics


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    args = parser.parse_args()
    try:
        inspected(__file__)
        root = inspected(args.root)
        demand(root.is_dir(), "root directory")
        staging = scratch_parent(root)
        with tempfile.TemporaryDirectory(prefix="f3-mutations-", dir=staging) as scratch:
            result = suite(root, Path(scratch))
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        return 0
    except (Failure, OSError, UnicodeError, json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        message = str(error) if isinstance(error, Failure) else type(error).__name__
        print("REJECTED " + message, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
