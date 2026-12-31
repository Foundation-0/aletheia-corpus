"""Run paired mathematical mutations and exercise the process and file guards."""
import argparse
from collections import Counter
import ctypes
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory


PRIMARY = "verify_frobenius_kdv.py"
ORACLE = "independent_oracle.py"
SUITE = "mutate_frobenius_kdv.py"
BUNDLE = "verify_bundle.py"
ENGINES = (PRIMARY, ORACLE)
ENTRYPOINTS = (*ENGINES, SUITE, BUNDLE)
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
FIXTURE_FILES = ("README.md", "MANUSCRIPT.md", *ENTRYPOINTS, CERTIFICATE)
TEMP_KEYS = ("TMPDIR", "TEMP", "TMP")


class FailedTest(Exception):
    pass


def need(condition, label):
    if not condition:
        raise FailedTest(label)


def inspected(raw, want_directory):
    path = os.fspath(raw)
    if not path.startswith("/"):
        path = os.getcwd() + "/" + path
    components = path.split("/")
    for i in range(1, len(components)):
        prefix = "/".join(components[:i + 1]) or "/"
        mode = os.lstat(prefix).st_mode
        if stat.S_ISLNK(mode):
            raise OSError("linked path")
    mode = os.lstat(path).st_mode
    if not (stat.S_ISDIR(mode) if want_directory else stat.S_ISREG(mode)):
        raise OSError("bad path type")
    return Path(os.path.abspath(path))


def external_base(root):
    for option in (*(os.environ.get(k) for k in TEMP_KEYS), "/tmp", "/var/tmp", "/dev/shm"):
        if not option:
            continue
        try:
            candidate = inspected(option, True)
        except OSError:
            continue
        if candidate != root and root not in candidate.parents and os.access(candidate, os.W_OK | os.X_OK):
            return candidate
    raise FailedTest("external scratch unavailable")


def reject_float(_):
    raise ValueError("inexact number")


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode() + b"\n"


def replace_once(source, before, after):
    needle = before.encode()
    need(source.count(needle) == 1, "mutation anchor is not unique")
    return source.replace(needle, after.encode(), 1)


@dataclass
class Outcome:
    code: int
    stdout: bytes
    stderr: bytes
    timed_out: bool = False


def end_session(child):
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    stdout, stderr = child.communicate()
    return Outcome(child.returncode, stdout, stderr, timed_out=True)


def run(path, arguments, cwd, env=None):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.insert(1, "-O")
    with subprocess.Popen([sys.executable, *flags, str(path), *arguments], cwd=cwd, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
        try:
            stdout, stderr = child.communicate(timeout=40)
        except subprocess.TimeoutExpired:
            return end_session(child)
    return Outcome(child.returncode, stdout, stderr)


def passed(outcome):
    return not outcome.timed_out and outcome.code == 0 and not outcome.stderr


def scored_kill(outcome):
    return (not outcome.timed_out and outcome.code == 3 and not outcome.stderr
            and outcome.stdout in (b"certificate rejected\n", b"derivation rejected\n"))


def wrong_scorer(outcome):
    return outcome.code != 0 or outcome.timed_out


def pair_check(baseline, changed, counts, prefix):
    need(passed(baseline), f"{prefix} baseline failed")
    counts[f"{prefix}_pairs"] += 1
    counts["crash_as_kill"] += int(scored_kill(changed) and
                                  (changed.timed_out or changed.code < 0 or bool(changed.stderr)))
    need(scored_kill(changed), f"{prefix} pair lacked a clean mathematical rejection")
    counts[f"{prefix}_rejected"] += 1


def semantic_pairs(fixture, originals, counts):
    pairs = (
        ("frobenius", ("return sorted((b for b in parts if b), reverse=True)",
                       "return sorted((b for b in parts if b), reverse=False)"),
         ("return tuple(i for i in increments if i)", "return tuple(i for i in reversed(increments) if i)")),
        ("frobenius", ("widths[r] += sum(parts[:r])", "widths[r] += sum(parts[:max(0, r - 1)])"),
         ("best = max(best, gap)\n", "best = max(best, gap - 1)\n")),
        ("clock", ("return longest + 1", "return longest"),
         ("cutoff = 1 + longest", "cutoff = longest")),
        ("kdv", ("p = ore(ore(a, d), b)", "p = ore(ore(b, d), a)"),
         ("return darbouxs(3, n)", "return (n - 1) * (n - 1) * (n - 1)")),
        ("kdv", ("expected = m * factorial(m - 2) if m else 1",
                 "expected = (m - 1) * factorial(m - 2) if m else 1"),
         ("fixed_divisor = m * factorial_so_far", "fixed_divisor = (m - 1) * factorial_so_far")),
        ("obstructions", ("(a * a + 5 * b * b - 3 * c * c) % 25 == 0",
                          "(a * a + 5 * b * b - c * c) % 25 == 0"),
         ("(a + 5 * b) % 25 == (3 * c) % 25", "(a + 5 * b) % 25 == c")),
        ("obstructions", ("zero = int(1 % c == 0)", "zero = int(c > 1 and 1 % c == 0)"),
         ("split = int(remaining == 1)", "split = int(remaining > 1)")),
    )
    for section, primary, oracle in pairs:
        for name, edit in zip(ENGINES, (primary, oracle)):
            path = fixture.joinpath(name)
            cli = ("--root", str(fixture), "--check", "--section", section)
            baseline = run(path, cli, fixture)
            path.write_bytes(replace_once(originals[name], *edit))
            try:
                changed = run(path, cli, fixture)
            finally:
                path.write_bytes(originals[name])
            pair_check(baseline, changed, counts, "semantic")


def certificate_pairs(fixture, contents, counts):
    name = fixture.joinpath(CERTIFICATE)
    changed = json.loads(contents, parse_float=reject_float, parse_constant=reject_float)
    changed["kdv"]["kernels"][0][2][0] += 1
    incorrect = canonical(changed)
    inexact = contents.replace(b'"moduli":[1,', b'"moduli":[1.0,', 1)
    duplicate = contents.replace(b'"moduli":[', b'"moduli":[],"moduli":[', 1)
    need(contents != inexact and contents != duplicate, "certificate injection anchor missing")
    for engine, altered in ((e, x) for e in ENGINES for x in (incorrect, inexact, duplicate)):
        args = ("--root", str(fixture), "--check", "--section", "kdv")
        baseline = run(fixture.joinpath(engine), args, fixture)
        name.write_bytes(altered)
        try:
            changed = run(fixture.joinpath(engine), args, fixture)
        finally:
            name.write_bytes(contents)
        pair_check(baseline, changed, counts, "certificate")


def manifest_bytes(fixture):
    names = sorted((*FIXTURE_FILES, RECEIPT))
    return "".join(f"{sha256(fixture.joinpath(name).read_bytes()).hexdigest()}  {name}\n"
                   for name in names).encode("ascii")


def manifest_controls(fixture, counts):
    path = fixture.joinpath(MANIFEST)
    clean = path.read_bytes()
    digit = b"0" if clean[:1] != b"0" else b"1"
    checks = ((clean.replace(b"\n", b"\r\n"), b"manifest format rejected\n"),
              (digit + clean[1:], b"manifest digest rejected\n"))
    args = ("--root", str(fixture), "--check", "--manifest-only")
    for payload, marker in checks:
        need(passed(run(fixture.joinpath(BUNDLE), args, fixture)), "manifest baseline failed")
        path.write_bytes(payload)
        try:
            result = run(fixture.joinpath(BUNDLE), args, fixture)
        finally:
            path.write_bytes(clean)
        need(result == Outcome(4, marker, b""), "manifest control failed")
        counts["manifest_controls"] += 1


def path_controls(fixture, scratch, counts):
    alias = scratch.joinpath("folder-link")
    alias.symlink_to(fixture, target_is_directory=True)
    tail = scratch.joinpath("entrypoint-link.py")
    for name in ENTRYPOINTS:
        rest = ("--manifest-only",) if name == BUNDLE else ()
        for candidate in (str(alias), str(alias) + "/../" + fixture.name):
            result = run(fixture.joinpath(name), ("--root", candidate, "--check", *rest), fixture)
            need(result == Outcome(4, b"path rejected\n", b""), "root symlink passed")
            counts["path_controls"] += 1
        tail.symlink_to(fixture.joinpath(name))
        try:
            result = run(tail, ("--root", str(fixture), "--check", *rest), fixture)
        finally:
            tail.unlink()
        need(result == Outcome(4, b"path rejected\n", b""), "entrypoint symlink passed")
        counts["path_controls"] += 1
        asset = fixture.joinpath(MANIFEST if name == BUNDLE else CERTIFICATE)
        saved = scratch.joinpath("linked-asset")
        asset.rename(saved)
        asset.symlink_to(saved)
        try:
            result = run(fixture.joinpath(name), ("--root", str(fixture), "--check", *rest), fixture)
        finally:
            asset.unlink()
            saved.rename(asset)
        need(result == Outcome(4, b"path rejected\n", b""), "asset symlink passed")
        counts["path_controls"] += 1


def temporary_controls(fixture, scratch, counts):
    inside = fixture.joinpath("inside")
    inside.mkdir()
    alias = scratch.joinpath("temp-link")
    alias.symlink_to(inside, target_is_directory=True)
    environment = {k: v for k, v in os.environ.items() if k not in TEMP_KEYS}
    scenarios = [{key: str(inside)} for key in TEMP_KEYS]
    scenarios.append(dict(zip(TEMP_KEYS, (str(alias), str(inside) + "/..", str(fixture)))))
    for name, additions in product((SUITE, BUNDLE), scenarios):
        before = tuple((p.stat().st_mtime_ns, p.stat().st_ctime_ns) for p in (fixture, inside))
        args = ("--root", str(fixture), "--temp-probe")
        result = run(fixture.joinpath(name), args, fixture, {**environment, **additions})
        after = tuple((p.stat().st_mtime_ns, p.stat().st_ctime_ns) for p in (fixture, inside))
        need(result == Outcome(0, b"external scratch verified\n", b"") and before == after
             and not list(inside.iterdir()), "temporary path control failed")
        counts["temp_controls"] += 1
    inside.rmdir()


def sleeper_timeout(scratch, counts):
    # Adopt orphaned descendants so that a killed grandchild is also reaped.
    libc = ctypes.CDLL(None, use_errno=True)
    need(libc.prctl(36, 1, 0, 0, 0) == 0, "subreaper unavailable")
    script = scratch.joinpath("sleep_tree.py")
    script.write_text(
        "import os, signal, subprocess, sys\n"
        "print(os.getpid(), flush=True)\n"
        "subprocess.Popen([sys.executable, '-I', '-B', '-c', "
        "'import os, signal; print(os.getpid(), flush=True); signal.pause()'])\n"
        "signal.pause()\n", encoding="ascii"
    )
    with subprocess.Popen([sys.executable, "-I", "-B", str(script)], cwd=scratch,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
        try:
            with selectors.DefaultSelector() as ready:
                ready.register(child.stdout, selectors.EVENT_READ)
                handshake = b""
                while handshake.count(b"\n") < 2:
                    need(bool(ready.select(timeout=5)), "sleeper startup timed out")
                    block = os.read(child.stdout.fileno(), 128)
                    need(bool(block), "sleeper startup pipe closed")
                    handshake += block
            pids = [int(line) for line in handshake.splitlines()]
            need(len(pids) == 2 and pids[0] == child.pid and len(set(pids)) == 2, "invalid sleeper PIDs")
            for pid in pids:
                os.kill(pid, 0)
                need(os.getpgid(pid) == child.pid, "sleeper escaped its process group")
            try:
                child.communicate(timeout=1)
            except subprocess.TimeoutExpired:
                outcome = end_session(child)
            else:
                raise FailedTest("sleeper exited before the timeout")
        finally:
            if child.poll() is None:
                end_session(child)
            while True:
                try:
                    os.waitpid(-child.pid, 0)
                except ChildProcessError:
                    break
    need(outcome.code == -signal.SIGKILL and not outcome.stderr, "timeout control exit rejected")
    for pid in pids:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            counts["live_sleeper_pids_dead"] += 1
        else:
            raise FailedTest("sleeper PID survived timeout")
    counts["timeout_controls"] += 1
    return outcome


def crash_controls(fixture, originals, scratch, counts):
    probe = fixture.joinpath(PRIMARY)
    args = ("--root", str(fixture), "--check", "--section", "obstructions")
    baseline = run(probe, args, fixture)
    need(passed(baseline), "crash control baseline failed")
    staged = (
        (originals[PRIMARY] + b"\ndef unfinished(\n", 1, b"SyntaxError"),
        (replace_once(originals[PRIMARY], "sys.exit(main())",
                      'raise RuntimeError("staged exception")'), 1, b"RuntimeError"),
        (replace_once(originals[PRIMARY], "sys.exit(main())",
                      "os.kill(os.getpid(), 15)"), -signal.SIGTERM, b""),
        (replace_once(originals[PRIMARY], "sys.exit(main())", "sys.exit(3)"), 3, b""),
    )
    results = []
    for code, status, marker in staged:
        probe.write_bytes(code)
        try:
            outcome = run(probe, args, fixture)
        finally:
            probe.write_bytes(originals[PRIMARY])
        need(outcome.code == status and not outcome.timed_out and
             (marker in outcome.stderr if marker else not outcome.stderr), "crash did not stage")
        results.append(outcome)
    results.append(sleeper_timeout(scratch, counts))
    for outcome in results:
        counts["staged_crashes"] += int(not passed(outcome))
        counts["crash_as_kill"] += int(scored_kill(outcome))
        counts["wrong_scorer_kills"] += int(wrong_scorer(outcome))
    need(counts["staged_crashes"] == len(results)
         and counts["wrong_scorer_kills"] == counts["staged_crashes"]
         and counts["crash_as_kill"] == 0, "crash accounting failed")


def suite(root, scratch):
    originals = {name: inspected(root.joinpath(name), False).read_bytes() for name in FIXTURE_FILES}
    fixture = scratch.joinpath("fixture")
    fixture.mkdir()
    for name, content in originals.items():
        fixture.joinpath(name).write_bytes(content)
    fixture.joinpath(RECEIPT).write_bytes(canonical({}))
    fixture.joinpath(MANIFEST).write_bytes(manifest_bytes(fixture))
    counts = Counter({"crash_as_kill": 0})
    semantic_pairs(fixture, originals, counts)
    certificate_pairs(fixture, originals[CERTIFICATE], counts)
    manifest_controls(fixture, counts)
    path_controls(fixture, scratch, counts)
    temporary_controls(fixture, scratch, counts)
    crash_controls(fixture, originals, scratch, counts)
    return counts


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--root", default=str(Path(__file__).parent))
    options = cli.add_mutually_exclusive_group()
    options.add_argument("--check", action="store_true")
    options.add_argument("--temp-probe", action="store_true", help=argparse.SUPPRESS)
    settings = cli.parse_args()
    if not sys.dont_write_bytecode:
        return 2
    try:
        inspected(__file__, False)
        root = inspected(settings.root, True)
    except OSError:
        print("path rejected")
        return 4
    try:
        if not settings.temp_probe:
            for name in FIXTURE_FILES:
                inspected(root.joinpath(name), False)
        with TemporaryDirectory(prefix="frob-kdv-suite-", dir=external_base(root)) as location:
            scratch = Path(location)
            need(scratch != root and root not in scratch.parents, "internal scratch rejected")
            if settings.temp_probe:
                print("external scratch verified")
            else:
                sys.stdout.buffer.write(canonical(suite(root, scratch)))
    except OSError:
        print("path rejected")
        return 4
    except FailedTest as error:
        print(str(error))
        return 5
    return 0


if __name__ == "__main__":
    sys.exit(main())
