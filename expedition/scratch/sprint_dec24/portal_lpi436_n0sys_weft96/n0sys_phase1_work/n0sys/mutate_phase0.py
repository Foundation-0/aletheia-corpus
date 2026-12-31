"""n0sys Phase 0 in-memory adversarial mutation suite.

Each point in verify_phase0.MUTATION_POINTS patches either a runtime,
model or tool function, or a verifier source site. The campaign runs the
verifier in memory with no temporary files or bytecode caches,
and the mutant's
behavior is classified:

  killed        the mutant fails cleanly and the failure is attributed to
                the targeted check (or CLI layer) -- the mutation is detected
  survivor      the mutant behaves identically to the unmutated verifier --
                the mutation point is not load-bearing (gate failure)
  misattributed the mutant fails cleanly but the failure is blamed on the
                wrong check / wrong layer (gate failure)
  crash         the mutant raises, tracebacks, or exits outside the clean
                code set (gate failure)

Gates: 0 survivors, 0 misattributed, 0 crashes, control run clean, and
a killed implementation mutant for every required semantic witness.

"run" probes execute the mutant's full check suite (argv []); "cli" probes
execute the mutant's main(argv) with adversarial flag vectors and compare
the exit behavior against the strict-CLI spec. In mutation mode the
verifier's subprocess-based end-to-end CLI checks are skipped (the
MUTATION_MODE flag), so the whole campaign stays in-memory and read-only.

Output: one line per mutation, a COVERAGE line, a SUMMARY line, and a
final canonical-JSON receipt line. Exit 0 only when every gate passes.

Pure Python standard library only; exact integer arithmetic only.
"""

import argparse
import hashlib
import io
import json
import os
import sys
from contextlib import redirect_stderr, redirect_stdout

# `python3 -I` removes the script directory from sys.path; bootstrap the
# project root explicitly.
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from n0sys.mutation_support import classify_run, scoped_mutation
from n0sys.verification_receipts import mutation_campaign

TOOL = "mutate_phase0"
MY_SCHEMA_VERSION = "0.1.0"

USAGE = (
    "usage: mutate_phase0 [-h] [--help] [--verbose]\n"
    "in-memory mutation suite for n0sys/verify_phase0.py\n"
)

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY_PATH = os.path.join(HERE, "verify_phase0.py")
LIST_MARKER = "MUTATION_POINTS = ["


class CLIError(Exception):
    """Strict command-line usage error (maps to exit code 2)."""


_FLAG_ALIASES = {
    "-h": "help",
    "--help": "help",
    "--verbose": "verbose",
}


def parse_argv(argv):
    """Strict argument parsing (same discipline as the verifier)."""
    seen = set()
    for token in argv:
        if token not in _FLAG_ALIASES:
            raise CLIError("unrecognized argument: " + str(token))
        canon = _FLAG_ALIASES[token]
        if canon in seen:
            raise CLIError("duplicate argument: " + str(token))
        seen.add(canon)
    parser = argparse.ArgumentParser(prog="mutate_phase0", add_help=False)
    parser.add_argument("-h", "--help", action="store_true", dest="help")
    parser.add_argument("--verbose", action="store_true", dest="verbose")
    return parser.parse_args(argv)


def _canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _load_reference():
    """Load verify_phase0.py as a module to read its MUTATION_POINTS.

    Module-level code has no side effects (main is __main__-guarded), so
    this is read-only.
    """
    import importlib.util

    spec = importlib.util.spec_from_file_location(
        "verify_phase0_reference", VERIFY_PATH
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _run_source(source, argv, only=None):
    """Exec one verifier source in memory and run main(argv).

    Returns a behavior dict: exit code, captured stdout/stderr, parsed
    receipt (last stdout line), and any crash description. Nothing is
    written to disk.
    """
    namespace = {
        "__name__": "mutant_verify_phase0",
        "__file__": VERIFY_PATH,
        "MUTATION_MODE": True,
    }
    out = io.StringIO()
    err = io.StringIO()
    behavior = {
        "exit": None,
        "stdout": "",
        "stderr": "",
        "receipt": None,
        "crash": None,
    }
    with redirect_stdout(out), redirect_stderr(err):
        try:
            exec(compile(source, VERIFY_PATH, "exec"), namespace)
            if only is not None:
                namespace["CHECKS"] = [(key, fn) for key, fn in namespace["CHECKS"] if key == only]
                namespace["EXPECTED_CHECK_IDS"] = (only,)
            main_fn = namespace.get("main")
            if main_fn is None:
                behavior["crash"] = "mutant defines no main()"
            else:
                behavior["exit"] = main_fn(argv)
        except SystemExit as error:
            behavior["crash"] = "unexpected SystemExit: " + str(error.code)
        except Exception as error:
            behavior["crash"] = type(error).__name__ + ": " + str(error)
    behavior["stdout"] = out.getvalue()
    behavior["stderr"] = err.getvalue()
    if behavior["crash"] is None and "Traceback" in behavior["stderr"]:
        behavior["crash"] = "traceback in stderr"
    lines = behavior["stdout"].strip().splitlines()
    if lines:
        try:
            behavior["receipt"] = json.loads(lines[-1])
        except ValueError:
            behavior["receipt"] = None
    return behavior


def _classify_run(point, behavior, expected_ids=None):
    if expected_ids is None:
        expected_ids = _load_reference().EXPECTED_CHECK_IDS
    return classify_run(point, behavior, "verify_phase0", expected_ids)


def runtime_error_probe(target):
    """Inject an unexpected exception into a genuine targeted verifier check."""
    with open(VERIFY_PATH, encoding="utf-8") as handle:
        source = handle.read()
    reference = _load_reference()
    fn = dict(reference.CHECKS)[target]
    anchor = "def " + fn.__name__ + "():\n"
    if source.count(anchor) != 1:
        return False
    source = source.replace(anchor, anchor + '    raise RuntimeError("mutation classification probe")\n', 1)
    behavior = _run_source(source, [], only=target)
    result, detail = _classify_run({"target": target}, behavior, (target,))
    return result == "crash" and target in detail and "RuntimeError" in detail


def _classify_cli(point, behavior, expected_ids):
    """An admitted bad flag is a kill only when the process behaved cleanly."""
    if behavior["crash"] is not None:
        return "crash", behavior["crash"]
    exit_code = behavior["exit"]
    if exit_code not in (0, 1, 2):
        return "crash", "unexpected CLI exit"
    stderr = behavior["stderr"]
    stdout = behavior["stdout"]
    diagnostic = "verify_phase0: error: "
    if not stdout:
        if stderr and (not stderr.startswith(diagnostic) or len(stderr.splitlines()) != 1):
            return "crash", "unexpected CLI diagnostic"
        if exit_code == 2 and stderr:
            return "survivor", "CLI still rejects the invalid flags"
        return "killed", ""
    if stderr:
        return "crash", "unexpected CLI stderr"
    if stdout.startswith("usage: verify_phase0 "):
        return ("killed", "") if exit_code == 0 else ("crash", "invalid help exit")
    status, detail = _classify_run(point, behavior, expected_ids)
    if status == "crash":
        return status, detail
    if exit_code == 1:
        receipt = behavior["receipt"]
        if not any(key.startswith("chk_cli_") and result["status"] == "FAIL"
                   for key, result in receipt["results"].items()):
            return "misattributed", "suite failed outside the CLI controls"
    return "killed", ""


def main(argv):
    try:
        args = parse_argv(argv)
    except CLIError as error:
        sys.stderr.write("mutate_phase0: error: " + str(error) + "\n")
        return 2
    if args.help:
        sys.stdout.write(USAGE)
        return 0

    with open(VERIFY_PATH, "r", encoding="utf-8") as handle:
        source = handle.read()
    marker = source.index(LIST_MARKER)
    prefix = source[:marker]
    suffix = source[marker:]

    reference = _load_reference()
    points = list(reference.MUTATION_POINTS)
    unique_points = len({point["id"] for point in points}) == len(points)
    control = _run_source(source, [])
    control_status, _ = _classify_run(
        {"target": None}, control, reference.EXPECTED_CHECK_IDS
    )
    control_ok = control_status == "survivor"
    print("CONTROL run exit=" + str(control["exit"]) + " ok=" + str(control_ok))

    # Control CLI probes: the unmutated CLI must match the strict spec.
    cli_points = [p for p in points if p.get("probe") == "cli"]
    for point in cli_points:
        behavior = _run_source(source, point["argv"])
        spec_ok = (
            behavior["crash"] is None
            and behavior["exit"] == point["expect_exit"]
            and (behavior["stderr"] != "")
            == point.get("expect_stderr_nonempty", True)
        )
        print(
            "CONTROL cli "
            + repr(point["argv"])
            + " exit="
            + str(behavior["exit"])
            + " spec_ok="
            + str(spec_ok)
        )
        if not spec_ok:
            control_ok = False

    crash_probe_ok = runtime_error_probe("chk_f1_build_guards")
    print("CONTROL RuntimeError classified_as_crash=" + str(crash_probe_ok))
    results = []
    for point in points:
        try:
            with scoped_mutation(point):
                mutated = source
                if "module" not in point:
                    if point["old"] not in prefix:
                        raise ValueError("verifier mutation site is missing")
                    mutated = prefix.replace(point["old"], point["new"], 1) + suffix
                if point.get("probe") == "cli":
                    behavior = _run_source(mutated, point["argv"])
                    verdict, detail = _classify_cli(point, behavior, reference.EXPECTED_CHECK_IDS)
                else:
                    behavior = _run_source(mutated, [])
                    verdict, detail = _classify_run(point, behavior, reference.EXPECTED_CHECK_IDS)
        except Exception as error:
            verdict, detail = "crash", type(error).__name__ + ": " + str(error)
        results.append((point, verdict, detail))
        if verdict == "killed":
            print("KILLED " + point["id"])
        else:
            print(verdict.upper() + " " + point["id"] + " :: " + detail)
        if args.verbose and verdict == "killed":
            print("DETAIL " + point["id"] + " :: target=" + point["target"])

    killed = [p["id"] for p, v, _d in results if v == "killed"]
    survivors = [p["id"] for p, v, _d in results if v == "survivor"]
    misattributed = [p["id"] for p, v, _d in results if v == "misattributed"]
    crashes = [p["id"] for p, v, _d in results if v == "crash"]
    semantic_covered = {point["target"] for point, verdict, _detail in results
                        if verdict == "killed" and mutation_campaign(point) == "semantic"}
    check_ids = set(reference.EXPECTED_CHECK_IDS)
    uncovered = sorted(check_ids - semantic_covered)
    print("COVERAGE semantic_checks=" + str(len(semantic_covered))
          + " registered_checks=" + str(len(check_ids))
          + " semantic_uncovered=" + repr(uncovered))
    gates_ok = (
        control_ok
        and crash_probe_ok
        and unique_points
        and semantic_covered <= check_ids
        and set(reference.SEMANTIC_REQUIRED_CHECK_IDS) <= semantic_covered
        and len(survivors) == 0
        and len(misattributed) == 0
        and len(crashes) == 0
        and len(killed) == len(points)
    )
    print(
        "SUMMARY mutations="
        + str(len(results))
        + " killed="
        + str(len(killed))
        + " survivors="
        + str(len(survivors))
        + " misattributed="
        + str(len(misattributed))
        + " crashes="
        + str(len(crashes))
        + " gates_ok="
        + ("true" if gates_ok else "false")
    )
    campaigns = {}
    for point, verdict, _detail in results:
        name = mutation_campaign(point)
        counts = campaigns.setdefault(name, {"total": 0, "killed": 0})
        counts["total"] += 1
        counts["killed"] += int(verdict == "killed")
    receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "mutations_total": len(results),
        "killed": len(killed),
        "survivors": len(survivors),
        "misattributed": len(misattributed),
        "crashes": len(crashes),
        "survivor_ids": sorted(survivors),
        "misattributed_ids": sorted(misattributed),
        "crash_ids": sorted(crashes),
        "semantic_uncovered_check_ids": uncovered,
        "control_ok": control_ok,
        "gates_ok": gates_ok,
        "campaigns": campaigns,
        "runtime_error_probe": crash_probe_ok,
    }
    receipt["receipt_hash"] = _sha256_hex(_canonical_json(receipt))
    print(_canonical_json(receipt))
    if gates_ok:
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
