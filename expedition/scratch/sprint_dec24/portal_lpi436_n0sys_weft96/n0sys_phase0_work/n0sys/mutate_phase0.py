"""n0sys Phase 0 in-memory adversarial mutation suite.

Mutation-testing harness for n0sys/verify_phase0.py. Every mutation point
declared in verify_phase0.MUTATION_POINTS is applied as a single textual
mutation to the verifier source, the mutated verifier is re-executed
ENTIRELY IN MEMORY (exec of the compiled source string — no temp files in
the CWD or /tmp, no subprocesses, no bytecode caches), and the mutant's
behavior is classified:

  killed        the mutant fails cleanly and the failure is attributed to
                the targeted check (or CLI layer) — the mutation is detected
  survivor      the mutant behaves identically to the unmutated verifier —
                the mutation point is not load-bearing (gate failure)
  misattributed the mutant fails cleanly but the failure is blamed on the
                wrong check / wrong layer (gate failure)
  crash         the mutant raises, tracebacks, or exits outside the clean
                code set (gate failure)

Gates: 0 survivors, 0 misattributed, 0 crashes, control run clean, and
every registered check covered by at least one mutation point.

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


def _run_source(source, argv):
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
            main_fn = namespace.get("main")
            if main_fn is None:
                behavior["crash"] = "mutant defines no main()"
            else:
                behavior["exit"] = main_fn(argv)
        except SystemExit as error:
            behavior["exit"] = error.code if type(error.code) is int else 1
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


def _classify_run(point, behavior):
    """Classify a full-suite ('run') probe mutant."""
    if behavior["crash"] is not None:
        return "crash", behavior["crash"]
    exit_code = behavior["exit"]
    if exit_code == 2:
        return "misattributed", "CLI layer rejected the run probe"
    if exit_code not in (0, 1):
        return "crash", "exit code " + str(exit_code)
    receipt = behavior["receipt"] or {}
    failed = receipt.get("failed_check_ids") or []
    if exit_code == 0:
        return "survivor", "mutant passed the full suite"
    if point["target"] in failed:
        return "killed", ""
    return "misattributed", (
        "failed checks " + repr(failed) + " do not include target "
        + point["target"]
    )


def _classify_cli(point, behavior):
    """Classify an adversarial-CLI probe mutant against the strict spec."""
    if behavior["crash"] is not None:
        return "crash", behavior["crash"]
    exit_code = behavior["exit"]
    if exit_code not in (0, 1, 2):
        return "crash", "exit code " + str(exit_code)
    expect_exit = point["expect_exit"]
    expect_err = point.get("expect_stderr_nonempty", True)
    err_nonempty = behavior["stderr"] != ""
    if exit_code == expect_exit and err_nonempty == expect_err:
        return "survivor", (
            "CLI behavior identical to spec on probe " + repr(point["argv"])
        )
    if exit_code == 1:
        receipt = behavior["receipt"] or {}
        failed = receipt.get("failed_check_ids") or []
        cli_failed = [c for c in failed if c.startswith("chk_cli_")]
        if not cli_failed:
            return "misattributed", (
                "suite failed on non-CLI checks " + repr(failed)
            )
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
    check_ids = [cid for cid, _fn in reference.CHECKS]

    # Coverage gate: every registered check must be targeted.
    targeted = set(p["target"] for p in points)
    uncovered = [cid for cid in check_ids if cid not in targeted]
    print(
        "COVERAGE checks="
        + str(len(check_ids))
        + " mutation_points="
        + str(len(points))
        + " uncovered="
        + repr(uncovered)
    )

    # Control run: the unmutated verifier must pass cleanly in-memory.
    control = _run_source(source, [])
    control_ok = (
        control["crash"] is None
        and control["exit"] == 0
        and (control["receipt"] or {}).get("checks_failed") == 0
    )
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

    results = []
    for point in points:
        mutated = prefix.replace(point["old"], point["new"], 1) + suffix
        try:
            compile(mutated, VERIFY_PATH, "exec")
        except SyntaxError as error:
            results.append((point, "crash", "mutant does not compile: " + str(error)))
            print("CRASH " + point["id"] + " :: does not compile")
            continue
        if point.get("probe") == "cli":
            behavior = _run_source(mutated, point["argv"])
            verdict, detail = _classify_cli(point, behavior)
        else:
            behavior = _run_source(mutated, [])
            verdict, detail = _classify_run(point, behavior)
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
    gates_ok = (
        control_ok
        and not uncovered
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
        "uncovered_check_ids": sorted(uncovered),
        "control_ok": control_ok,
        "gates_ok": gates_ok,
    }
    receipt["receipt_hash"] = _sha256_hex(_canonical_json(receipt))
    print(_canonical_json(receipt))
    if gates_ok:
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
