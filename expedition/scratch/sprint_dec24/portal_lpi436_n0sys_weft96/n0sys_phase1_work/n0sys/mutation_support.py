"""Shared classification and scoped source changes for mutation campaigns."""

from contextlib import contextmanager
from importlib import import_module
import inspect
import textwrap
from unittest.mock import patch

from n0sys.verification_receipts import check_outcomes, stdout_receipt


def classify_run(point, behavior, tool, expected_ids):
    if behavior["crash"] is not None or behavior["stderr"] or behavior["exit"] not in (0, 1):
        return "crash", behavior["crash"] or "unexpected process output or exit"
    try:
        receipt = stdout_receipt(behavior["stdout"])
        outcomes = check_outcomes(receipt, tool, expected_ids, behavior["stdout"])
    except (ValueError, TypeError, KeyError) as error:
        return "crash", "malformed check receipt: " + str(error)
    if any(status == "ERROR" for status in outcomes.values()):
        key = next(key for key, status in outcomes.items() if status == "ERROR")
        return "crash", key + " reported " + receipt["results"][key]["detail"]
    failed = [key for key, status in outcomes.items() if status == "FAIL"]
    if bool(failed) != (behavior["exit"] == 1):
        return "crash", "check receipt disagrees with exit code"
    if not failed:
        return "survivor", "mutant passed the check suite"
    if point["target"] not in failed:
        return "misattributed", "semantic failures were " + repr(failed)
    witness = point.get("witness")
    if witness is not None and witness not in receipt["results"][point["target"]]["detail"]:
        return "misattributed", "target failed before reaching its semantic witness"
    return "killed", ""


@contextmanager
def scoped_mutation(point):
    """Patch a single implementation function for the duration of the probe."""
    if "module" not in point:
        yield
        return
    parent = import_module(point["module"])
    names = point["function"].split(".")
    for name in names[:-1]:
        parent = getattr(parent, name)
    descriptor = inspect.getattr_static(parent, names[-1])
    function = inspect.unwrap(getattr(parent, names[-1]))
    source = textwrap.dedent(inspect.getsource(function))
    old = point["old"]
    if source.count(old) != 1:
        raise ValueError("implementation mutation must match one source site")
    mutated = source.replace(old, point["new"], 1)
    namespace = dict(function.__globals__)
    exec(compile(mutated, inspect.getfile(function), "exec"), namespace)
    replacement = namespace[function.__name__]
    if isinstance(descriptor, staticmethod) and not isinstance(replacement, staticmethod):
        replacement = staticmethod(replacement)
    with patch.object(parent, names[-1], replacement):
        yield
