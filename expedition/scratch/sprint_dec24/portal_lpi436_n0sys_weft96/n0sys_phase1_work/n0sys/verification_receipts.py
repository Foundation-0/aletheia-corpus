"""Strict JSON and receipt validation for the local verification tools."""

import hashlib
import json
import re


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                      allow_nan=False)


def _object_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key: " + key)
        result[key] = value
    return result


def _reject_constant(token):
    raise ValueError("invalid JSON constant: " + token)


def parse_object(raw):
    value = json.loads(raw, object_pairs_hook=_object_pairs, parse_constant=_reject_constant)
    if not isinstance(value, dict):
        raise ValueError("expected a JSON object")
    return value


def signed(receipt):
    body = {key: value for key, value in receipt.items() if key != "receipt_hash"}
    digest = hashlib.sha256(canonical_json(body).encode("ascii")).hexdigest()
    return dict(body, receipt_hash=digest)


def stdout_receipt(stdout):
    """Parse the final JSON line and verify its canonical form and digest."""
    if type(stdout) is bytes:
        stdout = stdout.decode("utf-8")
    lines = stdout.splitlines()
    if not lines:
        raise ValueError("missing receipt line")
    receipt = parse_object(lines[-1])
    if signed(receipt) != receipt or canonical_json(receipt) != lines[-1]:
        raise ValueError("receipt is noncanonical or its digest disagrees")
    return receipt


def check_outcomes(receipt, tool, expected_ids, stdout):
    """Validate a verifier receipt against the registry and its outcome lines."""
    fields = {"tool", "schema_version", "checks_total", "checks_passed", "checks_failed",
              "ledger_ok", "execution", "results", "receipt_hash"}
    if set(receipt) != fields or receipt["tool"] != tool or receipt["schema_version"] != "0.1.0":
        raise ValueError("unexpected check receipt schema")
    results = receipt["results"]
    if (type(results) is not dict or set(results) != set(expected_ids)
            or receipt["execution"] != list(expected_ids) or receipt["ledger_ok"] is not True
            or len(expected_ids) != len(set(expected_ids))):
        raise ValueError("invalid check execution ledger")
    outcomes = {}
    for key in expected_ids:
        result = results[key]
        if (type(result) is not dict or set(result) != {"status", "detail"}
                or result["status"] not in ("PASS", "FAIL", "ERROR")):
            raise ValueError("invalid check result")
        status = result["status"]
        detail = result["detail"]
        if status == "PASS":
            if tool == "verify_phase0" and detail != "":
                raise ValueError("Phase 0 pass result has unexpected detail")
            if tool != "verify_phase0" and type(detail) is not dict:
                raise ValueError("check detail must be an object")
        elif type(detail) is not str or not detail:
            raise ValueError("failure detail must be a nonempty string")
        outcomes[key] = status
    observed = []
    for line in stdout.splitlines():
        match = re.match(r"^(PASS|FAIL|ERROR) (\S+)(?: |$)", line)
        if match:
            observed.append(match.groups())
    if observed != [(outcomes[key], key) for key in expected_ids]:
        raise ValueError("check output and execution ledger disagree")
    num_passed = sum(status == "PASS" for status in outcomes.values())
    for field, value in (("checks_total", len(expected_ids)), ("checks_passed", num_passed),
                         ("checks_failed", len(expected_ids) - num_passed)):
        if type(receipt[field]) is not int or receipt[field] != value:
            raise ValueError("check count disagrees with execution ledger")
    return outcomes


def mutation_campaign(point):
    if "module" in point:
        if point.get("probe") != "run" or not point.get("witness"):
            raise ValueError("implementation mutant requires a named check witness")
        return "semantic"
    if point.get("probe") == "cli":
        return "cli"
    return "verifier_semantic" if point.get("campaign") == "semantic" else "assertion_sensitivity"


def successful_mutations(receipt, tool, expected_points, check_ids, required_checks, stdout):
    """Require concrete successful controls and one kill per declared mutant."""
    fields = {"tool", "schema_version", "mutations_total", "killed", "survivors", "misattributed",
              "crashes", "survivor_ids", "misattributed_ids", "crash_ids", "semantic_uncovered_check_ids",
              "control_ok", "gates_ok", "campaigns", "runtime_error_probe", "receipt_hash"}
    if set(receipt) != fields or receipt["tool"] != tool or receipt["schema_version"] != "0.1.0":
        raise ValueError("unexpected mutation receipt schema")
    if any(receipt[key] is not True for key in ("control_ok", "gates_ok", "runtime_error_probe")):
        raise ValueError("mutation controls did not pass")
    counts = {"mutations_total": len(expected_points), "killed": len(expected_points),
              "survivors": 0, "misattributed": 0, "crashes": 0}
    if any(type(receipt[key]) is not int or receipt[key] != count for key, count in counts.items()):
        raise ValueError("unexpected mutation counts")
    if any(receipt[key] != [] for key in ("survivor_ids", "misattributed_ids", "crash_ids")):
        raise ValueError("mutation results include failures")
    campaigns = {}
    covered = set()
    for point in expected_points:
        campaign = mutation_campaign(point)
        campaigns[campaign] = campaigns.get(campaign, 0) + 1
        if campaign == "semantic":
            covered.add(point["target"])
    if (not covered <= set(check_ids) or not set(required_checks) <= covered
            or receipt["semantic_uncovered_check_ids"] != sorted(set(check_ids) - covered)):
        raise ValueError("incorrect or incomplete semantic mutation coverage")
    if canonical_json(receipt["campaigns"]) != canonical_json({
        key: {"total": count, "killed": count} for key, count in campaigns.items()
    }):
        raise ValueError("missing or invalid mutation campaign totals")
    ids = [point["id"] for point in expected_points]
    killed = [line.split()[1] for line in stdout.splitlines() if line.startswith("KILLED ")]
    if killed != ids or len(set(ids)) != len(ids) or "CONTROL run exit=0 ok=True" not in stdout.splitlines():
        raise ValueError("mutation stdout disagrees with the declared campaign")
