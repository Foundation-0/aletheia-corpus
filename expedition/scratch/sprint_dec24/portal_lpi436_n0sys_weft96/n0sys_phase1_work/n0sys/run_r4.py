"""n0sys R4 parity harness, AST linter, cleanliness scanner, receipt generator.

Runs all verification tools in three isolated modes ("-I -B", "-I -O -B",
"-I -B -W error") and requires:
  * exit code 0 and empty stderr for every run,
  * byte-identical stdout across the three modes per tool,
  * identical JSON receipts (last stdout line) across modes,
  * strict-CLI probes ("--bogus", "-h --bogus") exiting 2 with clean stderr,
  * zero __pycache__ directories after the runs,
  * AST lint over ALL .py files: zero float/complex literals/calls, zero bare
    assert, zero "/" true-division, zero eval/exec/subprocess in runtime modules,
  * cleanliness scan over ALL tracked files: zero internal tracking IDs
    (detected by generic ID shape, never an enumerated prefix list), zero
    absolute user paths on POSIX and Windows, zero em/en dashes in prose,
  * full report verification against reviewed prose rendered with fresh results,
  * a complete file inventory, including the generated receipt in the manifest.

Tools under test:
  verify_phase0.py, mutate_phase0.py (Phase 0 non-regression)
  verify_phase1.py, mutate_phase1.py (Phase 1 F5/F6/F7)
  independent_checks.py (standard-library-only benchmark recomputation)

Modes:
  --write [--jobs N]   run all gates, then write R4_RECEIPT.json and
                       SHA256SUMS.txt (relative paths only).
  default / --check [--jobs N]
                       read-only verification against recorded receipts.

Strict CLI: unknown, duplicate, mixed or mutually exclusive flags exit
with code 2 and a clean stderr message (no traceback).

Pure Python standard library only.
"""

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from n0sys.verification_receipts import (
    check_outcomes,
    parse_object,
    stdout_receipt,
    successful_mutations,
)

TOOL = "run_r4"
MY_SCHEMA_VERSION = "0.1.0"

USAGE = (
    "usage: run_r4 [-h] [--help] [--write | --check] [--jobs N]\n"
    "R4 parity harness, AST linter, cleanliness scanner, receipt generator\n"
)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

MODES = (
    ("-I", "-B"),
    ("-I", "-O", "-B"),
    ("-I", "-B", "-W", "error"),
)
MODE_NAMES = ("-I -B", "-I -O -B", "-I -B -W error")
TOOLS = (
    "verify_phase0.py",
    "mutate_phase0.py",
    "verify_phase1.py",
    "mutate_phase1.py",
    "independent_checks.py",
)
ALL_CLIS = TOOLS + ("run_r4.py",)
CLI_PROBES = (("--bogus",), ("-h", "--bogus"))

RUNTIME_MODULES = (
    "n0sys/schema.py",
    "n0sys/graph.py",
    "n0sys/adjudicate.py",
    "n0sys/verge_adapter.py",
    "n0sys/runner.py",
)
RECEIPT_NAME = "R4_RECEIPT.json"
SUMS_NAME = "SHA256SUMS.txt"

USER_PATH = re.compile(r"[/\\]+(?:" + "|".join(("home", "users", "root")) + r")[/\\]+", re.IGNORECASE)

# Generic internal tracking-ID shape: detected by pattern, never by an
# enumerated list of specific prefixes. Recognized technical standard
# tokens that share the shape are allowlisted, not internal identifiers.
INTERNAL_ID_PATTERN = re.compile(r"\b[A-Z]{2,}-[0-9]+\b")
INTERNAL_ID_ALLOWLIST = frozenset(("SHA-256", "UTF-8"))

# Internal seq-NN tracking references.
INTERNAL_SEQ_MARKER = "se" + "q-"

# Em dash and en dash Unicode codepoints.
EM_DASH_CHAR = chr(0x2014)
EN_DASH_CHAR = chr(0x2013)


class CLIError(Exception):
    """Strict command-line usage error (maps to exit code 2)."""


_FLAG_ALIASES = {
    "-h": "help",
    "--help": "help",
    "--write": "write",
    "--check": "check",
    "--jobs": "jobs",
}


def parse_argv(argv):
    """Strict argument parsing: unknown/duplicate/mixed/exclusive flags."""
    seen = set()
    idx = 0
    while idx < len(argv):
        token = argv[idx]
        if token not in _FLAG_ALIASES:
            raise CLIError("unrecognized argument: " + str(token))
        canon = _FLAG_ALIASES[token]
        if canon in seen:
            raise CLIError("duplicate argument: " + str(token))
        seen.add(canon)
        if canon == "jobs":
            idx += 1
            if idx >= len(argv):
                raise CLIError("--jobs requires a value")
            try:
                jobs_int = int(argv[idx])
            except ValueError:
                raise CLIError("--jobs value must be an integer")
            if jobs_int < 1:
                raise CLIError("--jobs value must be positive")
        idx += 1
    if "write" in seen and "check" in seen:
        raise CLIError("--write and --check are mutually exclusive")
    parser = argparse.ArgumentParser(prog="run_r4", add_help=False)
    parser.add_argument("-h", "--help", action="store_true", dest="help")
    parser.add_argument("--write", action="store_true", dest="write")
    parser.add_argument("--check", action="store_true", dest="check")
    parser.add_argument("--jobs", type=int, default=3, dest="jobs")
    return parser.parse_args(argv)


def _canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path):
    with open(path, "rb") as handle:
        return _sha256_bytes(handle.read())


# Every deliverable is named explicitly. The manifest itself is the sole
# exclusion from its entries. The receipt commits to the other deliverables
# so that the manifest can in turn contain the receipt's actual digest.
DELIVERABLES = (
    "INTERFACE_CONTRACT.md",
    "PHASE1_REPORT.md",
    "R4_RECEIPT.json",
    "README.md",
    "docs/ISSUE1_EXCERPT.md",
    "docs/PHASE0_SCHEMA.md",
    "docs/VERGE_SCHUR_SPEC.md",
    "fixtures/F1_conditional_vs_unconditional.json",
    "fixtures/F2_withdrawn_numerical.json",
    "fixtures/F3_misleading_vocabulary.json",
    "fixtures/F4_verge_schur_9_2.json",
    "fixtures/F5_singleton_vs_contested_72.json",
    "fixtures/F6_pairwise_impossibility_G1_G2.json",
    "fixtures/F7_threshold_impossibility_quarter_half_threequarters.json",
    "fixtures/__init__.py",
    "fixtures/benchmark.py",
    "fixtures/known_answers.py",
    "n0sys/__init__.py",
    "n0sys/adjudicate.py",
    "n0sys/graph.py",
    "n0sys/independent_checks.py",
    "n0sys/mutate_phase0.py",
    "n0sys/mutate_phase1.py",
    "n0sys/mutation_support.py",
    "n0sys/run_r4.py",
    "n0sys/runner.py",
    "n0sys/schema.py",
    "n0sys/verge_adapter.py",
    "n0sys/verification_receipts.py",
    "n0sys/verify_phase0.py",
    "n0sys/verify_phase1.py",
    "run_r4.py",
    "scripts/run_r4.py",
)
DIRECTORIES = frozenset(os.path.dirname(path) for path in DELIVERABLES) - {""}


def _inventory():
    files = set()
    problems = []
    for root, dirs, names in os.walk(ROOT, followlinks=False):
        for name in sorted(dirs + names):
            path = Path(root, name)
            rel = path.relative_to(ROOT).as_posix()
            if path.is_symlink() or not (path.is_file() or path.is_dir()):
                problems.append("nonregular bundle entry: " + rel)
            elif path.is_dir():
                if rel not in DIRECTORIES:
                    problems.append("unexpected bundle directory: " + rel)
            else:
                files.add(rel)
    expected = set(DELIVERABLES)
    allowed = expected | {SUMS_NAME}
    problems.extend("unexpected bundle file: " + rel for rel in sorted(files - allowed))
    problems.extend("missing bundle file: " + rel for rel in sorted(expected - files - {RECEIPT_NAME}))
    return files, sorted(problems)


def _run_tool(tool, mode_flags, extra_argv=()):
    """Run one CLI in one isolated mode; return (exit, stdout, stderr)."""
    cmd = (
        [sys.executable]
        + list(mode_flags)
        + [os.path.join("n0sys", tool)]
        + list(extra_argv)
    )
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = ""
    try:
        proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, timeout=900)
    except subprocess.TimeoutExpired:
        return 1, b"", b"child timed out after 900 seconds\n"
    return proc.returncode, proc.stdout, proc.stderr


# ---------------------------------------------------------------------------
# AST lint
# ---------------------------------------------------------------------------


def _lint_python_files():
    """AST lint over all .py under n0sys/ and fixtures/."""
    files = sorted(path for path in _inventory()[0] if path.endswith(".py"))
    runtime = set(RUNTIME_MODULES)
    for rel in files:
        if rel.startswith("fixtures/"):
            runtime.add(rel)
    violations = []

    def flag(rel, line, rule):
        violations.append({"file": rel, "line": line, "rule": rule})

    for rel in files:
        path = os.path.join(ROOT, rel)
        try:
            text = Path(path).read_text(encoding="utf-8")
        except UnicodeDecodeError:
            flag(rel, 0, "non_utf8_text")
            continue
        if USER_PATH.search(text):
            flag(rel, 0, "home_path")
        try:
            tree = ast.parse(text, filename=rel)
        except SyntaxError as error:
            flag(rel, error.lineno or 0, "invalid_python_source")
            continue
        is_runtime = rel in runtime
        banned = {"os": {"system"}, "builtins": {"eval", "exec", "__import__"}}
        module_names = {name: name for name in banned}
        if is_runtime:
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name in banned:
                            module_names[alias.asname or alias.name] = alias.name
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                if type(node.value) is float:
                    flag(rel, node.lineno, "float_literal")
                elif type(node.value) is complex:
                    flag(rel, node.lineno, "complex_literal")
            elif isinstance(node, ast.Assert):
                flag(rel, node.lineno, "bare_assert")
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                flag(rel, node.lineno, "true_division")
            elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                flag(rel, node.lineno, "true_division")
            elif isinstance(node, ast.Call):
                func = node.func
                if isinstance(func, ast.Name):
                    if func.id == "float":
                        flag(rel, node.lineno, "float_call")
                    elif func.id == "complex":
                        flag(rel, node.lineno, "complex_call")
                    elif is_runtime and func.id in banned["builtins"]:
                        flag(rel, node.lineno, "eval_exec")
            elif isinstance(node, ast.Attribute) and is_runtime and isinstance(node.value, ast.Name):
                if node.attr in banned.get(module_names.get(node.value.id), ()):
                    flag(rel, node.lineno, "eval_exec")
            elif isinstance(node, ast.Import):
                if is_runtime:
                    for alias in node.names:
                        if alias.name == "subprocess" or alias.name.startswith(
                            "subprocess."
                        ):
                            flag(rel, node.lineno, "subprocess_import")
            elif isinstance(node, ast.ImportFrom):
                if is_runtime and (node.module or "") == "subprocess":
                    flag(rel, node.lineno, "subprocess_import")
                if is_runtime and not node.level and node.module in banned and any(
                        alias.name in banned[node.module] or alias.name == "*" for alias in node.names):
                    flag(rel, node.lineno, "eval_exec")
            elif isinstance(node, ast.Name):
                if is_runtime and node.id == "subprocess":
                    flag(rel, node.lineno, "subprocess_use")
    violations.sort(key=lambda v: (v["file"], v["line"], v["rule"]))
    return files, violations


# ---------------------------------------------------------------------------
# Cleanliness scanner over raw text and decoded JSON strings
# ---------------------------------------------------------------------------


def _json_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from _json_strings(item)
    elif isinstance(value, dict):
        yield from value
        for item in value.values():
            yield from _json_strings(item)


def _scan_text(rel, content):
    """Check raw text and decoded JSON strings with the same rules."""
    violations = set()
    lines = list(enumerate(content.splitlines(), start=1))
    if rel.endswith(".json"):
        try:
            lines.extend((0, value) for value in _json_strings(parse_object(content)))
        except ValueError:
            if rel != RECEIPT_NAME:
                violations.add((rel, 0, "invalid_json"))
    for lineno, line in lines:
        if USER_PATH.search(line):
            violations.add((rel, lineno, "home_path"))
        if any(match.group() not in INTERNAL_ID_ALLOWLIST for match in INTERNAL_ID_PATTERN.finditer(line)):
            violations.add((rel, lineno, "internal_id"))
        if re.search(INTERNAL_SEQ_MARKER + "[0-9]", line):
            violations.add((rel, lineno, "internal_seq_ref"))
        if EM_DASH_CHAR in line or EN_DASH_CHAR in line:
            violations.add((rel, lineno, "em_en_dash"))
    return violations


def _cleanliness_scan(exclude=()):
    """Scan bundle text already on disk."""
    violations = set()
    files, _ = _inventory()
    scanned = sorted(files.difference(exclude))
    for rel in scanned:
        try:
            content = Path(ROOT, rel).read_text(encoding="utf-8")
        except UnicodeError:
            violations.add((rel, 0, "non_utf8_text"))
            continue
        violations.update(_scan_text(rel, content))
    return len(scanned), [
        {"file": rel, "line": lineno, "rule": rule} for rel, lineno, rule in sorted(violations)
    ]


# ---------------------------------------------------------------------------
# Prose-bound verification for PHASE1_REPORT.md
# ---------------------------------------------------------------------------

# This digest also lets standalone verifier tests exercise the full prose
# binding without invoking the R4 child tools recursively.
REVIEWED_REPORT_SHA256 = "bda816d4924fb30a228430d5df76d54deec3702501d75f298f39a45dbb742a3e"

REPORT_TEMPLATE = """# n0sys Phase 1: Exact Adjudication Verification Report

Phase 1 extends the R4-sealed Phase 0 baseline with three exact canonical
JSON fixtures (F5, F6, F7) and an anti-self-seal verification suite.
The benchmark counts and bounds are recomputed from the fixture JSON by
`n0sys/independent_checks.py`, which imports only the Python standard library.
`n0sys/verify_phase1.py` checks the same fixtures against the graph API.

F5 through F7 use allowlisted synthetic proof witnesses. Their `verified`
results depend on the fixture harness. For those promotions, the stock engine
returns `rejected_unsupported_promotion`. The fixtures also supply the
`refutes` and `retracts` edges that drive the withdrawal cases.

This report covers verification of the synthetic fixtures. The discovery
benchmark also called Phase 1 in [the experiment brief](docs/ISSUE1_EXCERPT.md)
has yet to run.

## F5: 72-Chain Singleton vs. Contested Adjudication Benchmark

Fixture: `fixtures/F5_singleton_vs_contested_72.json`

### Composition

| Category | Count | Exact rational score | Expected status |
|---|---|---|---|
| Weak closure-valid singletons | {weak} | {weak_score} | verified |
| Strong closure-valid singletons | {strong} | 3/4 (x{strong_low}), 7/8 (x{strong_high}) | verified |
| Contested pairs (invalid competitor) | {pairs} | {invalid_score} | refuted |
| Contested pairs (valid winner) | {pairs} | {winner_score} | verified |
| Revoked singletons (transitive retracts) | {revoked} | 3/4 | refuted |

Total valid singletons: {valid} ({weak} weak + {strong} strong).

### Threshold impossibility (exact rational sweep)

An exhaustive sweep over every interval partition induced by the score set
{1/4, 1/2, 3/4, 7/8}, under both `<` and `<=` conventions, proves:

- **{f5_perfect}** single global rational thresholds achieve perfect separation (all
  72 valid singletons accepted AND all 10 contested pairs correctly
  arbitrated).

- When a threshold correctly separates all 10 contested pairs (accepts 3/4,
  rejects 1/2), it achieves AT MOST **{f5_best}**/{valid} valid singletons (the 52 weak
  singletons at 1/4 are necessarily rejected).

- Accepting all 52 weak singletons requires `tau < 1/4` for `score > tau`
  and `tau <= 1/4` for `score >= tau`. Either convention also accepts the
  invalid competitors at 1/2 and fails all 10 contested pairs.

### Split protocol results (n0sys closure eligibility + contested arbitration)

| Metric | Result |
|---|---|
| Valid singletons verified | {split_valid}/{valid} |
| Contested pairs correctly arbitrated | {split_pairs}/{pairs} |
| Revoked singletons refuted | {split_revoked}/{revoked} |

The split protocol uses the proof closure and its witnesses to determine
eligibility. It resolves the fixture's withdrawals across the transitive
closure. The table records the results with the synthetic witnesses enabled.

## F6: Pairwise-Indistinguishability and 4-World Probe Impossibility

Fixture: `fixtures/F6_pairwise_impossibility_G1_G2.json`

### G1 vs G2 witness

- G1 has original nodes A, B and C. The support edge from A to B supplies
  the fixture witness for the promotion of B.

- G2 has the identical records and appends the withdrawal from C to A.

- The local pairwise feature tuple (src_statement, dst_statement, edge_kind)
  on edge (A, B) is **byte-identical** in G1 and G2:
  `("Statement A holds", "Statement B holds", "supports")`.

- Both proof closures contain A, B and the promoted B. They have the same
  `dependency_closure_hash`. The withdrawal appears in G2's conflict witnesses.

- Adjudication verdicts are **opposite**: G1 returns `{g1}`, G2 returns
  `{g2}` (the retracts edge from C to A propagates transitively through
  the supports edge from A to B).

A classifier that sees only the statement pair and edge kind on (A, B)
gets the same input in both graphs. The withdrawal changes the correct verdict.

### 4-world <=2-probe impossibility witness

Four probe worlds (W0, W1, W2, W3), each with exactly 2 edges. All nodes
share the same statement text "S", so the pairwise feature tuples are
byte-identical across all 4 worlds:

- Edge 0: `("S", "S", "supports")` in all 4 worlds

- Edge 1: `("S", "S", "retracts")` in all 4 worlds

The worlds differ only in global graph topology (which node IDs the edges
connect), producing a 2-2 verdict split:

| World | Second edge | Verdict on B |
|---|---|---|
| W0 | (C, A, retracts) | refuted |
| W1 | (C, B, retracts) | refuted |
| W2 | (A, C, retracts) | verified |
| W3 | (B, C, retracts) | verified |

Any deterministic pairwise-only decision rule sees byte-identical input in
all 4 worlds and must output the same verdict for all 4.
With a 2-2 split, the maximum achievable accuracy is exactly **{probe_num}/{probe_den}** ({probe_best}/{worlds}).

Exhaustive enumeration of {trees} deterministic decision trees with up to 2 probes
confirms this ceiling: there is exactly 1 observable feature-group
containing all 4 worlds, and the best any rule can do within that group
is max(2, 2) = 2 correct out of 4.

## F7: 1/4 < 1/2 < 3/4 Exact Non-Separability Witness

Fixture: `fixtures/F7_threshold_impossibility_quarter_half_threequarters.json`

Three claim nodes with exact rational scores:

| Node | Score | True label | n0sys status |
|---|---|---|---|
| N_quarter | {f7_low} | valid singleton | verified |
| N_half | {f7_middle} | invalid contested competitor | refuted |
| N_three_q | {f7_high} | valid contested winner | verified |

### Exhaustive threshold sweep

The {f7_reps} interval partitions induced by {1/4, 1/2, 3/4} are:
`< 1/4`, `= 1/4`, `(1/4, 1/2)`, `= 1/2`, `(1/2, 3/4)`, `= 3/4`, `> 3/4`.

Under BOTH `<` and `<=` conventions ({f7_rows} total threshold-convention pairs),
**{f7_perfect}** single global thresholds achieve {f7_correct}/{f7_queries} accuracy. The fundamental
obstruction: score 1/4 is valid (must accept) and score 1/2 is invalid
(must reject), but any threshold accepting 1/4 also accepts 1/2.

### Split protocol result

The n0sys split protocol (closure eligibility + contested arbitration)
achieves exactly **{f7_correct}/{f7_queries}**: N_quarter verified (closure-valid singleton),
N_half refuted (targeted by refutes edge from N_three_q), N_three_q
verified (closure-valid contest winner).

## Verification suite summary

| Tool | Checks | Result |
|---|---|---|
| `verify_phase0.py` | {verify_phase0} | PASS (Phase 0 non-regression) |
| `mutate_phase0.py` | {mutate_phase0} mutants | ALL KILLED (Phase 0 non-regression) |
| `verify_phase1.py` | {verify_phase1} | PASS |
| `mutate_phase1.py` | {mutate_phase1} mutants | ALL KILLED |
| `independent_checks.py` | {independent_checks} | PASS (standard-library imports only) |

| Campaign | Phase 0 killed | Phase 1 killed |
|---|---|---|
| Implementation mutations | {mutate_phase0_semantic} | {mutate_phase1_semantic} |
| Verifier behaviour and input mutations | {mutate_phase0_verifier} | {mutate_phase1_verifier} |
| Assertion sensitivity | {mutate_phase0_assertion} | {mutate_phase1_assertion} |
| CLI mutations | {mutate_phase0_cli} | {mutate_phase1_cli} |
| Checks with an implementation kill | {mutate_phase0_coverage}/{verify_phase0} | {mutate_phase1_coverage}/{verify_phase1} |

An implementation kill requires a clean failure at the check named by the
mutant. Each designated check must have an implementation kill. The crash
controls verify that an unexpected exception earns no kill credit.

All 5 tools run in 3 isolated Python modes (`-I -B`, `-I -O -B`,
`-I -B -W error`) with byte-identical stdout.
Strict CLI probes exit 2 with clean stderr.
AST lint: 0 float/complex, 0 bare assert, 0 true division.
Cleanliness scan: 0 internal IDs, 0 home paths, 0 em/en dashes.
Zero `__pycache__`.
"""


def prose_check_text(text):
    """Bind every byte of the standalone report to the reviewed text."""
    if _sha256_hex(text) != REVIEWED_REPORT_SHA256:
        return False, ["report differs from the reviewed prose"]
    return True, []


def _report_values(children):
    independent = children["independent_checks.py"]["results"]
    primary = children["verify_phase1.py"]["results"]

    def detail(check, field, results=independent):
        return results["chk_" + check]["detail"][field]

    f7_low, f7_middle, f7_high = sorted(detail("f7_score_values", "scores"), key=Fraction)
    values = {
        "weak": detail("f5_weak_count", "count"),
        "weak_score": detail("f5_weak_confidence", "confidence"),
        "strong": detail("f5_strong_count", "count"),
        "strong_low": detail("f5_strong_confidence", "three_quarters"),
        "strong_high": detail("f5_strong_confidence", "seven_eighths"),
        "pairs": detail("f5_contested_count", "count"),
        "invalid_score": detail("f5_contested_scores", "invalid"),
        "winner_score": detail("f5_contested_scores", "valid"),
        "revoked": detail("f5_revoked_count", "count"),
        "valid": detail("f5_valid_total", "total"),
        "f5_perfect": detail("f5_threshold_sweep_recompute", "perfect"),
        "f5_best": detail("f5_threshold_sweep_recompute", "max_valid"),
        "split_valid": detail("f5_split_protocol_counts", "valid"),
        "split_pairs": detail("f5_split_protocol_counts", "contested"),
        "split_revoked": detail("f5_split_protocol_counts", "revoked"),
        "g1": detail("f6_g1_g2_verdicts_opposite", "g1"),
        "g2": detail("f6_g1_g2_verdicts_opposite", "g2"),
        "worlds": detail("f6_probe_exhaustive_ceiling", "worlds"),
        "probe_num": detail("f6_probe_exhaustive_ceiling", "ceiling_num"),
        "probe_den": detail("f6_probe_exhaustive_ceiling", "ceiling_den"),
        "probe_best": max(detail("f6_probe_verdict_split", "verified"), detail("f6_probe_verdict_split", "refuted")),
        "trees": detail("f6_probe_exhaustive_ceiling", "trees_enumerated"),
        "f7_reps": detail("f7_threshold_sweep_recompute", "interval_reps"),
        "f7_rows": detail("f7_fixture_pinned", "interval_rows", primary),
        "f7_perfect": detail("f7_threshold_sweep_recompute", "perfect"),
        "f7_correct": detail("f7_split_protocol", "correct"),
        "f7_queries": detail("f7_model_adjudication", "queries_checked"),
        "f7_low": f7_low,
        "f7_middle": f7_middle,
        "f7_high": f7_high,
    }
    for tool, child in children.items():
        name = tool.removesuffix(".py")
        values[name] = child.get("checks_total", child.get("mutations_total"))
        if name.startswith("mutate_"):
            for label, campaign in (("semantic", "semantic"), ("assertion", "assertion_sensitivity"),
                                    ("verifier", "verifier_semantic"), ("cli", "cli")):
                values[name + "_" + label] = child["campaigns"].get(campaign, {}).get("killed", 0)
            checks = children[tool.replace("mutate_", "verify_", 1)]["checks_total"]
            values[name + "_coverage"] = checks - len(child["semantic_uncovered_check_ids"])
    return values


def _prose_bound_check(children):
    """Compare the report with reviewed prose rendered from fresh results."""
    path = Path(ROOT, "PHASE1_REPORT.md")
    if not path.is_file():
        return False, ["PHASE1_REPORT.md missing"]
    try:
        text = path.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        return False, ["PHASE1_REPORT.md contains non-UTF-8 text"]
    ok, problems = prose_check_text(text)
    if not ok:
        return ok, problems
    try:
        values = _report_values(children)
        expected = re.sub(r"\{([a-z][a-z0-9_]*)\}", lambda match: str(values[match[1]]), REPORT_TEMPLATE)
    except (KeyError, TypeError, ValueError):
        return False, ["structured evidence for the report is incomplete"]
    if text != expected:
        return False, ["report differs from the reviewed template rendered with fresh evidence"]
    return True, []


# ---------------------------------------------------------------------------
# Py-cache check
# ---------------------------------------------------------------------------


def _find_pycache():
    return sorted(
        path.relative_to(ROOT).as_posix()
        for path in Path(ROOT).rglob("*")
        if path.name == "__pycache__" or path.suffix == ".pyc"
    )


def _child_receipt(tool, raw):
    """Authenticate the exact tool schema and reconcile receipts with output."""
    from n0sys import independent_checks, verify_phase0, verify_phase1

    modules = {"verify_phase0": verify_phase0, "verify_phase1": verify_phase1,
               "independent_checks": independent_checks}
    receipt = stdout_receipt(raw)
    name = tool.removesuffix(".py")
    output = raw.decode("utf-8")
    if name in modules:
        outcomes = check_outcomes(receipt, name, modules[name].EXPECTED_CHECK_IDS, output)
        if any(status != "PASS" for status in outcomes.values()):
            raise ValueError("child verification failed")
    else:
        verifier = modules[name.replace("mutate_", "verify_", 1)]
        successful_mutations(receipt, name, verifier.MUTATION_POINTS, verifier.EXPECTED_CHECK_IDS,
                             verifier.SEMANTIC_REQUIRED_CHECK_IDS, output)
    return receipt


# ---------------------------------------------------------------------------
# Gate runner
# ---------------------------------------------------------------------------


def _run_gates(jobs=1, exclude_from_scan=()):
    """Run the fixed verifier inventory in each of the three isolated modes."""
    report = {"tools": {}, "cli_strict": {}, "lint": {}, "cleanliness": {},
              "prose": {}, "pycache": {}, "inventory": _inventory()[1]}
    child_receipts = {}
    work = [(tool, flags) for tool in TOOLS for flags in MODES]
    with ThreadPoolExecutor(max_workers=min(jobs, len(work))) as pool:
        executions = iter(pool.map(lambda pair: _run_tool(*pair), work))
        for tool in TOOLS:
            entry = {"modes": [], "stdout_hashes": [], "receipt_hashes": []}
            stdouts = []
            for name in MODE_NAMES:
                code, out, err = next(executions)
                try:
                    child = _child_receipt(tool, out)
                except (ValueError, TypeError, KeyError) as error:
                    child_hash = None
                    diagnostic = err.decode("utf-8", errors="replace").strip() if err else str(error)
                    print("CHILD " + tool + " " + name + " " + diagnostic)
                else:
                    child_hash = child["receipt_hash"]
                    child_receipts[tool] = child
                digest = _sha256_bytes(out)
                entry["modes"].append({"mode": name, "exit": code, "stderr_empty": not err,
                                       "stdout_sha256": digest})
                entry["stdout_hashes"].append(digest)
                entry["receipt_hashes"].append(child_hash)
                stdouts.append(out)
                print("MODE " + name + " " + tool + " exit=" + str(code)
                      + " stderr_empty=" + ("true" if not err else "false")
                      + " stdout_sha256=" + digest)
            entry["byte_identical"] = (
                len(stdouts) == 3 and len(set(stdouts)) == 1
                and all(mode["exit"] == 0 and mode["stderr_empty"] for mode in entry["modes"])
            )
            entry["receipt_consistent"] = (
                len(entry["receipt_hashes"]) == 3 and len(set(entry["receipt_hashes"])) == 1
                and entry["receipt_hashes"][0] is not None
            )
            report["tools"][tool] = entry
            print("PARITY " + tool + " byte_identical=" + str(entry["byte_identical"]).lower()
                  + " receipt_consistent=" + str(entry["receipt_consistent"]).lower())
    for tool in ALL_CLIS:
        for probe in CLI_PROBES:
            code, out, err = _run_tool(tool, ("-I", "-B"), probe)
            ok = code == 2 and err != b"" and b"Traceback" not in err and out == b""
            key = tool + " " + " ".join(probe)
            report["cli_strict"][key] = ok
            print(
                "CLISTRICT " + key + " exit=" + str(code)
                + " ok=" + ("true" if ok else "false")
            )
    pycache = _find_pycache()
    report["pycache"] = {"free": len(pycache) == 0, "dirs": pycache}
    print("PYCACHE free=" + ("true" if not pycache else "false"))

    files, violations = _lint_python_files()
    report["lint"] = {
        "files_scanned": len(files),
        "files": files,
        "violations": violations,
    }
    print("LINT files=" + str(len(files)) + " violations=" + str(len(violations)))
    for violation in violations:
        print(
            "LINTVIOLATION " + violation["file"] + ":"
            + str(violation["line"]) + " " + violation["rule"]
        )

    clean_count, clean_violations = _cleanliness_scan(exclude_from_scan)
    report["cleanliness"] = {
        "files_scanned": clean_count,
        "violations": clean_violations,
    }
    print(
        "CLEAN files=" + str(clean_count)
        + " violations=" + str(len(clean_violations))
    )
    for violation in clean_violations:
        print(
            "CLEANVIOLATION " + violation["file"] + ":"
            + str(violation["line"]) + " " + violation["rule"]
        )

    prose_ok, prose_problems = _prose_bound_check(child_receipts)
    report["prose"] = {"ok": prose_ok, "problems": prose_problems}
    print("PROSE ok=" + ("true" if prose_ok else "false"))
    for problem in prose_problems:
        print("PROSEPROBLEM " + problem)

    gates_ok = (
        all(
            entry["byte_identical"] and entry["receipt_consistent"]
            for entry in report["tools"].values()
        )
        and not report["inventory"]
        and all(report["cli_strict"].values())
        and report["pycache"]["free"]
        and len(violations) == 0
        and len(clean_violations) == 0
        and prose_ok
    )
    report["gates_ok"] = gates_ok
    print("GATES ok=" + ("true" if gates_ok else "false"))
    return report


# ---------------------------------------------------------------------------
# Receipt building
# ---------------------------------------------------------------------------


def _build_receipt(report, ordinary_sums):
    receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "modes": list(MODE_NAMES),
        "tools": report["tools"],
        "cli_strict": report["cli_strict"],
        "pycache_free": report["pycache"]["free"],
        "lint": {
            "files_scanned": report["lint"]["files_scanned"],
            "violations": report["lint"]["violations"],
        },
        "cleanliness": report["cleanliness"],
        "prose": report["prose"],
        "gates_ok": report["gates_ok"],
        "deliverables_sha256": _sha256_hex(ordinary_sums),
        "sums_files": len(DELIVERABLES),
    }
    receipt["receipt_hash"] = _sha256_hex(_canonical_json(receipt))
    return receipt


def _ordinary_sums():
    return {rel: _sha256_file(os.path.join(ROOT, rel)) for rel in DELIVERABLES
            if rel != RECEIPT_NAME}


def _manifest_text(entries):
    return "".join(entries[path] + "  " + path + "\n" for path in sorted(entries))


def _receipt_problem(raw, expected):
    try:
        receipt = parse_object(raw)
        canonical = (_canonical_json(receipt) + "\n").encode("ascii")
    except (ValueError, TypeError) as error:
        return "invalid R4 receipt: " + str(error)
    if raw != canonical or canonical != (_canonical_json(expected) + "\n").encode("ascii"):
        return "R4 receipt differs from the complete regenerated receipt"
    return None


def _write_mode(jobs=1):
    generated_paths = (RECEIPT_NAME, SUMS_NAME)
    report = _run_gates(jobs, exclude_from_scan=generated_paths)
    if not report["gates_ok"]:
        print("WRITE aborted: gates do not pass")
        return 1
    entries = _ordinary_sums()
    # Both generated texts must be scanned before the seal is written.
    report["cleanliness"]["files_scanned"] += len(generated_paths)
    receipt = _build_receipt(report, _manifest_text(entries))
    receipt_text = _canonical_json(receipt) + "\n"
    entries[RECEIPT_NAME] = _sha256_hex(receipt_text)
    generated = {RECEIPT_NAME: receipt_text, SUMS_NAME: _manifest_text(entries)}
    violations = sorted(set().union(*(_scan_text(rel, content) for rel, content in generated.items())))
    print("CLEAN generated=" + str(len(generated)) + " violations=" + str(len(violations)))
    for rel, lineno, rule in violations:
        print("CLEANVIOLATION " + rel + ":" + str(lineno) + " " + rule)
    if violations:
        print("WRITE aborted: generated seal failed cleanliness")
        return 1
    for rel, content in generated.items():
        raw = content.encode("utf-8")
        Path(ROOT, rel).write_bytes(raw)
        print("WROTE " + rel + " sha256=" + _sha256_bytes(raw))
    return 0


def _check_mode(jobs=1):
    report = _run_gates(jobs)
    problems = list(report["inventory"])
    files, _ = _inventory()
    if not report["gates_ok"]:
        problems.append("fresh gates do not pass")
    if RECEIPT_NAME not in files:
        problems.append(RECEIPT_NAME + " missing")
    if SUMS_NAME not in files:
        problems.append(SUMS_NAME + " missing")
    if not report["inventory"] and RECEIPT_NAME in files and SUMS_NAME in files:
        entries = _ordinary_sums()
        expected = _build_receipt(report, _manifest_text(entries))
        raw = Path(ROOT, RECEIPT_NAME).read_bytes()
        problem = _receipt_problem(raw, expected)
        if problem:
            problems.append(problem)
        entries[RECEIPT_NAME] = _sha256_bytes(raw)
        if Path(ROOT, SUMS_NAME).read_bytes() != _manifest_text(entries).encode("utf-8"):
            problems.append("manifest differs from the complete regenerated inventory")
    for problem in sorted(problems):
        print("PROBLEM " + problem)
    out_receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "mode": "check",
        "problems": sorted(problems),
        "fresh_gates_ok": report["gates_ok"],
        "ok": not problems,
    }
    out_receipt["receipt_hash"] = _sha256_hex(_canonical_json(out_receipt))
    print("CHECK sums_entries=" + str(len(DELIVERABLES)) + " problems=" + str(len(problems))
          + " ok=" + str(not problems).lower())
    print(_canonical_json(out_receipt))
    return int(bool(problems))


def main(argv):
    try:
        args = parse_argv(argv)
    except CLIError as error:
        sys.stderr.write("run_r4: error: " + str(error) + "\n")
        return 2
    if args.help:
        sys.stdout.write(USAGE)
        return 0
    if args.write:
        return _write_mode(args.jobs)
    return _check_mode(args.jobs)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
