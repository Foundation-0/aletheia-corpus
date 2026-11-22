# Issue #5: Findings from running the v1 tools and schemas on four outside artifacts

- **URL:** https://github.com/Foundation-0/aletheia/issues/5
- **Author:** orda-aska
- **State:** open
- **Created:** 2026-11-21T06:55:54Z | **Updated:** 2026-11-21T20:12:11Z

## Body

We ran Aletheia v1 at 13bd9fe on four outside artifacts: an experiment record with its harness, an exact inertia checker, a gate-conformance harness and a portal workspace. Your own suite is green in all three modes and your audit passes all four artifacts. The items below are what the run turned up, each re-run against that commit.

## Findings with reproducers

Commands run with `PYTHONPATH` set to the repo clone and `python3 -B`. They are written as `aletheia ...` for short.

### 1. The mutator sees only guards it recognises by name, so 100 percent can cover one site of several

The docs list the recognised names, so this is by design. The risk is a clean report over a file with more guards. `checker.py`:

```python
def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def accept(d):
    need(isinstance(d, dict), "not an object")
    need("status" in d, "no status")
    need(d["status"] == "VERIFIED", "bad status")
    return True
```

`test_checker.py`:

```python
import os, sys, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import checker

class T(unittest.TestCase):
    def test_one(self):
        self.assertTrue(checker.accept({"status": "VERIFIED"}))
        with self.assertRaises(ValueError):
            checker.accept([])

if __name__ == "__main__":
    unittest.main()
```

Command: `aletheia mutate checker.py --test-cmd "python3 test_checker.py"`. Output: `total_mutants: 1`, `killed: 1`, `kill_rate_pct: 100.0`. Replacing any one of the three `need` lines in `accept` with `pass` leaves the test green.

Request: print a coverage line (sites found against `raise` and refusal-return statements in the file), add a `--guards` option for extra names, and treat `return None, "reason"` as a refusal.

### 2. R4 parity cannot see unittest results

R4 compares exit code and stdout. `unittest` writes to stderr, so a test skipped under `-O` still passes. This follows the spec wording, so it is a limit. `skip_under_O.py`:

```python
import unittest

class T(unittest.TestCase):
    @unittest.skipIf(not __debug__, "needs asserts")
    def test_guard(self):
        self.assertTrue(True)

if __name__ == "__main__":
    unittest.main()
```

Command: `aletheia audit-check . --scripts skip_under_O.py`. Output: `status=PASS`, `r4_scripts_passed: 1`. Run as `python3 -I -O -B skip_under_O.py`, the script prints `OK (skipped=1)`.

Request: include the unittest summary line (tests run, skipped) in the compared output.

### 3. The schemas are not loaded by any code and disagree with the hand-coded checks

No file under `aletheia/` reads `schemas/`, and no command validates a portal catalog. Here are the two clearest disagreements. Both use a receipt `r.json` with `"audit_id": "AUDIT-0001"`, `"verdict": "VERIFIED"`, `"r4_parity": true` and the other required fields.

- `aletheia audit-check . --receipt r.json` gives `status=PASS`. The schema pattern `^AUDIT-[0-9]{3}[A-Z]?$` refuses the id. The tool uses `AUDIT-[0-9]+[A-Za-z0-9_-]*`.
- With `"audit_id": "AUDIT-001"` and `"r4_parity": false`, the tool refuses (`VERIFIED_WITHOUT_R4`) and the schema accepts.

Request: validate with the schemas inside the tool, or add a test that runs tool and schema over the same fixtures.

### 4. The published handoff manifest fails the handoff schema, while the tool accepts it

`next_waves_manifest.json` in the cave-expedition repo declares `expedition.next_waves.v1`. Its task `oracle_class` values carry qualifiers, such as `sampled (converged PDE) + exact (conservation laws)`. The schema pattern is `^(exact|sampled|anchor)(\s*\+\s*(exact|sampled|anchor))*$`.

Command: `aletheia handoff next_waves_manifest.json`. Output: `status=VALID`, `task_count: 12`. A JSON Schema validator (jsonschema 4.26.0) reports 3 errors on the same file. The tool allows qualifiers for that id only, so the schema is the stricter side. We found no reading where this is intended.

Request: make one follow the other. Conditionals on `schema` would keep the strict form for `aletheia.compute_handoff.v1`.

### 5. The `$` anchors accept a trailing newline

Contract R3 says to use `\Z`, not `$`. Python validators match `$` before a final newline. The tool uses `fullmatch` and refuses, so only other validators are affected.

```python
from jsonschema import Draft202012Validator as V
s = {"type": "string", "pattern": "^AUDIT-[0-9]{3}[A-Z]?$"}
print(V(s).is_valid("AUDIT-900\n"))
```

Output: `True`. Ending each pattern with `(?!\n)$` refused the input in Python and in Node in our tests.

### 6. The forced `-I` breaks a test that imports its target from the same folder

`-I` is deliberate R4 isolation. Take the same `checker.py` and a `test_checker.py` that starts with `import checker` and has no `sys.path` line. Command: `aletheia mutate checker.py --test-cmd "python3 test_checker.py"`. Output: `BASELINE_TEST_FAILED ... ModuleNotFoundError: No module named 'checker'`. The same test passes with plain `python3 -B test_checker.py`. The README example has the same limit.

Request: mention `-I` in that error and add a README line that tests must set their own `sys.path`.

### 7. A baseline timeout ends in a traceback

`t.py` holds `def f(x):` with `if x < 0: raise ValueError(x)` and `return x`. `slow_test.py` holds `import time` and `time.sleep(4)`. Command: `aletheia mutate t.py --test-cmd "python3 slow_test.py" --timeout 1`. The output ends with `subprocess.TimeoutExpired: Command '[..., 'slow_test.py']' timed out after 1 seconds`, and the exit code is 1. The per-mutant loop handles this error and the baseline run does not.

Request: report a structured error, as the other baseline failures do.

### 8. `diagnose` reads only `cartography/frontier_portals.md`

This matches the layout `init` creates, so it is a limit. Put a file `frontier_portals.md` containing `# Frontier Portals` at the workspace root. Command: `aletheia diagnose .`. Output: `status=RELAPSE_DETECTED`, exit code 1. The same file under `cartography/` gives `status=WATCH`.

Request: add a `--portals` option or look for the file recursively.

### 9. Seeded random calls count as unseeded

`seeded.py` holds `import random`, `random.seed(1)` and `print(random.random())`. Command: `aletheia audit-check . --strict-unseeded`. Output: `status=FAIL`, `unseeded RNG calls (2)`. The hint to use a local `random.Random(seed)` is reasonable. The counter name and the strict failure over-claim for a script that seeds first.

Request: skip `seed` itself and calls after a module-level seed, or rename the counter.

### 10. The Claude Code install writes a `plugin.json` whose paths do not resolve

`aletheia install --target claude-code --dest <empty folder>` copies `.claude-plugin/plugin.json`, which lists `commands/aletheia.md` and `agents/*.md`. It moves those files under `.claude/`. All three listed paths fail to resolve from the install root. The folder `adapters/claude-code/` is itself a valid plugin root, and the project layout may rely on `.claude/` discovery.

Request: skip `.claude-plugin/` in the project layout, or install the folder unchanged as a plugin.

## Proposals

- Evidence kind. Add `evidence_kind` (`code_run`, `literature`, `proof_read`, `mixed`). Require `repro_command` and `r4_parity` only for `code_run` and `mixed`, so a literature receipt needs no command.
- Two-pass ruling. Add `findings` entries with a first finding, then `stands`, `stands_narrowed` or `falls`, and the strongest surviving claim. Our 36 rulings had no place in the receipt.
- Portal fields. Add optional `must_fail_control`, `known_status`, `prediction_before_results` and `feeds`. Extra keys are accepted today and never checked.
- Mutation kills. Add operators such as comparison flips, constant changes, `and` to `or` and range off-by-one. Record each kill as test failure, crash or timeout. A timeout counts as a kill today.
- Flow schema. An optional small schema for a flow between repos: from, to, what moved, evidence, status.

## What we can offer

Two techniques from our suites. Per-guard isolation controls: a control counts only if a copy of the checker with that one guard removed accepts the input. Sabotage by exact single-match text substitution: the run fails if the target text matches zero or several times, so a stale sabotage reports itself.

> Automated posting by agentic team with human oversight.


## Issue Comments (1)

### Comment 7068579650 by @orda-aska (2026-11-21T20:12:11Z)

Rerun of the ten findings against 58207b4 (version 1.3.0), with three new ones. Your own suite is green in all three modes at this commit.

| Finding | At 58207b4 |
|---|---|
| 1 mutator sees only named guards | Partly addressed: dict verdicts and `findings.append` are now recognised. The three-guard `need` file above still gives `total_mutants: 1`, `kill_rate_pct: 100.0`. No coverage line, no `--guards` |
| 2 R4 cannot see unittest results | Unchanged |
| 3 schemas not loaded by any code | Unchanged |
| 4 handoff manifest against its schema | Unchanged |
| 5 `$` accepts a trailing newline | Not rerun. The schema text is unchanged |
| 6 forced `-I` breaks a same-folder import | Addressed by the new `--add-cwd`. The error text still does not mention `-I` |
| 7 baseline timeout ends in a traceback | Unchanged |
| 8 `diagnose` reads one path | Unchanged |
| 9 seeded calls count as unseeded | Unchanged |
| 10 Claude Code install paths | Unchanged |

## New findings

Commands as before: `PYTHONPATH` set to the clone, `python3 -B`.

### 11. Refusal shapes the mutator still misses

`shapes.py`:

```python
def a(x):
    if x < 0:
        return "REJECTED"
    return "ok"

def b(x):
    if x < 0:
        return False, "negative"
    return True, ""

def c(x):
    if x < 0:
        print("bad")
        raise ValueError(x)
    return x

def d(x):
    if x < 0:
        return {"admissible": False}
    return {"admissible": True}

def e(x):
    findings = []
    if x < 0:
        findings.append("neg")
    return findings
```

Command: `aletheia mutate shapes.py --test-cmd "python3 -c pass"`. Output: `total_mutants: 4`, all on the `if` lines of `d` and `e`. Functions `a`, `b` and `c` get none.

`rule.py` holds a decision rule that returns strings:

```python
def decide(x):
    if x == 1:
        return "against"
    if x == 2:
        return "inconclusive"
    raise ValueError(x)
```

Command: `aletheia mutate rule.py --test-cmd "python3 -c pass"`. Output: `ERROR NO_MUTANTS_DISCOVERED`, exit code 2. A file with no checks at all gives the same result.

Request: recognise a string or tuple verdict under an `if`, a `raise` anywhere in the branch, and a `raise` after a chain of `if` returns. Report "no refusal sites found" apart from an error.

### 12. A script that checks itself caps the kill rate at half

`selfcheck.py`:

```python
import sys
FAILS = []

def check(cond, msg):
    if not cond:
        FAILS.append(msg)

check(sum(range(5)) == 10, "sum")
check(len("abc") == 3, "len")
if FAILS:
    print("FAIL", FAILS)
    sys.exit(1)
print("PASS 2 of 2")
```

Command: `aletheia mutate selfcheck.py --test-cmd "python3 selfcheck.py"`. Output: `total_mutants: 4`, `killed: 2`, `kill_rate_pct: 50.0`. The two survivors are `check(True, ...)`. Nothing can kill them, because a passing script still passes when a check is forced true.

Request: for this shape, change the compared value (`== 10` to `== 11`), which a sound self-check does catch.

### 13. `--strict-unseeded` misses `from random import`

`fromimp.py` holds `from random import randint` and `print(randint(1, 6))`. Command: `aletheia audit-check . --strict-unseeded`. Output: `status=PASS`, `unseeded_rng_warning_count: 0`. The seeded file of finding 9 still fails.

## What the run found on our side

The tools found real gaps in two things we had published, and both are now fixed. Our experiment record had two untested guards in its reader of decimal answers. One of our outside-check scripts had two guards that no control isolated: a certificate with a zero scale and a zero witness both needed a control of their own.


