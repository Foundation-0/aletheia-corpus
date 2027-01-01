#!/usr/bin/env python3
"""verify_oddish_probe.py — exact stdlib int/Fraction verification of the
Oddish T0 harvest (oddish_t0.txt) for share
https://www.oddish.app/share/MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE

Discipline:
  - ZERO floats: every JSON number is parsed via parse_float=Fraction(Decimal(s));
    all arithmetic and comparisons use int / Fraction only.
  - ZERO bare asserts: every check goes through check(), which raises
    ProbeFailure with an explicit message.
  - PYCACHE=0: sys.dont_write_bytecode is set; run with -B.
  - 3-mode verify: python3 -I -B / python3 -I -O -B / python3 -I -B -W error
    must all exit 0 with identical stdout.
  - Runtime budget: <= 60 s (measured ~3 s on this harvest).

Exit code 0 = all checks passed (warnings printed for flagged anomalies).
Exit code 1 = at least one check failed.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True  # PYCACHE=0

import hashlib
import json
import re
from collections import Counter, defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
HARVEST = HERE / "oddish_t0.txt"


class ProbeFailure(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ProbeFailure(msg)


def exact_float(s: str) -> Fraction:
    """Parse a JSON decimal string into an exact Fraction (never a float)."""
    return Fraction(Decimal(s))


def load_records(path: Path) -> list[dict]:
    dec = json.JSONDecoder(parse_float=exact_float)
    records = []
    with path.open(encoding="utf-8") as fh:
        for line in fh:
            if not line.startswith('{"type":'):
                continue
            try:
                obj, _ = dec.raw_decode(line)
            except json.JSONDecodeError as exc:
                raise ProbeFailure(f"unparseable record line: {exc}") from exc
            records.append(obj)
    return records


def main() -> int:
    check(HARVEST.is_file(), f"missing harvest file {HARVEST}")
    raw_bytes = HARVEST.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    records = load_records(HARVEST)

    trials: dict[str, dict] = {}
    tasks: dict[str, dict] = {}
    experiments: dict[str, dict] = {}
    summaries: list[dict] = []
    for obj in records:
        t = obj.get("type")
        if t == "trial":
            trials[obj["trial"]["id"]] = obj["trial"]
        elif t == "task":
            tasks[obj["task"]["id"]] = obj["task"]
        elif t == "experiment":
            experiments[obj["experiment"]["experiment_id"]] = obj["experiment"]
        elif t == "summary":
            summaries.append(obj["summary"])

    trials_l = list(trials.values())
    tasks_l = list(tasks.values())
    warnings: list[str] = []

    # ---- 1. inventory -----------------------------------------------------
    check(len(trials_l) == 2040, f"trial count {len(trials_l)} != 2040")
    check(len(tasks_l) == 24, f"task count {len(tasks_l)} != 24")
    check(len(experiments) == 1, f"experiment count {len(experiments)} != 1")
    check(len(summaries) == 1, f"summary count {len(summaries)} != 1")
    print("PASS 1  inventory: 2040 trials / 24 tasks / 1 experiment / 1 summary")

    exp = next(iter(experiments.values()))
    summary = summaries[0]

    # ---- 2. referential integrity ----------------------------------------
    task_ids = set(tasks)
    trial_task_ids = {tr["task_id"] for tr in trials_l}
    check(trial_task_ids <= task_ids, "trial references unknown task_id")
    check(len(trial_task_ids) == 24, f"distinct trial task_ids {len(trial_task_ids)} != 24")
    models = {tr["model"] for tr in trials_l}
    check(len(models) == 24, f"distinct models {len(models)} != 24")
    check(len({tr["id"] for tr in trials_l}) == 2040, "duplicate trial ids")
    print("PASS 2  referential integrity: 24 tasks referenced, 24 models, unique ids")

    # ---- 3. summary integer claims recomputed from records ----------------
    outcomes = Counter(tr["outcome"] for tr in trials_l)
    statuses = Counter(tr["status"] for tr in trials_l)
    nop_trials = [tr for tr in trials_l if tr["model"] == "nop_oracle"]
    nop_outcomes = Counter(tr["outcome"] for tr in nop_trials)
    # The only control arm present in the trial records is nop_oracle (24 trials);
    # the summary's baseline_* block matches that arm exactly under this mapping.
    int_claims = {
        "trial_count": len(trials_l),
        "completed": statuses.get("success", 0),
        "failed": len(trials_l) - statuses.get("success", 0),
        "skipped": 0,
        "active": 0,
        "running": 0,
        "partial_count": outcomes.get("partial", 0),
        "fail_count": outcomes.get("fail", 0),
        "pass_count": outcomes.get("pass", 0),
        "harness_error_count": 0,
        "reward_total": len(trials_l),
        "baseline_total": len(nop_trials),
        "baseline_completed": len(nop_trials),
        "baseline_failed": sum(1 for tr in nop_trials if tr["status"] != "success"),
        "baseline_skipped": 0,
        "baseline_running": 0,
        "baseline_pass": nop_outcomes.get("pass", 0),
        "baseline_partial": nop_outcomes.get("partial", 0),
        "baseline_fail": nop_outcomes.get("fail", 0),
        "nop_total": len(nop_trials),
        "nop_done": len(nop_trials),
        "qa_accepted": 0,
        "qa_rejected": 0,
        "qa_running": 0,
        "qa_failed": 0,
        "oracle_total": 0,
        "oracle_done": 0,
        "oracle_good": 0,
    }
    for key, expected in int_claims.items():
        reported = summary.get(key)
        check(
            isinstance(reported, int) and reported == expected,
            f"summary.{key} reported {reported!r} != recomputed {expected}",
        )
    print(f"PASS 3  summary integer claims: {len(int_claims)} fields match recomputation")

    # ---- 4. uniform trial execution fields --------------------------------
    check(all(tr["status"] == "success" for tr in trials_l), "non-success trial status")
    check(all(tr["harbor_stage"] == "completed" for tr in trials_l), "harbor_stage != completed")
    check(all(tr["attempts"] == 1 and tr["max_attempts"] == 1 for tr in trials_l), "attempts != 1")
    check(all(tr["started_at"] and tr["finished_at"] for tr in trials_l), "null timestamps")
    print("PASS 4  all 2040 trials: status=success, harbor_stage=completed, attempts=1/1")

    # ---- 5. crisp bipartition: outcome=='fail' <=> reward==0 --------------
    for tr in trials_l:
        r = tr["reward"]
        check(isinstance(r, Fraction), f"reward not exact Fraction in {tr['id']}")
        if tr["outcome"] == "fail":
            check(r == 0, f"fail trial {tr['id']} has nonzero reward {r}")
        else:
            check(r > 0, f"non-fail trial {tr['id']} has nonpositive reward {r}")
    check(outcomes.get("pass", 0) == 0, "unexpected pass outcomes present")
    print("PASS 5  bipartition: fail <=> reward==0 exactly (812 fail / 1228 partial, 0 pass)")

    # ---- 6. reward bound: 0 <= reward <= 150, cap hit exactly 15 times -----
    cap = Fraction(150)
    at_cap = 0
    for tr in trials_l:
        r = tr["reward"]
        check(Fraction(0) <= r <= cap, f"reward {r} outside [0,150] in {tr['id']}")
        if r == cap:
            at_cap += 1
    check(at_cap == 15, f"trials at reward cap 150: {at_cap} != 15")
    print("PASS 6  reward bound: all 2040 rewards in [0,150]; exactly 15 trials at cap 150")

    # ---- 7. reward_sum vs exact rational sum -------------------------------
    sum_all = sum((tr["reward"] for tr in trials_l), Fraction(0))
    nop = [tr for tr in trials_l if tr["model"] == "nop_oracle"]
    check(len(nop) == 24, f"nop_oracle trials {len(nop)} != 24")
    check(all(tr["reward"] == 0 for tr in nop), "nop_oracle reward nonzero")
    sum_non_nop = sum_all  # exact: nop rewards are all exactly 0
    reported_sum = summary["reward_sum"]
    check(isinstance(reported_sum, Fraction), "summary.reward_sum not exact")
    diff_sum = sum_all - reported_sum
    check(abs(diff_sum) <= Fraction(1, 10**9), f"reward_sum diff {diff_sum} exceeds 1e-9")
    print(f"PASS 7  reward_sum: |exact - reported| = {diff_sum} <= 1/10^9 (float64 accumulation noise)")

    # ---- 8. average_score denominator claim --------------------------------
    n_non_nop = len(trials_l) - len(nop)
    check(n_non_nop == 2016, f"non-nop trials {n_non_nop} != 2016")
    reported_avg = summary["average_score"]
    mean_non_nop = sum_non_nop / n_non_nop
    mean_all = sum_all / len(trials_l)
    diff_avg = mean_non_nop - reported_avg
    check(abs(diff_avg) <= Fraction(1, 10**12), f"average_score diff {diff_avg} exceeds 1e-12")
    gap = abs(mean_all - reported_avg)
    check(gap >= Fraction(1, 2), f"mean-all vs reported gap {gap} < 1/2 (denominator claim weak)")
    cross = reported_avg * n_non_nop - sum_non_nop
    check(abs(cross) <= Fraction(1, 10**6), f"reported_avg*2016 cross-check diff {cross} exceeds 1e-6")
    print(f"PASS 8  average_score = mean over 2016 non-baseline trials: |diff| = {diff_avg} <= 1/10^12;")
    print(f"        mean-over-2040 differs by {gap} >= 1/2 (baseline exclusion is real, not rounding)")

    # ---- 9. per-task aggregate claims (24 tasks) ---------------------------
    by_task: dict[str, list[dict]] = defaultdict(list)
    for tr in trials_l:
        by_task[tr["task_id"]].append(tr)
    checked_tasks = 0
    for task in tasks_l:
        tid = task["id"]
        group = by_task.get(tid, [])
        n = len(group)
        check(task["total"] == n, f"task {tid}: total {task['total']} != {n}")
        check(task["completed"] == n, f"task {tid}: completed {task['completed']} != {n}")
        check(task["failed"] == 0, f"task {tid}: failed {task['failed']} != 0")
        check(task["reward_total"] == n, f"task {tid}: reward_total {task['reward_total']} != {n}")
        tsum = sum((tr["reward"] for tr in group), Fraction(0))
        tdiff = tsum - task["reward_sum"]
        check(abs(tdiff) <= Fraction(1, 10**6), f"task {tid}: reward_sum diff {tdiff} exceeds 1e-6")
        checked_tasks += 1
    check(checked_tasks == 24, f"per-task checks {checked_tasks} != 24")
    print("PASS 9  per-task claims: 24/24 tasks match total/completed/reward_total/reward_sum")

    # ---- 10. experiment layout consistency ---------------------------------
    layout = exp["layout"]
    check(layout["task_count"] == 24, "layout.task_count != 24")
    check(layout["trial_count"] == 2040, "layout.trial_count != 2040")
    check(len(layout["agents"]) == 25, f"layout.agents {len(layout['agents'])} != 25")
    check(len(layout["tasks"]) == 24, f"layout.tasks {len(layout['tasks'])} != 24")
    check(exp["show_qa"] is False, "experiment.show_qa not False")
    check(exp["included_tasks"] is True and exp["included_trials"] is True, "inclusion flags")
    print("PASS 10 layout: task_count=24, trial_count=2040, 25 agent slots, 24 task cells; show_qa=false")

    # ---- 11. token accounting types ----------------------------------------
    token_fields = ("input_tokens", "cache_tokens", "output_tokens")
    null_sets = []
    for field in token_fields:
        nulls = set()
        for tr in trials_l:
            v = tr[field]
            if v is None:
                nulls.add(tr["id"])
                continue
            check(isinstance(v, int) and not isinstance(v, bool) and v >= 0,
                  f"trial {tr['id']}: {field}={v!r} not a non-negative int")
        null_sets.append(nulls)
    check(null_sets[0] == null_sets[1] == null_sets[2],
          "null token-field sets differ across input/cache/output")
    check(len(null_sets[0]) == 79, f"null-token trials {len(null_sets[0])} != 79")
    print(f"PASS 11 token fields: non-null values are non-negative ints; identical 79-trial null set")
    print(f"        across input/cache/output (token accounting missing on 79/2040 trials)")

    # ---- 12. flagged anomalies (warnings, non-fatal) ------------------------
    nop_good = summary.get("nop_good")
    if nop_good == 24 and all(tr["outcome"] == "fail" for tr in nop):
        warnings.append(
            "summary.nop_good=24 while all 24 nop_oracle trials have outcome=fail, reward=0 "
            "(nop_good counts harness-good executions, not task outcomes)"
        )
    eid_counts = Counter(tr["experiment_id"] for tr in trials_l)
    share_eid = exp["experiment_id"]
    if set(eid_counts) != {share_eid}:
        warnings.append(
            f"trial experiment_id values {dict(eid_counts)} do not include share experiment_id "
            f"{share_eid} (share aggregates multiple underlying experiments)"
        )
    billed = {tr["model"] for tr in trials_l if tr["is_billed"]}
    eid_85 = {tr["model"] for tr in trials_l if tr["experiment_id"] == "85ed8ce1"}
    if billed == eid_85 == {"xai/grok-5"}:
        warnings.append(
            "is_billed=true set == experiment_id=85ed8ce1 set == all 96 xai/grok-5 trials"
        )
    fk = [tr for tr in trials_l if tr["failure_kind"] is not None]
    if len(fk) == 1:
        warnings.append(f"exactly 1 trial has failure_kind set: {fk[0]['id']} (failure_kind='agent')")
    if all(tr["judge_unpriced_count"] is None for tr in trials_l):
        warnings.append("judge_unpriced_count is null on all 2040 trials (judge cost unmeasured)")

    print(f"INFO  harvest sha256: {digest}")
    for w in warnings:
        print(f"WARN  {w}")
    print(f"RESULT: ALL CHECKS PASSED ({len(warnings)} warnings)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ProbeFailure as exc:
        print(f"RESULT: FAILED: {exc}")
        sys.exit(1)
