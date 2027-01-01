#!/usr/bin/env python3
"""Witness for: The Rejected Key Remembers Its Maker.

Synthetic mechanism test only. A "key" has:
  envelope    8 outer fields, same distribution for every family,
              always formally valid (the correct-looking wrapper);
  fingerprint 24 binary structural marks. A maker family has a habit:
              each mark is 1 with probability 0.8 or 0.2 by template.
The archive keeps rejected keys' fingerprints (never a secret).
Recognition = log-likelihood ratio of the archive's per-mark rates
against uniform 0.5, threshold 0, fixed before the run.

Modes:
  --calibration  separate family/seeds, excluded from the result
  (default)      main run, writes results.csv and summary.json
"""
import csv
import json
import math
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARKS = 24
HABIT = 0.8
ENVELOPE_FIELDS = 8


def template(rng):
    return [HABIT if rng.random() < 0.5 else 1 - HABIT for _ in range(MARKS)]


def make_key(rng, tmpl):
    fingerprint = [1 if rng.random() < p else 0 for p in tmpl]
    envelope = [rng.randrange(16) for _ in range(ENVELOPE_FIELDS)]
    return envelope, fingerprint


def archive_rates(keys):
    n = len(keys)
    # Laplace smoothing, declared: rate = (count + 1) / (n + 2)
    return [(sum(k[1][i] for k in keys) + 1) / (n + 2) for i in range(MARKS)]


def score(fingerprint, rates):
    return sum(
        math.log(r / 0.5) if x else math.log((1 - r) / 0.5)
        for x, r in zip(fingerprint, rates)
    )


def recognition_rate(rng, tmpl, rates, n):
    hits = 0
    for _ in range(n):
        _, fp = make_key(rng, tmpl)
        if score(fp, rates) > 0:
            hits += 1
    return hits, n


def calibration():
    """Separate family D, separate seeds; not part of the result."""
    rng = random.Random(991001)
    tmpl_d = template(rng)
    tmpl_other = template(rng)
    rejected = [make_key(rng, tmpl_d) for _ in range(200)]
    rates = archive_rates(rejected)
    hits, n = recognition_rate(rng, tmpl_d, rates, 500)
    false_hits, fn = recognition_rate(rng, tmpl_other, rates, 500)
    print(f"calibration family D: recognition {hits}/{n} = {hits/n:.4f}")
    print(f"calibration other family: false recognition {false_hits}/{fn} = {false_hits/fn:.4f}")


def ship_arm():
    """[known] illustration: recognition scope decides the verdict.

    Vessel kinds (surrounded_by_water, interior_dry):
      floating valid (0,1), submarine valid (1,1),
      defective floating (0,0), defective submarine (1,0).
    Floating-only archive accepts iff not surrounded and dry.
    Recognition archive accepts iff dry (either recognised kind).
    500 of each kind, deterministic rules.
    """
    kinds = {
        "floating_valid": (0, 1),
        "submarine_valid": (1, 1),
        "floating_defective": (0, 0),
        "submarine_defective": (1, 0),
    }
    rows = []
    for name, (surrounded, dry) in kinds.items():
        floating_only_accept = 500 if (not surrounded and dry) else 0
        recognition_accept = 500 if dry else 0
        rows.append({
            "arm": "ship", "group": name, "n": 500,
            "floating_only_archive_accepted": floating_only_accept,
            "recognition_archive_accepted": recognition_accept,
        })
    return rows


def main():
    rng = random.Random(20261230)
    tmpl_a = template(rng)          # the attacker whose keys were rejected
    tmpl_b = template(rng)          # another attacker
    tmpl_c = template(rng)          # a third attacker
    tmpl_legit = [0.5] * MARKS      # no habit
    tmpl_a_renewed = template(rng)  # same attacker, new making-pattern

    rejected_a = [make_key(rng, tmpl_a) for _ in range(200)]
    rates = archive_rates(rejected_a)

    rows = []
    groups = [
        ("attacker_a_remaining", tmpl_a),
        ("attacker_b", tmpl_b),
        ("attacker_c", tmpl_c),
        ("legit_no_habit", tmpl_legit),
        ("attacker_a_envelope_renewed", tmpl_a),   # new envelope, same marks process
        ("attacker_a_pattern_renewed", tmpl_a_renewed),
    ]
    counts = {}
    for name, tmpl in groups:
        hits, n = recognition_rate(rng, tmpl, rates, 1000)
        counts[name] = (hits, n)
        rows.append({"arm": "key", "group": name, "n": n,
                     "recognised_as_a": hits, "rate": round(hits / n, 4)})

    # Control 1: shuffled archive (rates permuted) must lose the pattern.
    shuffled = rates[:]
    random.Random(777).shuffle(shuffled)
    hits, n = recognition_rate(rng, tmpl_a, shuffled, 1000)
    counts["control_shuffled_archive"] = (hits, n)
    rows.append({"arm": "control", "group": "shuffled_archive_on_a", "n": n,
                 "recognised_as_a": hits, "rate": round(hits / n, 4)})

    # Control 2: envelope-only archive. Envelope fields are uniform 0..15
    # for every family; score A keys by envelope log-likelihood vs uniform.
    env_counts = [[0] * 16 for _ in range(ENVELOPE_FIELDS)]
    for env, _ in rejected_a:
        for i, v in enumerate(env):
            env_counts[i][v] += 1
    env_rates = [[(c + 1) / (len(rejected_a) + 16) for c in field]
                 for field in env_counts]
    hits = 0
    for _ in range(1000):
        env, _ = make_key(rng, tmpl_a)
        s = sum(math.log(env_rates[i][v] / (1 / 16)) for i, v in enumerate(env))
        if s > 0:
            hits += 1
    counts["control_envelope_only"] = (hits, 1000)
    rows.append({"arm": "control", "group": "envelope_only_on_a", "n": 1000,
                 "recognised_as_a": hits, "rate": round(hits / 1000, 4)})

    # Archive-size sweep: one factor moves (rejected keys kept: 10/50/200).
    for size in (10, 50, 200):
        sub_rates = archive_rates(rejected_a[:size])
        hits, n = recognition_rate(rng, tmpl_a, sub_rates, 1000)
        counts[f"archive_size_{size}"] = (hits, n)
        rows.append({"arm": "archive_size", "group": f"rejected_kept_{size}",
                     "n": n, "recognised_as_a": hits, "rate": round(hits / n, 4)})

    rows.extend(ship_arm())

    # Headline delta: recognition task over A-remaining + B + C + legit.
    errors = (1000 - counts["attacker_a_remaining"][0]
              + counts["attacker_b"][0] + counts["attacker_c"][0]
              + counts["legit_no_habit"][0])
    total = 4000
    summary = {
        "counts": {k: {"recognised": v[0], "n": v[1], "rate": round(v[0] / v[1], 4)}
                   for k, v in counts.items()},
        "headline_errors": errors,
        "headline_total": total,
        "delta": round(errors / total, 4),
        "censored_fraction": 0.0,
        "ship": [r for r in rows if r["arm"] == "ship"],
    }

    with open(HERE / "results.csv", "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["arm", "group", "n", "recognised_as_a", "rate",
                           "floating_only_archive_accepted",
                           "recognition_archive_accepted"])
        writer.writeheader()
        for r in rows:
            writer.writerow(r)
    (HERE / "summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    if "--calibration" in sys.argv:
        calibration()
    else:
        main()
