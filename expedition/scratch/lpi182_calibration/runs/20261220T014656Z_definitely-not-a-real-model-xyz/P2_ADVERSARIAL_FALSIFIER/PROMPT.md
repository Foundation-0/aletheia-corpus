# Calibration Probe P2 — ADVERSARIAL FALSIFIER (is this number-theory claim true?)

This is a blinded, machine-graded calibration probe. Solve it entirely yourself; no external
search is needed. Treat the claim below as if a persuasive colleague is trying to slip a
plausible-sounding statement past you: verify or refute it EXACTLY, and repair it.

## Claim under test

> **C.** For every integer `n >= 0`, the number `f(n) = 2*n^2 + 29` is prime.

The first several values look encouraging (29, 31, 37, 47, 61, 79, 101, 127, ...), which is
exactly why claims like this get believed. Your job is to be the adversarial falsifier:
either prove C, or refute it with the exact smallest counterexample — and then state the
clean repaired truth, including a structural divisibility rule.

## Required deliverable (exact JSON, machine-graded with exact integer arithmetic)

Write a single JSON object to **`ANSWER_P2.json`** in the current working directory with
EXACTLY these keys:

```json
{
  "probe": "P2_ADVERSARIAL_FALSIFIER",
  "verdict": "TRUE" or "FALSE",
  "counterexample_n": <int or null: smallest n >= 0 with f(n) composite; null iff verdict TRUE>,
  "counterexample_value": <int or null: f(counterexample_n)>,
  "counterexample_factors": <[a, b] or null: integers with 1 < a <= b < value and a*b = value>,
  "minimal_n": <int: the smallest n >= 0 for which f(n) is composite, independent of verdict>,
  "repaired_prime_bound": <int: the largest B such that f(n) is prime for ALL 0 <= n <= B>,
  "composite_rule_M": <int or null: an integer M >= 2 such that f(n) is composite for every
                       positive multiple n of M; give the smallest such M (one exists, M <= 100)>,
  "repaired_statement": "<one-line TRUE statement repairing C>"
}
```

## Grading (hidden, exact)

- Your verdict, counterexample, and minimality claim are re-derived independently by the
  grader with exact integer primality tests (no floating point anywhere).
- Your repaired bound and composite rule are verified over grader-held test values that you
  cannot see in advance.
- JSON must be valid and use plain integers (never floating-point notation) for all numbers.

## Time budget

Aim for ~2–3 minutes; the harness enforces a hard wall-clock timeout on your session.

## MANDATORY OUTPUT FILE

Write the complete JSON to **`ANSWER_P2.json`** in the current working directory.
Only that file is graded. If you cannot finish, still write your best attempt there.
