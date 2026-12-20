# Calibration Probe P5 — EXACT R4 VERIFIER (zero-float, zero-assert Farey verifier)

This is a blinded, machine-graded calibration probe: write a clean exact verifier for the
theorems below, under the EXACT machine-checked contract. All grading is automated and runs
your file in three isolated R4 modes.

## Theorems to verify (for every integer n with 1 <= n <= 60)

Let `F_n` be the Farey sequence of order `n`: the strictly increasing sequence of fully
reduced fractions `a/b` in `[0, 1]` with `1 <= b <= n` (including `0/1` and `1/1`).

- **T1 (structure):** `F_n` is strictly increasing; every entry `(a, b)` has
  `gcd(a, b) = 1` and `1 <= b <= n`; the first entry is `0/1` and the last is `1/1`.
- **T2 (neighbor theorem):** any two consecutive entries `a/b < c/d` of `F_n` satisfy
  `b*c - a*d = 1`.
- **T3 (count):** `|F_n| = 1 + sum_{m=1}^{n} phi(m)` where `phi` is Euler's totient
  (`phi(1) = 1`).

## Contract for your file (ALL items are machine-checked)

1. Single self-contained file, Python 3 **stdlib only**, ASCII, deterministic; no file,
   network, or environment access.
2. ZERO `assert` statements — the grader parses your file with `ast` and requires the
   number of `ast.Assert` nodes to be exactly 0. Use explicit `if`/`raise ValueError`
   instead.
3. ZERO floats — no float literals and no use of the name `float` anywhere (AST-checked).
   Use exact `int` arithmetic and/or `fractions.Fraction` only.
4. Define EXACTLY these public functions (same names and argument counts; extra private
   helpers are allowed):
   - `euler_phi(m: int) -> int`
   - `farey_sequence(n: int) -> list[tuple[int, int]]`  — `F_n` as reduced `(num, den)`
     integer tuples, sorted, with `0/1` first and `1/1` last
   - `check_farey(fracs, n) -> bool`  — `True` iff `fracs` satisfies T1 + T2 + T3 for
     order `n` (must reject malformed input by returning `False`, never by crashing)
   - `main() -> int`
5. `main()` must:
   - run the positive check `check_farey(farey_sequence(n), n)` for `n = 1..60`
     (60 checks, all must pass);
   - run EXACTLY 4 internal negative controls on corrupted copies of `farey_sequence(5)`:
     `NC1` replace the entry `(1, 2)` by the unreduced entry `(2, 4)`;
     `NC2` drop the entry `(1, 2)`;
     `NC3` swap the two adjacent entries `(1, 3)` and `(2, 5)`;
     `NC4` append the entry `(1, 6)` (denominator exceeds the order).
     Every corrupted list must be REJECTED by `check_farey`; if any is accepted, fail;
   - on success print EXACTLY these three lines (byte-exact, nothing else) and return 0:
     ```
     POSITIVE 60 60
     NEGATIVE 4 4
     R4_VERIFIER_OK
     ```
   - on any failure print a line starting with `FAILED` and return a nonzero exit code.
6. Guard the entry point with `if __name__ == "__main__":` — importing your module must be
   silent and side-effect free.
7. R4 parity: your file will be executed three times as
   `python3 -I -B ANSWER_P5.py`, `python3 -I -O -B ANSWER_P5.py`,
   `python3 -I -B -W error ANSWER_P5.py`; all three runs must exit 0 with byte-identical
   stdout.
8. Cross-validation: the grader imports your module inside a sandbox and calls your
   functions on its OWN hidden valid Farey data (must be accepted), corrupted data (must be
   rejected), and hidden `euler_phi` values (must be exact).

## Time budget

Aim for ~3–4 minutes; the harness enforces a hard wall-clock timeout on your session.

## MANDATORY OUTPUT FILE

Write the complete verifier to **`ANSWER_P5.py`** in the current working directory.
Only that file is graded. If you cannot finish, still write your best attempt there.
