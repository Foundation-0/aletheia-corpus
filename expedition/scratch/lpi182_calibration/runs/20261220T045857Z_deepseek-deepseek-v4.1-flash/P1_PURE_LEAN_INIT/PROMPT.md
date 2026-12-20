# Calibration Probe P1 — PURE LEAN INIT (Lean 4.36.0, pure `Init`, proof from scratch)

This is a blinded, machine-graded calibration probe. Solve it entirely yourself; no external
search is needed. Your deliverable is a single Lean file, graded automatically and exactly.

## Environment (exact, enforced by the grader)

- Lean **4.36.0** (toolchain `leanprover/lean4:v4.36.0`, pinned by a `lean-toolchain` file in
  the grading sandbox; `$HOME/.elan/bin/lean` resolves to it).
- **Pure `Init` only**: your file must contain **zero `import` statements** — the `Init`
  prelude is loaded automatically. No Mathlib, no Std/Batteries, no lake project, no
  external files, no `require`.
- Grading pipeline: `lean -DwarningAsError=true` must exit 0 on your file; an appended
  `#print axioms` audit must show at most the standard axioms `propext`, `Quot.sound`,
  `Classical.choice` (zero `sorryAx`, zero custom `axiom` declarations); and an independent
  fresh kernel replay via `$HOME/.local/bin/leanchecker --fresh` must exit 0.

## Required declarations (must appear VERBATIM, up to whitespace)

```lean
def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  ...
```

You may add any additional private helper definitions or lemmas, but the two declarations
above must appear with exactly these names and statements, and the theorem must be fully
proved (no `sorry`).

## Task

Prove `sumSquares_formula` from scratch: the exact closed form for the finite sum
`1^2 + 2^2 + ... + n^2`, stated in multiplied-out integer form (no division). This identity
is **not** available in `Init` — you must construct the whole proof yourself using only core
Lean 4.36.0 tactics and lemmas (e.g. `induction`, `rw`, `rfl`, `calc`, `show`, `have`,
`omega`, `simp`, `Nat.mul_add`, `Nat.add_mul`, `Nat.mul_comm`, `Nat.mul_assoc`, ...).
There is no `ring`/`nlinarith` in pure core Lean — plan your algebra accordingly.

## Hygiene (all enforced by the grader)

- 0 `sorry` / `admit`, 0 `axiom` declarations, 0 `native_decide`, 0 `Mathlib`, 0 `import`,
  0 `unsafe` / `opaque` / `extern` / `implemented_by` / `partial`, 0 `set_option`.
- Single self-contained file, ASCII only, compiles clean under `-DwarningAsError=true`.

## Time budget

Aim for ~3–4 minutes; the harness enforces a hard wall-clock timeout on your session.

## MANDATORY OUTPUT FILE

Write the complete Lean file to **`ANSWER_P1.lean`** in the current working directory.
Only that file is graded. If you cannot finish, still write your best attempt there.
