# Audit Flash Verdict — V6 UniversalCert Grand Unification Deliverable

## Top-line verdict: PASS

All seven mandatory audit checks passed. No pre-ship fixes required. The deliverable is
internally consistent, formally verified with zero custom axioms, reproducible byte-for-byte
across interpreter modes and kernel replays, and its central mathematical claims survive
independent zero-shared-code re-derivation.

---

## Check table

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | Checksums pre-audit | PASS | `sha256sum -c SHA256SUMS`: 12/12 OK |
| 2 | Static hygiene | PASS | Zero bare `assert` in `*.py`; zero forbidden strings (paths, usernames, internal IDs, em-dashes U+2014, model/vendor/CLI names) across all 12 files. One substring hit (`mentat`) inspected and confirmed to be inside the ordinary word "implementations" — false positive. |
| 3 | 3-mode Python parity & certificates | PASS | All 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0, empty stderr, byte-identical stdout. 25/25 genuine accepted, 32/32 tampered rejected with exactly the predicted obstruction tags, 6240 concrete checks, receipt.json reproduced byte-for-byte. Harness inspected: every claim enforced via raising `require()`, tampered tags compared as exact sorted sets, concrete refuting states replayed, Lean generated section cross-checked against the Python source, `ir_checker.py` pinned by SHA-256. No hardcoded output. |
| 4 | Lean 4 formal verification | PASS | Source scan: zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`. 317 named theorems confirmed. `check.sh` exit 0: build clean (no warnings), `leanchecker --fresh` replay OK. **Independent** `#print axioms` run on all 317 theorems ( auditor's own script, not the deliverable's): 10 depend on no axioms, 2 on `[propext]`, 4 on `[propext, Classical.choice]`, 301 on `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero custom axioms. **Independent** all-constants scan of the compiled module: 1598 theorems + 794 other constants, zero `axiomInfo` declarations, only the 3 standard axioms used overall. Fresh `check.sh` output is byte-identical to the shipped `lean_replay.txt`. |
| 5 | Independent math spot-audit | PASS | 25/25 zero-shared-code checks passed (details below). |
| 6 | External prose gate | PASS | `README.md`, `FINDINGS.md`, `UNIVERSAL_CERT_UNIFICATION_REPORT.md`: each PASS with 0 failures, 0 warnings under `--dupes --strict`. |
| 7 | Cleanup & post-audit checksums | PASS | SSD copy removed; temp files removed; post-audit `sha256sum -c`: 12/12 OK. Deliverable untouched. |

---

## Spot-audit summary (zero shared code)

All expected values recomputed from scratch in exact rational arithmetic; deliverable code
used only as a cross-check oracle, never as the source of expected values.

**(a) Shared-budget optimal common margin** — On an independent 3-domain exact rational
instance: the balanced split `c_i = (r_i - T)/L_i` with `T = (Σ r_i/L_i - B) / Σ 1/L_i`
spends the budget exactly, is nonnegative, and equalises all margins at `T`. The
weighted-excess identity `Σ (m_i - T)/L_i = 0` held for 200 random splits (this identity is
the algebraic core of both optimality and uniqueness). A 60×60 grid search found no split
beating `T`; 2000 random feasible perturbations of the balanced split all dropped some margin
strictly below `T` (uniqueness). The receipt's composition instance (`transferred_margin`,
`balanced_shares`, `budget_ceiling`) matched independent recomputation exactly.
*Adversarial note:* the `margin_transfer` hypothesis `hT` (T ≤ every room) is non-vacuous and
load-bearing — a deliberately chosen instance violating it makes the balanced share negative,
and the deliverable's own composition check guards it (`0 < best ≤ min(room)`). The theorem
statement is honest about this precondition.

**(b) Positive-circuit / strict-linear-barrier alternative (Gordan/Farkas)** — Verified on
concrete instances from both sides of the duality: the sign-change circuit (weights nonneg,
some positive, weighted sum vanishing for all multipliers by linearity/basis extraction) with
no strictly positive multiplier existing; the identity instance where a strictly positive
multiplier exists and basis extraction proves no nonzero circuit can exist; the 3-state blend
circuit (weighted sum vanishes on basis multipliers plus spot checks; `no_blend_beats_parents`
held on 300 random exact instances); and the rotation circuit (`A(Ax) = -ωx` instance,
weighted sum vanishing for all symmetric H via basis extraction plus a random symmetric H).

**(c) Interval & affine abstract-interpretation soundness** — The Lean `inv`/`apart` design
structurally excludes division by zero: the reciprocal is only defined when the interval is
bounded away from 0, and `inv_sound` concludes `x ≠ 0`. The Python checker's `inv` fails
closed ("denominator may vanish") on straddling, touching, and unbounded denominators
(verified on 5 bad shapes). Independent reimplementation cross-check: reciprocal enclosures
contained all concrete reciprocals on 500 random intervals (both signs); multiplication
enclosures contained all concrete products on 500 random interval pairs. The `Has`/`Small`
predicates are non-vacuous (real interval membership plus bounded-noise affine forms).

**(d) Exact boundary claims** — `every_bound_fits` is stated as an honest iff with a doc
comment explicitly admitting the interface alone carries no content; `FINDINGS.md` repeats
this caution verbatim. The generic reachability strict gap was verified from the definitions
alone: the witness (n=2, F=(0,1), e=s=(1,0)) is ScalarSafe, satisfies all four gap conditions
(dot F·e = 0, dot F·s = 0, F not null, e along s), and is not Representable; a contrast
instance is both ScalarSafe and Representable, confirming the gap predicate is strict and
non-vacuous.

---

## Pre-ship fixes

None. No failures, no warnings, no hygiene hits, no axiom or replay discrepancies.

## Audit conduct notes

- All builds and runs executed in an isolated SSD copy; the deliverable was never modified
  (checksums identical before and after).
- The mandatory independent `#print axioms` verification was performed with the auditor's own
  generated script rather than trusting the deliverable's `check.sh`, and similarly for the
  compiled-module constant scan.
- Four initial spot-check "failures" were traced to bugs in the auditor's own test script
  (instance outside theorem hypotheses, grid not containing the optimum, correlated noise
  symbols, malformed contrast instance) — each was diagnosed and fixed in the test, not in
  the deliverable; the deliverable was correct in every case.
