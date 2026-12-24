# S3 Strike — Summary

**LPI-170 Post-ABC Frontier, Strike S3** | 2026-03-13 | ALL CHECKS PASSED

## Deliverables
`s3_exact_oracle.py` (15 KB) | `S3_HeadlineAttack.lean` (8.5 KB) | `S3_HEADLINE_REPORT.md` | `S3_SUMMARY.md`

## Python Oracle (3/3 modes PASS, exit 0)
`python3 -I -B` / `-I -O -B` / `-I -B -W error`: identical output, **0 bare asserts**.
6/6 tests PASS: T1 p-adic negctrl, T2 explicit violation (slack=2), T3 log-volume,
T4 search (3 violations), T5 Strassen (ratio=4>1), T6 stability (10/64).

## Lean (compile + leanchecker PASS)
Lean v4.36.0 + Mathlib fc4f59e5 (pinned). Fix: `triangle_inequality` — `simpa [explicitDistR] using mod_cast h`.
`leanchecker -v`: exit 0. All 5 public theorems: ONLY `[propext, Classical.choice, Quot.sound]`.
**0** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.

## Math
Metric on Fin 4: d01=d03=d12=d23=1, d02=d13=2. Sums: 4,2,2. Max attained once → violates
tree four-point condition. Triangle inequality holds (64 triples). Stable under L∞ < 1/2.
Concrete metric shadow behind `Tensor.HasNonTreeFunctional K` (proved non-constructively in `New/Seed/Main.lean`).

## Cleanup
`/tmp/lpi170_s3_olean` removed. No git repos modified, no GitHub pushes.
