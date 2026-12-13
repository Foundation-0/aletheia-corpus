All 16 files read. Final audit:

## Audit Verdicts

**Study A (`math0_99`) — PASS**
- Lean `Kuo.lean`: `prelude` + `Init` only; zero `sorry`/`axiom`/`native_decide`/`Classical.choice`; `#print axioms` on all ~100 theorems; `by decide +kernel` is kernel reduction, not native. Identity theorems (`dodgson3/4`, `plucker6`, `pfSquare4/6`, `k33Obstruction`) are universally quantified over symbolic `var i` expressions — no numeric `rfl` tautologies.
- C: all invariants recomputed via Bareiss/`__builtin_*_overflow`-guarded `__int128`; byte-exact canonical-JSON comparison; no hardcoded summaries.
- Python: `Fraction`-exact, `require()` not bare `assert`, 100 mutants/class. STUDY.md scope-honest, no IDs/host paths.

**Study B (`transverse12`) — PASS**
- `lean/VisualTaint.lean` is only the root import; the four proof files are outside the audited set but are token-audited by both verifiers (`sorry`/`native_decide`/`axiom` scans + 1:1 `#print axioms` coverage check, `verify.c` `audit_lean_dir`, `verify.py` `audit_lean_sources`).
- C: recomputes everything from parsed grids with `safe_*_i64` + manual 128-bit CS; strict JSON rejects dup keys/floats. Python: `check()`, `Fraction`, 461-mutant suite. README has explicit scope-limits section.

**Study C (`silikernels31`) — PASS**
- Lean: pure `Init`, `#print axioms` on all 74; genuinely universal (`doorbell_capacity_necessary_and_sufficient` is an `iff` over all states; `gumbel_argmax_unique` over arbitrary `Fin K`).
- C/Python: `__int128`/`Fraction` recomputation from parsed configs, 72/72 mutants; floats confined to isolated volatile negative control.

**Study D (`siliquant159_hardened`) — PASS**
- Hardened Lean now proves **universal algebraic laws**, not numeric tautologies: `cauchy_schwarz_vec8`, `damping_strictly_monotone`, `precision_allocation_ratio_law`, `equal_bit_budget_product_law`, `quantizeScaled_odd/exact_multiple/grid_refinement/sub_half_zero/jump_pos`, `radial_rescale_strict_contraction`, `adaptive_eot_non_immunity_lower_bound`, and `vctrl_zero_expert_perturbation_invariance` (quantified over arbitrary `v`, `wExp`, `k_i`, `m`, `sH`, `sL`). The ten `witness_*` theorems only instantiate those laws on certificate vectors. 169 `#print axioms`, no `sorry`/`axiom`/`native_decide`.
- C: recomputes every field from parsed inputs, `narrow()` overflow guards, zero floats. Python: `Fraction`-only, `require()`, 72 real mutants. STUDY.md honestly disclaims immunity.
- Minor note (not a defect): `verify_pcwsc_firewall.py:236` hardcodes `"bit_budget_average": "3"` and `"spike_amplitude": "87/50"` in `results`; the independent C verifier recomputes both (`bitsum/n`, `exact_sqrt`), so the pair is cross-checked.

## Top hardenings
1. Study D Python: recompute `bit_budget_average` and `spike_amplitude` from inputs instead of literals (C already does; closes the single-implementation gap).
2. Study B: ship `lean/VisualTaint/{ZZ,Taint,JacobianSeam,NullTomography}.lean` + `VerifyAxioms.lean` in the audited artifact set so the 111-theorem claim is directly inspectable rather than only token-audited.
