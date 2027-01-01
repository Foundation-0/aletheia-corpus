# LEAN_W4_AUDIT_RECEIPT

Auditor: `lean-auditor-w4`
Board: `grok-lean-kalai-witt-mechA`
UTC: `2027-01-01T10:05:18Z`
Lean: `4.37.1` (`x86_64-unknown-linux-gnu`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, Release)
K-06: `lean -DwarningAsError=true` and `leanchecker --fresh` ran inside a fresh `ISODIR` under `python3 -I -B host_resource_guard.py --pool lean --wait-seconds 300 --exec`. `leanchecker --help` and `leanchecker -h` were not invoked.

## Verdict

**FAIL** on the pair. Witt passes. MechA does not elaborate.

| Track | File sha256 | Theorems | `lean` rc | `leanchecker --fresh` rc | Axioms | R4 | Vacuous | Track |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `witt_carry` | `19e636649cf0800770d7fe3afc570b722d052a31f85ced4c92e3fddb5e28009b` | 107 | 0 (0 bytes) | 0 (0 bytes) | 11 / 18 / 78 | 3/3 | 0 | **PASS** |
| `mechA_tree_stack` | `fcadb386a700ff87dc32489674c77e026f5d3ee344ea595dce63c4f9bbd200e9` | 153 | 1 (48 errors) | 1 | not printed | 3/3 | not scored | **FAIL** |

## Witt

`witt_carry/WittCarryObstruction.lean`, 23277 bytes, 755 lines. Prelude `Init`. No `import` line.

The ten names from the previous fail are absent: `rank_defect_one`, `odd_p_length`, `odd_p_incident_dot`, `odd_p_pairing_eq`, `fano_ambient`, `fano_rank_defect`, `fano_defect_bound`, `d4_jacobian_defect`, `d4_defect_bound`, `d4_xor_residual`.

| Gate | Count |
| --- | --- |
| `theorem` | 107 |
| `sorry` | 0 |
| `admit` | 0 |
| `native_decide` | 0 |
| custom `axiom` | 0 |
| `Mathlib` | 0 |

`#print axioms` on all 107, rc 0, order matches the source. No other axiom appears.

| Class | Count |
| --- | --- |
| does not depend on any axioms | 11 |
| `[propext]` | 18 |
| `[propext, Classical.choice, Quot.sound]` | 78 |

No axioms: `wittCarry2_spec`, `ghostGap_degree2`, `ghostGap_degree3`, `W2.w0_zero`, `W2.w0_one`, `W3.w0_zero`, `W3.w0_one`, `seventyfive_cube`, `trace20475_mod4`, `trace405150_mod4`, `n75_mod4`.

`[propext]` only: `W2.w0_add`, `W2.w0_mul`, `W2.w0_neg`, `W2.w1_zero`, `W2.w1_one`, `W2.add_zero`, `W2.zero_add`, `W2.mul_one`, `W2.one_mul`, `W3.w0_add`, `W3.w0_mul`, `W3.w0_neg`, `W3.w1_zero`, `W3.w2_zero`, `W3.w1_one`, `W3.w2_one`, `W3.add_zero`, `W3.mul_one`.

Crown lines:

```
'WittCarryObstruction.W2.ghost_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W2.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W2.left_distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W2.right_distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W3.ghost_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W3.add_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W3.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.W3.left_distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.mulCross_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.ghostGap_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.wittCarry2_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.wittCarry3_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.no_additive_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.astra96_trace_not_seidel' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.diag_anchor_mod8' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.edge_valuation_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.index_not_square_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.not_four_dvd_odd_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.excess2_val_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.carry_outside_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WittCarryObstruction.not_dvd_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The other 57 of the 78 std-3 theorems print the same three-axiom list.

Vacuity: the ten bare arithmetic shells are gone. The four remaining constant evaluations (`seventyfive_cube`, `trace20475_mod4`, `trace405150_mod4`, `n75_mod4`) state the ASTRA integers used by `astra96_trace_not_seidel`. Definitional anchors (`wittCarry2_spec`, `ghostGap_degree2`, `ghostGap_degree3`, the `w0` unit laws) pin definitions. Vacuous count on this standard: 0.

R4, `witt_carry/verify_witt_carry.py` sha256 `c18f6a9c33a09efd496e7ba3c3fab32ad5cdbfd9883b76b1fef774f968724a8f`. Bare `assert`: 0.

| Mode | rc | stderr | stdout sha256 |
| --- | --- | --- | --- |
| `python3 -I -B` | 0 | 0 | `bdb17f63c408bb830d34c4997cc7966aede744daf7c7a5078b280950116b5f36` |
| `python3 -I -O -B` | 0 | 0 | `bdb17f63c408bb830d34c4997cc7966aede744daf7c7a5078b280950116b5f36` |
| `python3 -I -B -W error` | 0 | 0 | `bdb17f63c408bb830d34c4997cc7966aede744daf7c7a5078b280950116b5f36` |

Stdout ends `checks=18514` and `edge_vp=1`. `cmp` agrees.

## MechA

`mechA_tree_stack/MechACoercivityTreeStack.lean`, 51450 bytes, 1571 lines, sha256 `fcadb386a700ff87dc32489674c77e026f5d3ee344ea595dce63c4f9bbd200e9`. `import Init` only. 153 theorems. `sorry` 0, `admit` 0, `native_decide` 0, custom `axiom` 0, `Mathlib` 0.

The tree section is in the file (`seqPeak`, `bubbleFuel`, `orderChildren_optimal`, `bal_peak`, `bal_sumW`, `bal_separation`, `chain543`). It does not elaborate.

`lean -DwarningAsError=true`: rc 1, 48 errors. `leanchecker --fresh MechACoercivityTreeStack`: rc 1, `Could not find any oleans for: MechACoercivityTreeStack`. `#print axioms` was not run.

R4 on `mechA_tree_stack/verify_mechA_tree_stack.py` sha256 `d369cb55e114b8d4b19abbf3a151d6a195fb4784020ccdc9fb5cc4c2cfba61af` (347 lines). Bare `assert`: 0. This is independent of the Lean failure.

| Mode | rc | stderr | stdout sha256 |
| --- | --- | --- | --- |
| `python3 -I -B` | 0 | 0 | `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66` |
| `python3 -I -O -B` | 0 | 0 | `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66` |
| `python3 -I -B -W error` | 0 | 0 | `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66` |

Stdout record: `checks=166`, `STATUS=PASS`, `bal_peak=d+1`, `bal_sum=2^(d+1)-1`, `exchange=12<17`.

## Surgical fix list

Witt: none.

MechA, on sha256 `fcadb386…`:

1. `sumTo_pick` line 86. `rw [h] at hz` turns the hypothesis into `if n = j`, and the goal still has `if i = j`, so `rw [hz]` does not match. Use `subst h` and then `simp [hz]`.
2. `boosted_quad_e2` line 598. After `rw [quad_add, sym_quad_e2, boost_quad_e2]` the goal is `2 + 1 = 3`. Finish with `decide`.
3. `seqPeak_le_sumPk` line 680, nil case. The goal left is `w ≤ w`. Add `exact Nat.le_refl w`.
4. Lines 687, 705, and 716. `Nat.max_le` is an iff, so `apply Nat.max_le` does not match the `≤` goal. Use `rw [Nat.max_le]`.
5. Replace deprecated `if_pos` with `ite_eq_left` and `if_neg` with `ite_eq_right`. `-DwarningAsError=true` rejects them. Sites include 745, 748, 751, 851, 854, 886, 893, 933, 943, 982, 985, 1017, and 1020.
6. `count_zero_cons` line 751. The `rw` pattern is the `match` inside `countLt`, and the goal is already past that match. Case-split `bs`, or `simp` the definition.
7. Line 786. The goal is `0 + invCount (b :: rest) = 0` and `ht` already says `invCount (b :: rest) = 0`. `simp [ht]`.
8. Lines 851 and 854. `ih` expects a `List Job`. The argument `a` is a `Job`.
9. Lines 862, 997, 1003, and 1006. The nil goals are reflexive (`invCount [] ≤ invCount []`, and the `seqPeak` nil cases). `exact Nat.le_refl _`.
10. Lines 958, 966, and 971. `No goals to be solved`. Delete the extra tactic.
11. `omega` failures at 746, 844, 879, 926, 975, 1010, 1235, and 1342. `(c :: rest).length = rest.length + 1`. Rewrite with `List.length_cons` before `omega`. The fuel hypothesis is one successor off the cons length.
12. Line 1288. `unfold jobsOf` fails inside `PortsZeroList (t :: ts)`. Unfold `PortsZeroList` first.
13. Line 1325. The function passed for the tail has the wrong shape: `List.Mem.tail` is inside a lambda the lemma does not accept.
14. Lines 1369 and 1413. After simplification, `h` has type `r ≤ w ∧ WfList cs`. Split `h` before using a component.
15. `bal_peak` line 1475. `seqPeak_pair_zero 1 (d + 1)` has type `seqPeak 1 [{pk := d + 1, rt := 0}, {pk := d + 1, rt := 0}] = 1 + (d + 1)`. That base weight does not match the goal `peak (bal (d + 1)) = (d + 1) + 1`.
16. `bal_sumW` line 1487. The goal is `1 + (2 ^ (d + 1) - 1 + sumWList [bal d]) = 2 ^ (d + 1 + 1) - 1`. Rewrite `sumWList`, not `sumW (bal d)`.
17. Lines 1548 and 1550. `decide` cannot synthesize `Decidable (PortsZero chain543)` or `Decidable (Wf chain543)`. Prove those two judgments from the constructors, or supply the instances.

## Overall

**FAIL.** Witt passes: 107 theorems, `lean` rc 0, fresh rc 0, axioms `11 / 18 / 78`, R4 stdout `bdb17f63c408bb830d34c4997cc7966aede744daf7c7a5078b280950116b5f36`. MechA fails elaboration: 153 theorems, `lean` rc 1 with 48 errors, fresh rc 1, axioms unmeasured. Its Python verifier passes R4 with stdout `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66`.
