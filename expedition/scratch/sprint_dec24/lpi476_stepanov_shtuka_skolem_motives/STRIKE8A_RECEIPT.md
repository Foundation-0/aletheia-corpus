# Strike 8A verification receipt

**LPI-476 · Lean 4.37.1 · PASS**  
The standalone file contains 86 named theorems. The final compilation and fresh replay returned RC 0 with zero warnings. All three independent Python runs returned RC 0 and their output was byte-identical. This verifies finite mathematics, algorithms on supplied certificates and conditional implications. It establishes no unconditional motivic RH, elliptic-curve RH, effective Subspace theorem or general Skolem algorithm.

## Three findings to carry forward

1. **Signed shifts sum to zero on a closed sequence of legs.** The rank rectangle is a consequence of inclusion–exclusion. Its nonnegative cells can still cancel in the signed degree. The finite walk theorem forces a negative shift somewhere whenever the closed walk has a positive one. Any proposed global positive test must address cancellation. The prime obstruction is separate. In the exact central model even the cubic estimate is proved for arbitrary Boolean support.
2. **An index ceiling and a zero progression need different certificates.** The proof descends to a primitive subsum at the same index, maximizes the height-derived bounds and handles each residue separately. With the class data in hand it proves an explicit periodic tail. The concrete order-three sequence vanishes exactly at index 12. The order-four sequence stays positive at all indices.
3. **The comparison row can be inverted, while the analytic realization remains external.** Retaining rank and fixing the floor lets us convert between the #72 and #73 scalar comparisons without loss. A concrete active row at equality disproves the relaxed budget test. The elliptic route starts with modularity. The general route also needs a specified converse package, beyond continuation through a boundary. Both require an actual arithmetic zero-detecting comparison.

## Artifacts and byte identity

The detached [SHA256SUMS.txt](SHA256SUMS.txt) includes this receipt and the three payloads. Keeping the receipt digest there avoids a circular self-hash. Existing prompt, task logs and administrative scripts are outside this deliverable set. The object digest below refers to the temporary build before cleanup.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| [STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md](STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md) | 39469 | `019632a0a0002ac62c9ca8f99e01980f31ec750e0d4c2ca61188767349366a16` |
| [StepanovShtukaSkolemMotivesBridge.lean](StepanovShtukaSkolemMotivesBridge.lean) | 66179 | `e47946a772d30246445afcaa738a6a0dfa7e03cbb0e4b9c6b2dea1ed0b7bfe47` |
| [verify_stepanov_shtuka_skolem.py](verify_stepanov_shtuka_skolem.py) | 10592 | `7db66267d6ed7596d54c2b61785625d13a958ffb80a9a5fdcfb40f146ba6bd68` |
| StepanovShtukaSkolemMotivesBridge.olean (temporary) | 3375144 | `c4b4c51045c107ca6ce6fa30a3d3f2b076021b801045eb6ce2af11ca0773397f` |

## Replay protocol and captured streams

Run from the output directory in Bash. The environment pinned the toolchain, the guarded commands ran sequentially and both tools used the object directory shown below. Earlier guard refusals on busy or low-memory intervals were retried through the same guard. The tables and verbatim streams record the successful final source build and replay. Neither command suppressed diagnostics.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
mkdir -p /tmp/lpi476_lean_check
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.elan/bin/lean --version
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/lpi476_lean_check/StepanovShtukaSkolemMotivesBridge.olean StepanovShtukaSkolemMotivesBridge.lean
export LEAN_PATH=/tmp/lpi476_lean_check
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh StepanovShtukaSkolemMotivesBridge
sha256sum StepanovShtukaSkolemMotivesBridge.lean /tmp/lpi476_lean_check/StepanovShtukaSkolemMotivesBridge.olean
unlink /tmp/lpi476_lean_check/StepanovShtukaSkolemMotivesBridge.olean
rmdir /tmp/lpi476_lean_check
```

| Invocation | RC | stdout bytes | stdout SHA-256 | stderr bytes |
|---|---:|---:|---|---:|
| `lean --version` | 0 | 106 | `5e9a25eeb9848082754640e5a8511f22bb8e57550dea00a471bf0ff763af93b7` | 0 |
| `lean -o` | 0 | 12660 | `25df6b4a9edb1c31f553ea8512bf891a9087576761e106a2c5c82464465ceeb7` | 0 |
| `leanchecker --fresh` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0 |

All empty streams have SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. Each stderr stream was empty, including all Python modes. Fresh-checker stdout was also empty. The complete version output follows.

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
```

The sole import is `Std`. Static checks found zero proof holes, user axioms, native decisions, unsafe declarations or option overrides. The complete compilation output appears at the end of this receipt. It comprises one `#print axioms` result for each named theorem, definition and abbreviation. Source names and output names matched in order. For 42 the dependency list is empty. Other lists contain only the standard names `propext`, `Classical.choice` and `Quot.sound` in the combinations below.

| Exact list | Count |
|---|---:|
| `none` | 42 |
| `propext` | 20 |
| `propext, Classical.choice, Quot.sound` | 95 |
| `propext, Quot.sound` | 8 |

## Independent R4 verification

The Python 3.14.8 script imports only standard-library arithmetic and enumeration tools. It never reads the Lean source or its outputs. The syntax audit found zero bare assertions and zero floating-point literals. All arithmetic uses integers or fractions. The following commands were run individually.

```bash
python3 -I -B verify_stepanov_shtuka_skolem.py
python3 -I -O -B verify_stepanov_shtuka_skolem.py
python3 -I -B -W error verify_stepanov_shtuka_skolem.py
```

| Mode | RC | stdout bytes | stdout SHA-256 | stderr bytes |
|---|---:|---:|---|---:|
| `-I -B` | 0 | 511 | `20aacbdb0d3b45545ca96b2bada5ccbe42c67836211bd231e1b2a6f917ca223b` | 0 |
| `-I -O -B` | 0 | 511 | `20aacbdb0d3b45545ca96b2bada5ccbe42c67836211bd231e1b2a6f917ca223b` | 0 |
| `-I -B -W error` | 0 | 511 | `20aacbdb0d3b45545ca96b2bada5ccbe42c67836211bd231e1b2a6f917ca223b` | 0 |

Each of the three stdout streams consists of these exact bytes, including the final newline.

```text
A  4096 closed walks, exact signed cancellation
A  GF(2)^3 flags  697 pairs, 168 bases, signed example [-1,1,1]
A  4096 binary 3x4 matrices, 2186 GF(3) polynomials, 58 sharp bills
B  indices 0..80, order 3 hits [12], order 4 hits [], 1506 S-unit frames
B  periods 1..9, zero progression, finite class, primitive masks [3,12]
C  15000 comparison rows, 15 equality cases, weights -12..12
D  32 open thresholds, 172 primes, 1023 cubic cuts, 50 dyadic bounds, central m >= 3
PASS  independent exact finite controls
```

### Independent tests and their limits

* **A** uses all simultaneous splittings available from the 168 bases to find a compatible basis for each pair and reconstructs its cell histogram. It tests closed walks, bitmask nullspaces and Hasse coefficients over a different field. Charging the same point twice fails the naive degree test.
* **B** uses formal generating series, an exponential formula, subset masks and rational absolute values at two finite places. The primitive masks `3` and `12` pick disjoint cancelling pairs. The windows are finite controls. The all-index conclusions for the two recurrences are Lean proofs.
* **C** tests exact recovery of the budget, strict separation and equality cases. The parameter sweep does not validate arithmetic inputs. The two-point Lean model checks that central zeros and off-line active tests can coexist.
* **D** computes lower rational cubic approximants by integer square roots. The samples cannot certify reciprocal-prime divergence, which is a named external input. The generic theorem also needs pointwise block estimates. The exact central theorem dispenses with those estimates once the explicit central moment formula is chosen.

## SOP-27 document checks

The local structural gate returned RC 0 and PASS on G1 through G8 for the architectural report and this verification audit. It counted 15 unique file and line references, including 11 Lean references. The two documents supply the mathematical analysis and test audit. This is a coverage check, with no implication of a second independent mathematical proof.

```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/sop27_generative_gate.py --files STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md STRIKE8A_RECEIPT.md --modules JetGrid BinaryJets EffectiveSubspaceHypothesis SkolemClass P124Row DegreeWalk StepanovShtukaZeroLock PrimeDiagonal --derived relative_position_shift primitive_subsum_of_zero periodic_tail RH_for_Motive central_exact
```

## Theorem inventory

Every entry below is a theorem in namespace `Strike8A`. Line numbers refer to the hashed source. The other 105 declarations are 76 definitions, 3 abbreviations, 24 structures and 2 inductives.

### A · Ranked flags, divisors and binary kernels (35)

| Line | Name |
|---:|---|
| [46](StepanovShtukaSkolemMotivesBridge.lean#L46) | `RankedLattice.meet_mono` |
| [52](StepanovShtukaSkolemMotivesBridge.lean#L52) | `RankedLattice.rank_rectangle` |
| [84](StepanovShtukaSkolemMotivesBridge.lean#L84) | `SubspaceFlags.dim_ambient` |
| [100](StepanovShtukaSkolemMotivesBridge.lean#L100) | `jetCount_cast` |
| [106](StepanovShtukaSkolemMotivesBridge.lean#L106) | `jetSum_add` |
| [112](StepanovShtukaSkolemMotivesBridge.lean#L112) | `jetSum_sub` |
| [118](StepanovShtukaSkolemMotivesBridge.lean#L118) | `jetSum_scalar` |
| [124](StepanovShtukaSkolemMotivesBridge.lean#L124) | `jetSum_comm` |
| [137](StepanovShtukaSkolemMotivesBridge.lean#L137) | `jet_telescope` |
| [149](StepanovShtukaSkolemMotivesBridge.lean#L149) | `jet_weighted_telescope` |
| [169](StepanovShtukaSkolemMotivesBridge.lean#L169) | `JetGrid.P_decreasing` |
| [172](StepanovShtukaSkolemMotivesBridge.lean#L172) | `JetGrid.Q_decreasing` |
| [180](StepanovShtukaSkolemMotivesBridge.lean#L180) | `JetGrid.m_exact` |
| [187](StepanovShtukaSkolemMotivesBridge.lean#L187) | `JetGrid.row_mass` |
| [198](StepanovShtukaSkolemMotivesBridge.lean#L198) | `JetGrid.column_mass` |
| [215](StepanovShtukaSkolemMotivesBridge.lean#L215) | `JetGrid.conservation` |
| [222](StepanovShtukaSkolemMotivesBridge.lean#L222) | `JetGrid.relative_position_shift` |
| [236](StepanovShtukaSkolemMotivesBridge.lean#L236) | `SubspaceFlags.dimP` |
| [243](StepanovShtukaSkolemMotivesBridge.lean#L243) | `SubspaceFlags.dimQ` |
| [250](StepanovShtukaSkolemMotivesBridge.lean#L250) | `SubspaceFlags.conservation` |
| [268](StepanovShtukaSkolemMotivesBridge.lean#L268) | `SectionDivisor.order_insert` |
| [282](StepanovShtukaSkolemMotivesBridge.lean#L282) | `SectionDivisor.order_upper` |
| [295](StepanovShtukaSkolemMotivesBridge.lean#L295) | `SectionDivisor.order_lower` |
| [310](StepanovShtukaSkolemMotivesBridge.lean#L310) | `stepanov_vanishing_bound` |
| [324](StepanovShtukaSkolemMotivesBridge.lean#L324) | `BinaryJets.prepend_inj` |
| [333](StepanovShtukaSkolemMotivesBridge.lean#L333) | `BinaryJets.length_vectors` |
| [340](StepanovShtukaSkolemMotivesBridge.lean#L340) | `BinaryJets.nodup_vectors` |
| [353](StepanovShtukaSkolemMotivesBridge.lean#L353) | `BinaryJets.mem_vectors` |
| [369](StepanovShtukaSkolemMotivesBridge.lean#L369) | `BinaryJets.pigeonhole` |
| [390](StepanovShtukaSkolemMotivesBridge.lean#L390) | `BinaryJets.xor_exchange` |
| [393](StepanovShtukaSkolemMotivesBridge.lean#L393) | `BinaryJets.dot_add` |
| [405](StepanovShtukaSkolemMotivesBridge.lean#L405) | `BinaryJets.auxiliary_section_exists` |
| [422](StepanovShtukaSkolemMotivesBridge.lean#L422) | `BinaryJets.stepanov_elimination` |
| [438](StepanovShtukaSkolemMotivesBridge.lean#L438) | `BinaryJets.sample_section` |
| [483](StepanovShtukaSkolemMotivesBridge.lean#L483) | `crossing_example` |

### B · Skolem bounds, residues and recurrence witnesses (22)

| Line | Name |
|---:|---|
| [502](StepanovShtukaSkolemMotivesBridge.lean#L502) | `skolem_window_iff` |
| [517](StepanovShtukaSkolemMotivesBridge.lean#L517) | `skolem_decidable_of_effective_bound` |
| [543](StepanovShtukaSkolemMotivesBridge.lean#L543) | `primitive_subsum_of_zero` |
| [559](StepanovShtukaSkolemMotivesBridge.lean#L559) | `mem_allSublists` |
| [570](StepanovShtukaSkolemMotivesBridge.lean#L570) | `le_maxIndex` |
| [621](StepanovShtukaSkolemMotivesBridge.lean#L621) | `skolem_iff_residue` |
| [631](StepanovShtukaSkolemMotivesBridge.lean#L631) | `zero_of_identically_zero_residue` |
| [658](StepanovShtukaSkolemMotivesBridge.lean#L658) | `uniform_skolem_iff_residues` |
| [672](StepanovShtukaSkolemMotivesBridge.lean#L672) | `SkolemClass.correct` |
| [682](StepanovShtukaSkolemMotivesBridge.lean#L682) | `skolem_class_search_iff` |
| [688](StepanovShtukaSkolemMotivesBridge.lean#L688) | `skolem_true_of_zero_class` |
| [698](StepanovShtukaSkolemMotivesBridge.lean#L698) | `SkolemClass.stable` |
| [710](StepanovShtukaSkolemMotivesBridge.lean#L710) | `periodic_tail` |
| [743](StepanovShtukaSkolemMotivesBridge.lean#L743) | `positive_sum_of_nonempty` |
| [755](StepanovShtukaSkolemMotivesBridge.lean#L755) | `positive_state` |
| [786](StepanovShtukaSkolemMotivesBridge.lean#L786) | `delayed_three_window` |
| [791](StepanovShtukaSkolemMotivesBridge.lean#L791) | `positive_four_window` |
| [794](StepanovShtukaSkolemMotivesBridge.lean#L794) | `positive_four_no_zero` |
| [801](StepanovShtukaSkolemMotivesBridge.lean#L801) | `delayed_three_gap` |
| [811](StepanovShtukaSkolemMotivesBridge.lean#L811) | `delayed_three_above` |
| [822](StepanovShtukaSkolemMotivesBridge.lean#L822) | `delayed_three_exact` |
| [901](StepanovShtukaSkolemMotivesBridge.lean#L901) | `mixed_certificate_check` |

### C · Finite comparisons, leg walks and conditional RH (16)

| Line | Name |
|---:|---|
| [957](StepanovShtukaSkolemMotivesBridge.lean#L957) | `P124Row.rigidity` |
| [964](StepanovShtukaSkolemMotivesBridge.lean#L964) | `P124Row.extinction` |
| [995](StepanovShtukaSkolemMotivesBridge.lean#L995) | `P124Row.join_split` |
| [1002](StepanovShtukaSkolemMotivesBridge.lean#L1002) | `PillarRow.split_join` |
| [1009](StepanovShtukaSkolemMotivesBridge.lean#L1009) | `P124Row.strict_separation` |
| [1030](StepanovShtukaSkolemMotivesBridge.lean#L1030) | `JetTest.identical_rows` |
| [1034](StepanovShtukaSkolemMotivesBridge.lean#L1034) | `JetTest.eliminate` |
| [1048](StepanovShtukaSkolemMotivesBridge.lean#L1048) | `DegreeWalk.total` |
| [1059](StepanovShtukaSkolemMotivesBridge.lean#L1059) | `DegreeWalk.cancellation` |
| [1124](StepanovShtukaSkolemMotivesBridge.lean#L1124) | `MotivicLData.normalization` |
| [1176](StepanovShtukaSkolemMotivesBridge.lean#L1176) | `StepanovShtukaZeroLock.zero_free` |
| [1185](StepanovShtukaSkolemMotivesBridge.lean#L1185) | `RH_of_automorphy` |
| [1190](StepanovShtukaSkolemMotivesBridge.lean#L1190) | `RH_for_E_over_Q` |
| [1197](StepanovShtukaSkolemMotivesBridge.lean#L1197) | `RH_for_Motive` |
| [1213](StepanovShtukaSkolemMotivesBridge.lean#L1213) | `Controls.sharp_threshold` |
| [1273](StepanovShtukaSkolemMotivesBridge.lean#L1273) | `Controls.realized_model` |

### D · Positive series and the central prime blocks (13)

| Line | Name |
|---:|---|
| [1296](StepanovShtukaSkolemMotivesBridge.lean#L1296) | `ratPartial_upper` |
| [1311](StepanovShtukaSkolemMotivesBridge.lean#L1311) | `slab_upper` |
| [1329](StepanovShtukaSkolemMotivesBridge.lean#L1329) | `dyadic_majorant` |
| [1378](StepanovShtukaSkolemMotivesBridge.lean#L1378) | `exponent_at_boundary` |
| [1385](StepanovShtukaSkolemMotivesBridge.lean#L1385) | `exponent_above_boundary` |
| [1393](StepanovShtukaSkolemMotivesBridge.lean#L1393) | `PrimeDiagonal.schatten_iff` |
| [1409](StepanovShtukaSkolemMotivesBridge.lean#L1409) | `central_schatten` |
| [1416](StepanovShtukaSkolemMotivesBridge.lean#L1416) | `finite_jet_separation` |
| [1431](StepanovShtukaSkolemMotivesBridge.lean#L1431) | `central_minorant` |
| [1459](StepanovShtukaSkolemMotivesBridge.lean#L1459) | `central_decay` |
| [1470](StepanovShtukaSkolemMotivesBridge.lean#L1470) | `central_cube` |
| [1494](StepanovShtukaSkolemMotivesBridge.lean#L1494) | `central_cubic_summable` |
| [1510](StepanovShtukaSkolemMotivesBridge.lean#L1510) | `central_exact` |

## Complete compiler stdout and axiom audit

```text
'Strike8A.RankedLattice.meet_mono' does not depend on any axioms
'Strike8A.RankedLattice.rank_rectangle' does not depend on any axioms
'Strike8A.SubspaceFlags.grid' depends on axioms: [propext]
'Strike8A.SubspaceFlags.dim_ambient' depends on axioms: [propext]
'Strike8A.jetSum' does not depend on any axioms
'Strike8A.jetCount' does not depend on any axioms
'Strike8A.jetCount_cast' does not depend on any axioms
'Strike8A.jetSum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.jetSum_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.jetSum_scalar' depends on axioms: [propext]
'Strike8A.jetSum_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.jet_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.jet_weighted_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetGrid.P' depends on axioms: [propext]
'Strike8A.JetGrid.Q' depends on axioms: [propext]
'Strike8A.JetGrid.P_decreasing' depends on axioms: [propext]
'Strike8A.JetGrid.Q_decreasing' depends on axioms: [propext]
'Strike8A.JetGrid.m' does not depend on any axioms
'Strike8A.JetGrid.m_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetGrid.row_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetGrid.column_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetGrid.mass' does not depend on any axioms
'Strike8A.JetGrid.shift' does not depend on any axioms
'Strike8A.JetGrid.degreeP' depends on axioms: [propext]
'Strike8A.JetGrid.degreeQ' depends on axioms: [propext]
'Strike8A.JetGrid.conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetGrid.relative_position_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.SubspaceFlags.dimP' depends on axioms: [propext]
'Strike8A.SubspaceFlags.dimQ' depends on axioms: [propext]
'Strike8A.SubspaceFlags.conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.SectionDivisor.inJet' does not depend on any axioms
'Strike8A.SectionDivisor.totalOrder' does not depend on any axioms
'Strike8A.SectionDivisor.order_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.SectionDivisor.order_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.SectionDivisor.order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.stepanov_vanishing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.BinaryJets.Vec' does not depend on any axioms
'Strike8A.BinaryJets.prepend' depends on axioms: [propext]
'Strike8A.BinaryJets.prepend_inj' depends on axioms: [propext, Quot.sound]
'Strike8A.BinaryJets.vectors' depends on axioms: [propext]
'Strike8A.BinaryJets.length_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.BinaryJets.nodup_vectors' depends on axioms: [propext, Quot.sound]
'Strike8A.BinaryJets.mem_vectors' depends on axioms: [propext, Quot.sound]
'Strike8A.BinaryJets.pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.BinaryJets.zeroVec' does not depend on any axioms
'Strike8A.BinaryJets.addVec' does not depend on any axioms
'Strike8A.BinaryJets.dot' depends on axioms: [propext]
'Strike8A.BinaryJets.evaluate' depends on axioms: [propext]
'Strike8A.BinaryJets.xor_exchange' does not depend on any axioms
'Strike8A.BinaryJets.dot_add' depends on axioms: [propext]
'Strike8A.BinaryJets.auxiliary_section_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.BinaryJets.stepanov_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.BinaryJets.sampleMatrix' does not depend on any axioms
'Strike8A.BinaryJets.sampleSection' does not depend on any axioms
'Strike8A.BinaryJets.sample_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.coordinateLattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.crossingFlags' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.crossing_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.decideSkolemBounded' does not depend on any axioms
'Strike8A.skolem_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.skolem_decidable_of_effective_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.skolemDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.sumTerms' does not depend on any axioms
'Strike8A.PrimitiveZero' does not depend on any axioms
'Strike8A.primitive_subsum_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.allSublists' does not depend on any axioms
'Strike8A.mem_allSublists' depends on axioms: [propext, Quot.sound]
'Strike8A.maxIndex' does not depend on any axioms
'Strike8A.le_maxIndex' depends on axioms: [propext]
'Strike8A.effectiveBoundOfSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.onResidue' does not depend on any axioms
'Strike8A.skolem_iff_residue' depends on axioms: [propext]
'Strike8A.zero_of_identically_zero_residue' does not depend on any axioms
'Strike8A.skolemDecisionOfResidues' depends on axioms: [propext, Quot.sound]
'Strike8A.UniformSkolem' does not depend on any axioms
'Strike8A.UniformResidueSkolem' does not depend on any axioms
'Strike8A.restrictSkolem' does not depend on any axioms
'Strike8A.assembleSkolem' depends on axioms: [propext, Quot.sound]
'Strike8A.uniform_skolem_iff_residues' depends on axioms: [propext, Quot.sound]
'Strike8A.SkolemClass.search' does not depend on any axioms
'Strike8A.SkolemClass.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.skolemClassSearch' depends on axioms: [propext, Quot.sound]
'Strike8A.skolem_class_search_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.skolem_true_of_zero_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.SkolemClass.cutoff' does not depend on any axioms
'Strike8A.SkolemClass.stable' does not depend on any axioms
'Strike8A.periodicStart' does not depend on any axioms
'Strike8A.periodic_tail' depends on axioms: [propext]
'Strike8A.LinearRecurrence.step' does not depend on any axioms
'Strike8A.LinearRecurrence.state' does not depend on any axioms
'Strike8A.evalRec' does not depend on any axioms
'Strike8A.positive_sum_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.positive_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.delayedThree' does not depend on any axioms
'Strike8A.positiveFour' does not depend on any axioms
'Strike8A.delayed_three_window' does not depend on any axioms
'Strike8A.positive_four_window' does not depend on any axioms
'Strike8A.positive_four_no_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.GapInvariant' depends on axioms: [propext]
'Strike8A.delayed_three_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.delayed_three_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.delayed_three_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.mixedExample' does not depend on any axioms
'Strike8A.oddTerms' does not depend on any axioms
'Strike8A.oddHeight' does not depend on any axioms
'Strike8A.oddHeightCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.oddGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.mixedOddBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.mixedCertificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.mixed_certificate_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.rationalCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.RealCut.onLine' does not depend on any axioms
'Strike8A.P124Parameters.margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.extinction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.PillarRow.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.join_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.PillarRow.split_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.P124Row.strict_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetTest.toMaster' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetTest.byDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetTest.identical_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.JetTest.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.DegreeWalk.total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.DegreeWalk.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.MotivicLData.center' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.MotivicLData.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.MotivicLData.Automorphy' does not depend on any axioms
'Strike8A.MotivicLData.RH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.MotivicLData.normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.StepanovShtukaZeroLock.zero_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.RH_of_automorphy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.RH_for_E_over_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.RH_for_Motive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.margins' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.activeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.sharp_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.modelTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.modelLock' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.Controls.realized_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.ratPartial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.ratPartial_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.slab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.slab_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.dyadic_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.reciprocalGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.PrimeDiagonal.Schatten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.momentExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.criticalAbscissa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.exponent_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.exponent_above_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.PrimeDiagonal.schatten_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_schatten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.finite_jet_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.centralBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_cubic_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strike8A.central_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
