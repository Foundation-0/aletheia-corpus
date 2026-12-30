# Neighbor Excavation Map: U-1 through U-5

Date: 2026-12-30. SOP-29 B3 Breakthrough Cascade. Extends the discrete-derivative mod-8 certification engine (math0#499) and the fixed-width Clifford+T Pareto frontier (math0#498) into adjacent territory. CPU-only planning document; zero builds run during preparation.

## U-1: Extend mod-8 certification to remaining gf2^6..10_mult circuits

**Current state.** #499 proves five literal gate-list equivalences. The `gf2^6_mult` through `gf2^10_mult` circuits from #498 (69/4/382, 97/5/580, 99/5/712, 135/5/1055, 139/5/1157) have verified QASM schedules but no Lean proofs yet.

**Proposal.** Generate `Data/GF2m{M}.lean` literal gate lists from the #498 bundle for each m in {6,7,8,9,10}, then prove amplitude equivalence against the corresponding reference using the existing `check8_sound` discrete-derivative engine. The ANF phase-polynomial structure of gf(2^m) multiplication is regular (bilinear over GF(2)), so the derivative grouping should scale linearly in m.

**Kill gate.** If any single `gf2^m_mult` proof exceeds 60 s kernel time on the shared lock (MemoryMax=8G), stop and re-examine the derivative grouping strategy before proceeding to the next m.

**Falsifiable prediction.** All five gf2^m proofs complete in under 5 minutes total kernel time, because the phase polynomial for GF(2^m) multiplication has O(m^2) monomials and the discrete-derivative check is O(m) derivatives per monomial.

## U-2: Extend certification to adder_8, ham15, qcla_mod_7

**Current state.** #499 covers `adder10_79_20_208_exact` (36 qubits, 307 gates) and `com7_67_16_120_exact` (24 qubits, 229 gates). The #498 frontier also includes `adder_8` (24w, 79/27/146), `ham15-low` (85/37/238), `ham15-med` (180/82/362), and `qcla_mod_7` (187/55/470).

**Proposal.** Same pattern: extract literal gate lists from the bundle, generate Lean `Data/` files, prove equivalence via `check8_sound`. The `ham15` circuits are larger (85 and 180 T gates); the `qcla_mod_7` circuit has 187 T gates and may stress the derivative grouping.

**Kill gate.** If `qcla_mod_7` (187 T gates) requires more than 16 GB peak RSS during `lake build`, stop. The carry-bijection coordinate system may need a different chunk boundary strategy for modular reduction circuits.

**Falsifiable prediction.** `adder_8` and `ham15-low` prove cleanly (under 30 s each). `ham15-med` and `qcla_mod_7` are the stress cases; at least one may hit the kill gate.

## U-3: Close the FRONTIER_OPEN benchmarks (mod_red_21, gf2^5_mult)

**Current state.** #498 honestly discloses two misses: `mod_red_21` (70 vs GTO 64) and `gf2^5_mult` (59 vs Fisher 49, V-branch transfer unverified).

**Proposal (mod_red_21).** The GTO circuit achieves 64 T gates. Our best is 70. The gap is 6 T gates. Run a targeted mutation campaign seeded from the GTO circuit structure, using the #498 verifier's exact-checking pipeline. Focus on the modular reduction identity: x mod 21 for x < 2^k can be decomposed via 21 = 16 + 4 + 1, suggesting a shift-add structure that may admit a lower-T decomposition.

**Proposal (gf2^5_mult).** Fisher achieves 49 T gates; our best is 59. The V-branch transfer was unverified. Investigate whether the Fisher diagonal-signature scoring (free Clifford completion) admits a direct Clifford+T synthesis at 49 T without the free-completion assumption.

**Kill gate (both).** If 500 CPU-hours of targeted search yields no improvement over 70 (mod_red_21) or 59 (gf2^5_mult), record as confirmed local optima under the current cost model and stop.

**Falsifiable prediction.** mod_red_21 can be brought to 66 or below within 100 CPU-hours by exploiting the 21 = 16+4+1 decomposition. gf2^5_mult stays at 59 because the Fisher 49 relies on free Clifford completion that does not survive exact Clifford+T synthesis.

## U-4: Port to Reed-Muller / T-count lower bounds

**Current state.** The `check8_sound` engine proves that a phase polynomial over Z/8Z correctly determines the unitary action. This is a certifying checker, not a lower-bound prover.

**Proposal.** Investigate whether the discrete-derivative structure used in `check8_sound` can be inverted: given a target unitary, compute the minimal number of T gates required by analyzing the degree of the phase polynomial in the path-sum expansion. Reed-Muller decoding theory (the phase polynomial is a Reed-Muller codeword) may give lower bounds on T-count for specific circuit families.

**Kill gate.** If the lower-bound approach cannot distinguish between the known T-counts of any two circuits in the #498 benchmark set (i.e., it proves nothing tighter than the trivial bound), stop. The approach is only worth pursuing if it can prove at least one non-trivial lower bound.

**Falsifiable prediction.** The approach will prove a lower bound of T >= 4 for gf2^4_mult (currently 39 T in the #499 proof, but the functional minimum may be much lower). If it cannot prove even this, the approach is too weak.

## U-5: Port to fault-tolerant magic-state factory layouts

**Current state.** All #498/#499 results are circuit-level (T count, T depth, CNOT count). No connection to physical magic-state factory layout or distillation scheduling.

**Proposal.** Map the Pareto-optimal T-depth profiles from #498 onto a surface-code magic-state factory model. The T-depth values (20 for qcla_adder_10, 16 for qcla_com_7, 4-5 for gf2^m_mult) determine the distillation pipeline depth. Investigate whether the CNOT counts (208, 120, 382-1157) create routing congestion that dominates the factory footprint.

**Kill gate.** If the factory-layout model shows that CNOT routing overhead exceeds T-count savings for at least 15 of the 19 benchmarks, stop. The circuit-level Pareto frontier does not translate to factory-level wins if routing dominates.

**Falsifiable prediction.** For the gf2^m_mult family (T-depth 4-5, very low), the factory layout is T-dominated and the #498 circuits give real wins. For qcla_adder_10 (T-depth 20, 208 CNOTs), routing overhead eats the T savings.

## Depth-2 Proposals with Sharp Kill Gates

### Proposal A: Cross-benchmark derivative sharing

**Depth.** 2 (builds on U-1 and U-2).

**Idea.** The discrete-derivative phase-polynomial checks for `adder_8`, `adder10`, `qcla_adder_10` share structural similarities (all are adder circuits). Extract common derivative sub-patterns and prove them once as shared lemmas, reducing total kernel time across all adder proofs.

**Kill gate.** If shared lemmas reduce total build time by less than 20% across the three adder proofs, abandon. The added complexity of the shared-lemma infrastructure is not justified below that threshold.

### Proposal B: Automated bundle-to-Lean pipeline

**Depth.** 2 (builds on U-1, U-2, U-3).

**Idea.** Write a generator that takes any `lean_handoff_bundle.json` from the #498 verifier and produces complete `Data/`, `Run/`, `Equiv/` Lean files with proved theorems, zero manual intervention. Currently `gen_lean_data.py` requires per-circuit configuration.

**Kill gate.** If the automated pipeline cannot reproduce the existing five #499 proofs byte-for-byte (same theorem statements, same proof terms), stop. The pipeline is only useful if it is a strict generalization of the existing manual process.

### Proposal C: Mod-8 certification for non-Clifford+T gates

**Depth.** 2 (builds on the `check8_sound` engine from #499).

**Idea.** The mod-8 phase-polynomial certification works because Clifford+T gates produce phases in Z/8Z. Investigate whether the same discrete-derivative technique extends to circuits containing arbitrary Z-rotation gates (phases in R, not Z/8Z), by working modulo increasingly fine subgroups of the circle group.

**Kill gate.** If the approach cannot handle a single arbitrary Z-rotation gate (e.g., Rz(pi/7)) within the existing proof architecture, stop. The mod-8 structure is fundamental to Clifford+T and may not generalize.

## Summary Table

| Lens | Target | Depth | Kill gate metric | Predicted outcome |
|---|---|---|---|---|
| U-1 | gf2^6..10_mult Lean proofs | 1 | 60 s per proof | All five pass under 5 min total |
| U-2 | adder_8, ham15, qcla_mod_7 | 1 | 16 GB RSS on qcla_mod_7 | adder_8/ham15-low pass; qcla_mod_7 stressed |
| U-3 | mod_red_21, gf2^5_mult | 1 | 500 CPU-hours no improvement | mod_red_21 improves; gf2^5_mult confirmed optimal |
| U-4 | T-count lower bounds via Reed-Muller | 1 | Must prove T >= 4 for gf2^4 | Too weak; cannot distinguish known circuits |
| U-5 | Magic-state factory layouts | 1 | Routing > T savings on 15/19 | gf2^m wins; qcla_adders lose to routing |
| A | Cross-benchmark derivative sharing | 2 | < 20% build time reduction | Abandon; overhead not justified |
| B | Automated bundle-to-Lean pipeline | 2 | Must reproduce 5 existing proofs byte-exact | Succeeds; strict generalization |
| C | Non-Clifford+T mod-8 certification | 2 | Cannot handle Rz(pi/7) | Fails; mod-8 is Clifford+T-specific |
