# SOP-27 Why-Peel · PR #291 · Hasse–Weil over ℚ

**Decision on 2026-12-20** — `SOUND_GENUINE` for the extraction and `EXACT_MATCH` for the statement. The two certificates answer different questions. A proposition can match perfectly and still have no proof. A successful build can prove a weaker proposition. Both tests matter here.

Paths use the [audit source map](STRIKE2_HW_T3_FIDELITY_AUDIT.md#source-map). The tested pins are math0 `cd2afeb9`, bsd-further `1446e4a`, and formal-conjectures `c77fdd4`. The T3 inversion test below challenges the separate T3 fidelity verdict.

## Wall 1 · Does continuation require the whole weak BSD proof?

**Why can the extraction stop early?** The proof needs an entire function and an identity on a half-plane. Once modularity supplies a form with all the right coefficients, Mellin continuation and coefficient transport supply both. Neither the rank nor the order of vanishing is an input.

- **T1 · Prototype versus tooling.** The six imports at `H/HasseWeilRat.lean:12-17` determine one sufficient dependency graph. From the 14,016-module weak BSD closure, 12,611 modules fall away. The graph has 1,405 OAI modules. The CI log contains those same 1,405 names exactly once. The larger Lake job count is a tooling artifact. There is no proof of minimality or of a proportional runtime saving.
- **T2 · Change the basis.** Replace the module metric with mathematical obligations. `R/LT/Coda.lean:9-11` supplies modularity. `B/BSD/RADCOM/C09/Energy/Analytic.lean:196-220` supplies analytic continuation. `B/BSD/AtlasEuler.lean:78-89` and `H/HasseWeilRat.lean:46-67` identify all integer coefficients. The same three obligations survive changes of file organization.
- **T3 · Constraint-drop inversion.** Strip the ramp bound from the output. The local replay still succeeds. Strip the modularity construction too and a new premise appears, `hm : XL.Modularity` (`replay_hw_endpoint.py:42-46`). The apparent shortcut bypasses the proof's main bottleneck only by assuming it. In the original, `R/XL/Assembly.lean:41-89` and `R/XL/CommonFinal.lean:12-20` close all nine classes using the proved Artin input. The cached theorem at `strike2_cached_interfaces.log:1-3` alone would be insufficient.
- **T4 · Bedrock certificate.** [CI job 156111536924](https://github.com/Foundation-0/math0/actions/runs/50593236401/job/156111536924) built the original closure and wrapper. `H/Check.lean:8-19` accepts E and ellipticity alone, then checks the transitive axioms. The certificate establishes sufficiency at these pins. Extending it to weak BSD or declaring 1,405 a lower bound would be false bedrock.

## Wall 2 · Could EXACT_MATCH hide a different L-function?

**Why is identical notation insufficient?** A custom series, omitted bad primes, a vacuous curve domain or a default value of a divergent sum could each undermine the intended claim. The vacuity test starts at the trust boundary, which is the elaborated target together with the definitions of its constants.

- **T1 · Prototype versus tooling.** Unfold `F/HasseWeil.lean:62-63,110-112`. The result binds one function before both universal quantifiers, precisely as in `H/HasseWeilRat.lean:71-72`. The explicit function type is inferred upstream. The upstream `sorry` supplies no proof here. The separate weak BSD bridge job checks a different statement.
- **T2 · Coordinate change.** On 4.33.1 the extracted proposition passes Lean's definitional equality check against the actual upstream declaration type. On 4.34.1 the reconstructed upstream predicate reduces to the extracted target by reflexivity (`audit_hw_t3_fidelity.py:124-170`). Each signature uses 23 Mathlib and 11 Init constants. Changing the complex normed-space instance path leaves the comparison intact. This is a within-environment test at each pin. A second coordinate check transports each completion to ℚₚ and its residue cardinality to p (`H/HasseWeilRat.lean:53-67`).
- **T3 · Inversion and cancellation.** Multiply the reciprocal series by its local polynomial. At degree one the trace cancels, and higher terms cancel by the recurrence (`B/BSD/AtlasEuler.lean:15-28`). Flip a split factor to nonsplit at 5 and the linear coefficient changes from 1 to −1. Dropping it gives 0. Thus agreement away from bad primes cannot certify this bridge. The exact controls in `strike2_r4_IB.log:158-162` exercise both signs, additive reduction and good reduction at 2 and 3.
- **T4 · Bedrock certificate.** `E/Weierstrass.lean:366-372` gives the nonsingularity condition. `E/LFunction.lean:43-58,79-85` builds the actual point-count product. `R/XL/Classic/Song.lean:22-45` proves summability throughout the required half-plane. The unit coefficient and tail estimate in the audit give |L(4)| ≥ 1/3. A constant-zero witness fails. The threshold 3/2 is a real-part bound, unrelated to the conductor.

## Recursive self-peel

**Q1 · What is universal here?** The transferable step is equality of arithmetic functions from multiplicativity and every prime-power coefficient. That is the exact operator linking arithmetic and analysis. The modularity construction supplies its curve-specific input.

**Q2 · Where is the erasure boundary?** The continuation projection erases the ramp implication and the sign. It retains the entire function, the same curve and agreement on the full open half-plane. The higher-order claim about vanishing at 1 does not follow. Exact wild conductor exponents and a separate root-number formula also remain outside `R/XL/Classic/Stages.lean:31-38`.

**Q3 · What does the dual check catch?** Read the proof backward from the witness, then forward from the point counts. They meet at `atlas_tune`. Inverting the direction again exposes the obstruction to a cross-domain transfer to another number field. The rational prime reindexing and residue cardinality calculation would need replacements for several places above one prime.

| Possible next theorem | Stage-1 kill gate |
|---|---|
| Export the joint summability and reflection theorem for the original PR curve | Reject if it needs an external modularity premise or different witnesses for agreement and reflection. |
| Reuse the coefficient lemma for another number field | Reject a simple prime bijection if two distinct places lie over one split prime. Require the product over those places. |
| Infer the arithmetic conductor from the stated level conditions | Reject that inference if additive exponents 2 and 3 both satisfy the local constraints. Both do when the bad trace is zero. |

The last test rules out deriving exact additive exponents from those clauses alone. The first two are proposed tests. No claim of a new exported theorem or of a complete weak BSD build follows.
