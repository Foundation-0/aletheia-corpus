# SOP-27 Why-Peel x SOP-25 sieve: LPI-276 erdosproblems.ai 7 solves
Source: ERDOS_AI_FULL_REPORT.md (read in full). Date 2026-12-21. N0 public audit plus bounded exact checks only.

## SOP-19 interposition status
portal_ingest_interpose.py was already run at Turn-0 (receipt: turn0_interpose.json; report section 3). Not re-run.
Guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION. Pillar hits 3/7:
- Optimization/quantization (score 2: covering, asymptotic): LP weak duality transfers only if A,b,c supplied. OBSTRUCTION: quantization distortion needs a different A.
- Architecture/silicon (score 1: recurrence): exact convolution/DP for conditioned coefficient recurrences. OBSTRUCTION: no FWHT identity.
- Historical/foundational (recurrence): classical triangular sums and gcd reduction, no new theorem.
- Missed lexically (judged by hand): pure math (gcd meet, incidence LP, rational LDL^T, extension fibers = real matches), biology (needs real equitable partition), physical (Schur elimination only on explicit symmetric matrices), verification (certificate soundness theorem needed).
Top RAG by RRF: S236 2/17, gfq-codes 1/9, S27 4/37, S22c 4/45, S105 2/23. All are retrieval labels, not proofs.

## Finding A: #361 <-> #1017 regularity transfer
Claim: RegularPairRectangle.lean and CycleRemovalCleaning.lean in #361 reuse the #1017 integer-transfer library.
- Why1: why does it transfer? Both need fractional/density structure turned into exact integral structure.
- Why2: both are "partition a finite incidence structure exactly" (subset sums with collision pairs; edges into cliques), and regular pairs give discrepancy control plus cleanup of a small exceptional set.
- Why3: the common operator is: regularity partition + random allocation + removal of o(size) leftovers. It never touches the arithmetic or graph content.
- Bedrock candidate: "finite incidence structure with injective inclusion and uniform density has exact integral transfer up to o(size) cleanup".
- T1 prototype/bug split: PASS in part. The transfer is a real code reuse (Lean modules), not an analogy. But #361 needs an exact O(1) remainder, #1017 only o(n^2). Cleanup that is fine for #1017 would be a BUG for #361 unless certificates absorb it. The report says #361 uses finitely many certificates for that.
- T2 basis swap: the transfer is stated for graphs; for subset sums it needs the sum-set as a Cayley/additive structure. Holds for finite additive collision problems with the same injective pair structure. FAILS for arbitrary modular covers (single forbidden sum is a different predicate).
- T3 dual flip: #1017 has the LP dual (fractional charges). #361 has no dual, it has the complement involution bound. So the shared piece is the primal transfer, not duality. Do not call it one theorem.
- T4: verdict OPEN BOUNDARY. Not true bedrock. Certified part: code reuse. Open: a stated common lemma. #361 is only "claimed" on the portal (no independent replay receipt), so downstream use should wait for replay. Note #1017 receipt commit differs from fetched HEAD.

## Finding B: #1163 <-> #1162 subgroup-count bridge
Claim: #1163 vendors 1,114 #1162 modules; count, injection and Gaussian law become parity, prime factors and a finite law.
- Why1: why does the count give the order law? Subgroup = uniform binary subspace U plus orbit-block configuration, order = 2^(dim U+b+e) 3^s.
- Why2: why does that give a limit law? Conditioned independent Poisson block counts, with weights (1/2)^a/a! ... and parameter r cancelling under the degree constraint.
- Why3: why valid for actual subgroups? Almost all configurations inject, exceptions are negligible, so total variation transfers.
- Bedrock candidate: "negligible-exception injection from a product model of weighted blocks onto the true objects transfers any statistic of the model".
- T1: PASS. The count and the law are different theorems (distinct order bounds in #1163 are separate and need prime-range budgets). Not a bug split, a genuine layering.
- T2 basis swap: exact check of 36 coefficient equalities (R=1..18, both parities) agrees between profile enumeration and derivative recurrence. Representation swap holds.
- T3 flip: Dixon fixed-generator sampling is a different distribution, so the law is tied to uniform subgroup sampling. Not invariant under the flip.
- T4: PARTIAL certificate. Corpus accepted both. Open: sharp constant in log|D_n| ~ sqrt(n/log n) (upper 125, lower (log 2)^2/4), and no rate in #1162 (Sarid claims exponential relative error, unformalized). Boundary stays OPEN.
- Cross-pillar link to #1160: Sarid 6.2 cocycle bound is a torsor-under-Z^1 count. #1160 chief-extension counts are the same type. Report says no direct transfer between labelled counts and unlabelled g(n). Test only on finite modules.

## Finding C: #1160 unformalized computer-assisted gap
- Why1: why not closed? erdos_1160_of_written_proof (Solution.lean:237 via FinalAssembly.lean:235) takes four named hypotheses outside the 41 Comparator targets: PointwiseSixteenToEighteen, PointwiseNineteenToThirtyTwo, MiddleBounds (33..330), OddPartBounds 331.
- Why2: why are those hard? They need real group-count domination for 147 residual orders (19..32), chief-factor/extension fiber bounds, and presentation estimates (Li-Qiao v3, unrefereed). Python/C++ logs prove nothing about actual counts unless a Lean theorem links the table to g.
- Why3: also two conditional facts (nonabelian simple groups two-generated; at most 15 simple groups per order). AxiomMath CFSGCorollary already states the first unconditionally but needs Lean 4.36.0 and ~270 GiB, repo is on 4.35.0.
- Bedrock candidate: "table entries are valid upper bounds on g" as a Lean inclusion/completeness theorem.
- T1: the scalar part J(m)-U(m)>5 is real: derivative of (J-U)/m^2 is positive for m>0, so the endpoint check at 331 suffices. The group-theoretic part is NOT a scalar. Split is clean.
- T2: swapping from order valuations to module action fails: extension classes depend on actual cocycles, not valuations.
- T3: no dual route; it is an upper-bound counting problem.
- T4: OPEN BOUNDARY, not bedrock. Kill gate: reject any table without inclusion/completeness theorem. Immediate doable subgoal: scalar cutoff in Lean, then smallOddPartOrders (46080, 64512, 92160, 129024, 184320, 196608, 258048). Full closure is a major formalization project, not near.

## Sieve outcome
No finding survives T4 as true bedrock. A: reuse real, common lemma open. B: law transfer real, constants open. C: open. Operators exact elsewhere: gcd valuation meet (#535, 3,240 pair check), incidence LP weak duality (#1017, 784 clique inequalities), rational LDL^T (#1132/#1131, 210 cases).
Prior-art collision: #1131 (Plasma erdos-1131, Howe/Huffman/Kohlmeyer/Kruer), #274 open PR #75, #1160 competing claims (Guillabert-Camelo, Meng, Heugh).
