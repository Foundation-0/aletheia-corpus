# LPI-276 Summary: erdosproblems.ai 7 solves (Plasma AI, 2026-12-21)
Portal status: accepted #535, #1017, #1132, #1162, #1163. Only claimed: #361 (no independent replay receipt), #1160 (partial in Lean).
All 7 repos: github.com/plasma-ai/erdos-<N>, public, Apache-2.0, sole branch main, no open PRs. Vendored parts keep own licenses (CC BY 4.0, MIT).
Toolchain (Lean/Mathlib): #361 v4.36.0; #535, #1132, #1160, #1162, #1163 v4.35.0; #1017 v4.35.0-rc4. Standard axioms only.
Operators:
- #361 forbidden subset sums: complementary pairing, gcd-period density patterns, Kneser/Lev/Vosper, regularity cleanup, certificates.
- #535 equal pairwise gcds: valuation meet E(gcd)=E(a)^E(b), sunflower-free layers, disjoint-support products.
- #1017 clique partitions: incidence LP and dual, graphon compactness, interval certificates, fractional-to-integral regularity.
- #1132 nested nodes: sine rigidity, density insertion contradiction, Baire category.
- #1160 g(n)<=g(2^m): G to GxC2 injective, odd-part reduction, Higman bound, CFSG plus finite tables.
- #1162/#1163: weighted orbit blocks, conditioned Poisson, uniform subspace, Gaussian law, finite order law.
#1160 Lean gap: erdos_1160_of_written_proof (Solution.lean:237, FinalAssembly.lean:235) assumes 4 hypotheses: Pointwise16-18, Pointwise19-32, MiddleBounds 33-330, OddPartBounds 331+.
 Files: WrittenProofInputs.lean, Hypotheses.lean, Reduction.lean. Scripts: small_cases_check.py, mixed_finite.py, mixed_rank_generator.cpp, assets/pointwise_cutoff_331.py, blueprint/verify.sh (not run).
 Plus CFSG two-generator fact (AxiomMath port needs Lean 4.36.0, ~270 GiB) and unrefereed Li-Qiao v3.
 Can pure Opus 5.6 finish it? My judgment: not in one pass. The scalar cutoff and the 7 small odd-part orders are plausible; 147 residual orders and the presentation estimates are not. Untested claim.
Strike targets (all open, none solved; N0 proposals):
1. #1160 scalar cutoff plus smallOddPartOrders in Lean (bounded, verifier-locked).
2. #539 min distinct a/gcd(a,b): reuse #535 valuation encoding; must beat n^(1/2) to n^(2/3).
3. #1017 interval-certificate idea into exact Laplacian quotient test (Brouwer); uniform o(n^2) cannot give O(1) gap.
Collisions: Brouwer (shared certificate tooling only; K3 vs path counterexample blocks identity), Delsarte (same weak duality, but needs positivity), Conway-99 (orbit counts cannot give SRG existence), #1131 already attacked by Plasma (audit first), #274 has PR #75.
Logged: LPI-276 in frontier_portals.md and PI_INBOX.jsonl. Details: ERDOS_AI_FULL_REPORT.md, SOP27_WHY_PEEL_ERDOS_AI.md.
