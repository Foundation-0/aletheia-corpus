# SUMMARY LPI-154 — Gestalt Peel of All 5 Breakthroughs (≤35 lines)

B1 (K=70 abc, AbcSharp70.lean): Q1 attractor = scale-invariance β·256A = log2/2 exactly (:176-180), p-independent;
  Q2 boundary :220 — prime cutoff only in `few` (:258), K=70 born in vanishing exponent 1034822493844992000000 < 2^70, NOT Gibbs;
  Q3 pistons moment_lower (:120, up) vs excess_le (:65, down), collision :255 surplus 3A−2 (70=2·35 excess, 256=2·128 pole).
  Law coupling: NO bypass (eqAClock built FROM meanDeficit, BrownianGram:228); YES det reading via gibbs_brownian_gram (UCR:569). Slot: 2nd-moment count → lsernau/abc-lean.
B2 (Erdős 977, Erdos977OrderClass.lean): Q1 attractor = AM–GM sqrt in class_bound (:59), τ(m) order classes;
  Q2 boundary :228→:351 — all order machinery abc-free, abc enters only as AbcAt/FullAbc (:344-347);
  Q3 pistons log_upper (:356) vs log_lower (:369), collision → full_mass_of_abc (:400), eq_G (:443).
  Law coupling: NO (no cone objects). Slot: Lucas/Lehmer U_n, elliptic divisibility, number-field non-Wieferich → Foundation-0/math0 + atlas-lean + formal-conjectures/ErdosProblems/977.lean.
B3 (ManyTermsUnlocks.lean): Q1 attractor = two-regime split k≥13 (abc) vs k∈{7,9..12} (surface), glued at max A B (:295);
  Q2 boundary = AbcManyTerms (:57), discharged at :223/:308; sparse_overlap (:20) unconditional;
  Q3 pistons: sum-product dichotomy + test-set cancel (:33-41); choose-2+ε exponent vs rad ≤ x₃⁴, gap 5k>64 (:126).
  **k=8 VERDICT: genuine geometric obstruction** — FourTerm.lean:17-19: proof needs lines to be the only genus-≤1 curves on the Fermat surface; its N=7 and N≥9 arguments do not cover N=8. Not accidental.
  Law coupling: NO. Slot: degree-8 genus-≤1 curve classification → lsernau/abc-lean (FourTerm) / math0.
B4 (BrownianGramDirichlet.lean): Q1 attractor = LDLᵀ fixed point G=L·diag(δ)·Lᵀ (:76), ΔL=I discrete FTC;
  Q2 boundary :189 — Gibbs enters only via meanDeficit/cdf; Q3 pistons cumulation L vs differentiation Δ.
  **DIRICHLET-BESSEL SIGN CHECK: raw CatZeroCone axioms OBSTRUCT** — inner_add_inner_le (Basic.lean:89) only superadditive,
  SMul ℝ≥0 only (no signed sums), ∔ non-associative, tripod ⟨eᵢ,eⱼ⟩=−1 (Basic.lean:74-78); positive-increment clocks unrealizable in curved cones; only W=1 (Cauchy–Schwarz, Basic.lean:339) survives.
  **HOLDS under HasFullNorm + nested profiles + y = s•info X Z (Uniform Z, FactorsThrough)**: increments cᵢ−cᵢ₋₁ ≥ ⟨dᵢ-pt,y⟩ ≥ 0
  (digitPoint_add Main.lean:52 + inner_add_inner_le + profileInner_nonneg Integral.lean:172); bound via signed_gram_energy (UCR:108),
  augmented_gram_psd (:151), information_bessel (:165) — energy ≤ entropy Z = ‖info‖² with cone-identity equality case.
  Remaining lemma `dirichlet_bessel`: ∑ᵢ⟨digitPoint(bᵢ−bᵢ₋₁)V, s•info⟩²/δᵢ ≤ s²·entropy Z; raw-c version open by defect ≥ 0. → fold into UniversalCurvatureRigidity.lean (lsernau/abc-lean).
B5 (GHZ SSA peel): Q1 attractor = log-GHZ ∘ homogeneous magnification ∘ sup over placements (GHZRate.lean:57) → netRate → (s−t)²/2 (Edge.lean:325);
  Q2 boundary GHZRate.lean:57 — Seed map_add_eq_mul (Functional.lean:134) never contradicted, reborn as ghzRateOn_add (RateAdditivity.lean:72);
  Q3 pistons submodular under ⊔/≤ (:37-38, fibre-refinement counting) vs exact Minkowski additivity under + (:72) — one valuation, both.
  Law-5: bare operators only (NonemptyCompacts Plane, ⊔, ≤, +); NO entropy bridge — kill gates A (correlated ρ_AB) / B (MMI) confirmed.
  Law coupling: NO. Slot: MMI on compact triples → Foundation-0/continuum; incentre-lattices KILLED pending realization.

ROUTING TABLE: B1→lsernau/abc-lean · B2→Foundation-0/math0 (+atlas-lean, +formal-conjectures) · B3→lsernau/abc-lean/math0 (k=8 curves)
· B4→lsernau/abc-lean (dirichlet_bessel into UniversalCurvatureRigidity.lean) · B5→Foundation-0/continuum (MMI); incentre-lattices killed.
UNIVERSAL-LAW VERDICT: only B4 couples (strongest); B1 reformulation-only; B2/B3/B5 independent branches under Law 5.
