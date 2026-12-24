/- Reading edition
Gives formulas for positive and negative parts of divisors, counts poles of an element by
field degree, produces elements with many distinct residues, and clears denominators
between integral closures.
-/

import P.Arithmetic.C.ChartMembershipByTracePairings

noncomputable section
namespace ArithmeticCore.Pipeline.DiscriminantBasis
open coordinateData.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem posPart_apply {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem negPart_apply {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem exists_regular_function_with_residues (h : HypImportedCharts) {t : L} (ht : Transcendental K t) (S : Finset (Place2 K L)) (a : Place2 K L → K) :
    ∃ y : L, ∀ P : Place2 K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := finite_dimensional_over_parameter ht
  have hj := (h.hCombination4 K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * genus2 K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (principalDivisorOfFunction K t)⁻.degree := by
    rw [degree_pole_divisor_eq_finrank ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, point2 R : Divisor3 K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (principalDivisorOfFunction K t)⁻) (n • (principalDivisorOfFunction K t)⁻ - ∑ R ∈ S, point2 R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * genus2 K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (valuation_constant_le_one P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, negPart_apply]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (principalDivisorOfFunction K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, negPart_apply, principal_divisor_apply, max_eq_right (neg_nonpos.2 ((P.order_nonneg_iff_valuation_le_one2 t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using mem_riemann_roch_iff_valuation_le.1 hx P, fun hConverse => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (principalDivisorOfFunction K t)⁻ - ∑ R ∈ S, point2 R : Divisor3 K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left hConverse, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem pole_support_card_eq_finrank {t : L} (ht : Transcendental K t) (h1 : ∀ P : Place2 K L, |P.ord2 t| ≤ 1) :
    (principalDivisorOfFunction K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (principalDivisorOfFunction K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (principalDivisorOfFunction K t)⁺.support ↔ 0 < P.ord2 t := fun P => by
    rw [Finsupp.mem_support_iff, posPart_apply, principal_divisor_apply]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.order_pos_iff_valuation_lt_one t0)⟩
  have e := degree_zero_divisor_eq_finrank ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [posPart_apply, principal_divisor_apply]
    omega] at e
  simpa using e

theorem exists_many_distinct_residues (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → Place2 K L} (ν : MarkedReductionData W g Q) (hν : ν.HasSimpleMarkedFibersAndDivisor) :
    ∃ z ∈ hScaleBound10 W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), LiesOver3 W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have hcProp3 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have hbAux2 := hb.2.2.1
  have hbSq := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.residueGluingAndLifting K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hbAux2 V).1
  have hResidueTranscendental : ∀ V ∈ residualTranscendenceLocus W g, Transcendental (ResidueField W) (V.reduce2 g) := fun V hV => ((hbAux2 V).2.2.1 g).1 hV
  have hz := fun V hV => pole_support_card_eq_finrank (hResidueTranscendental V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, hMemZIff, hZc⟩ : ∃ Z : Finset (GoodReductionData L W), (∀ b, b ∈ Z ↔ b.1 ∈ residualTranscendenceLocus W g ∧ b.2.1 (b.1.reduce2 g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (principalDivisorOfFunction (ResidueField W) (V.reduce2 g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.reduce2 g) = 1 := by
    intro b hbMem37
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl hbMem37)
    have haMemW : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b hbMem37).1
    rw [b.1.reduce_sub5 hgV ((b.1.above a).2 haMemW), b.1.reduce_algebraMap3 ⟨a, haMemW⟩] at ho
    have hResidueANeZero : residue W ⟨a, haMemW⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.reduce2 g - algebraMap _ _ (residue W ⟨a, haMemW⟩) ≠ 0 := fun e => by simp [e, Place2.ord2] at ho
    have hlt := (b.2.order_pos_iff_valuation_lt_one n0).1 (by omega)
    have h1 := b.2.2.2 _ hResidueANeZero
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : GoodReductionData L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : GoodReductionData L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : ResidualTranscendentalValuation L W, ∃ y : V.residueField4, V ∈ residualTranscendenceLocus W g → ∀ P : Place2 (ResidueField W) V.residueField4, P.1 (V.reduce2 g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : GoodReductionData L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ residualTranscendenceLocus W g
    · obtain ⟨y, hy⟩ := exists_regular_function_with_residues h (hResidueTranscendental V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : GoodReductionData L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have hEvalZero : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b hbMem37
    have h1 := (hy b.1 (ν.on b hbMem37) b.2 (hN b hbMem37).le).2 (Finset.mem_union_right _ hbMem37)
    have h2 : c b = 0 := ite_eq_right fun hm => ((hMemZIff b).1 hm).2.ne (hN b hbMem37)
    exact (b.2.ev_eq_of_residue h1).trans h2
  obtain ⟨z, hzSpec, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((hbSq b).2 g).2.1.1 hgb).2).1)
    fun b hbMem37 b' hbOtherMem _ _ => by rw [hEvalZero b hbMem37, hEvalZero b' hbOtherMem]
  refine ⟨z, hzSpec, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, hbMemZ, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (hMemZIff b).1 hbMemZ
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((hcProp3 z).1 hzSpec).2 _ hV
    have hMapAMemV : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (hbSq b).1, ((hbSq b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((hbSq b).2 _).2.2.2 ⟨sub_mem hzV hMapAMemV, ?_⟩, ha⟩
    rw [b.1.reduce_sub5 hzV hMapAMemV, b.1.reduce_algebraMap3, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ hbMemZ)

theorem exists_pow_mul_mem (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ hScaleBound10 W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ hScaleBound10 W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have hcCore := hc.2.2.2.1
  have hcProp3 := hc.2.2.2.2.1
  obtain ⟨hzLeft, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace hzLeft := (hc'.2.2.2.1 z).1 hzLeft
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have hfNe : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place2 K L), ∀ P : Place2 K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(finite_valuation_ne_one3 hfNe).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : Place2 K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.ord2 z).toNat := ⟨_, rfl⟩
  refine ⟨n, (hcProp3 _).2 ⟨(hcCore _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact hzLeft P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.ord2 f := (P.order_pos_iff_valuation_lt_one hfNe).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.ord2 z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.ord2 z).toNat) (hS P hP1)
    rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 (pow_ne_zero _ hfNe) z0, ← zpow_natCast, P.order_zpow2]
    have h3 : ((-P.ord2 z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.ord2 z ≤ ((-P.ord2 z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end ArithmeticCore.Pipeline.DiscriminantBasis
