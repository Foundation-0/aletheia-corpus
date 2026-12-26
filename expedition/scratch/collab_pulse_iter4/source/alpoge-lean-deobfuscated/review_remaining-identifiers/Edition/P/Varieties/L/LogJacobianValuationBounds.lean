/- Reading edition
Bounds valuations of logarithmic Jacobian determinants under derivations, proves that only
finitely many places in a local chart fail cancellation, and assembles these estimates
into a reduction producing an étale atlas.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

namespace ProjectiveVarieties2.K.LogJacobianValuation
open Matrix IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem rescaleUnit (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hBNe12, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hBPrimeNe, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero hBNe12 hBPrimeNe, div_add_div _ _ hBNe12 hBPrimeNe⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, hBNe12, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hBNe12, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hBPrimeNe, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero hBNe12 hBPrimeNe, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure MonomialCertificate (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  good_and_contains : ∀ O ∈ 𝓛, IsDiscreteValuationRingOver k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  mem_of_mem_all : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem MonomialCertificate.finite_places_not_cancelling {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : MonomialCertificate A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ PreservesValuationRingOn δ O univ}.Finite := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s fun x => δ x
  have c0 : ((c : A) : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c.2 (Subtype.ext h0)
  have h1 : ∀ a ∈ A, (((c : A) : E) • δ) a ∈ A := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (s : Set E) := hs.symm ▸ ha
    clear ha
    induction ha' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hc x hx
      have e : (((c : A) : E) • δ) x = (b : E) := hb.symm
      rw [e]; exact b.2
    | algebraMap r => rw [Derivation.map_algebraMap]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y hMax2 my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ hMax2) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem valuation_jacobian_det_le_one (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (map_log_jacobian_det D u) ≤ 1 :=
  jacobian_val_le_of_perm_bound u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem jacobian_valuation_le_of_row_bound (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (map_log_jacobian_det D u) ≤ γ :=
  jacobian_val_le_of_perm_bound u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem tangent2 [CharZero k] (O : ValuationSubring E) (hO : IsDiscreteValuationRingOver k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := charZero_of_algebra k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have heMem : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have hxMem : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, heMem⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have hBNe12 : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hBLe14 := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 hBLe14
  have h7 : (⟨x, hxMem⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, hxMem⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have hxEq : x = (p : E) * c := congrArg Subtype.val hc
  have hDeltaX : δ x = p * (δ c + c * r) := by rw [hxEq, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [hDeltaX, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 hBLe14)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem jacobian_det_chain_rule2 (F : TranscendenceBasisWithDualDerivations z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : map_log_jacobian_det D' u = map_log_jacobian_det D' z * map_log_jacobian_det D u := by
  have := F.sector_and_auxiliary_inputs
  exact jacobian_comp_eq_mul F.dual (AlgHom.id k E) D' u

theorem mul_jacobian_pow_mem (F : TranscendenceBasisWithDualDerivations z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : HasLogJacobianValuationBound D O M g 1) : g * map_log_jacobian_det D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := valuation_jacobian_det_le_one D' O u fun a b => h a _ (hu b)
  rw [jacobian_det_chain_rule2 F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem mul_jacobian_pow_mem_of_valuation_le (F : TranscendenceBasisWithDualDerivations z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (hPiNe11 : π ≠ 0)
    (hPiLeOne : O.valuation π ≤ 1) (h : O.valuation (map_log_jacobian_det D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (map_log_jacobian_det D u) ^ M) : g * map_log_jacobian_det D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 hPiNe11) M
  rw [jacobian_det_chain_rule2 F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (map_log_jacobian_det D' z) ^ M * O.valuation π ^ M
      = O.valuation (map_log_jacobian_det D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (map_log_jacobian_det D' z) ^ M * O.valuation (map_log_jacobian_det D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hPiLeOne hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem filteredWindow (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (F : TranscendenceBasisWithDualDerivations z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : MonomialCertificate A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (hJacNe3 : map_log_jacobian_det D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.mem_of_mem_all q (fun O' h' => ?_) O hO
  rcases hJacobianOrBasis k E F.fg (Fin n) z D F O' (c.good_and_contains O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := mul_jacobian_pow_mem F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / map_log_jacobian_det D' z))
    rwa [pow_one, div_mul_cancel₀ _ hJacNe3] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem bounded_succ_of_bounded_one {O : ValuationSubring E} (h : ∀ a, HasLogJacobianValuationBound D O 1 a 1) (M : ℕ) (g : E) : HasLogJacobianValuationBound D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem exists_finite_form_specialization (o : ImportedAssumptions) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, MonomialCertificate A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : TranscendenceBasisWithDualDerivations z D) (hMu6 : IsAdmissibleRamification k y μ) : ∃ 𝒜, IsAdmissibleValuationSet D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, hFirstFamily⟩ := o.chartChoice k E (range y) (finite_range y) hMu6.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, hSecondFamily⟩ := o.baseData3 k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := hFirstFamily ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have hAFrac : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    rescaleUnit (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) hMu6.1
  have hBFrac : ∀ ν, IsFractionRing (B ν) E := fun ν => rescaleUnit (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 hMu6.1
  choose placesA hPlacesA using fun ν => ex (A ν) (hA ν).1 (hAFrac ν)
  choose placesB hPlacesB using fun ν => ex (B ν) (hB ν).1 (hBFrac ν)
  have hFiniteTransfer : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ placesA ν | p O}.Finite) → (∀ ν, {O ∈ placesB ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i)) ∧
        ((∃ ν, O ∈ placesA ν) ∨ (∃ ν, O ∈ placesB ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union hMu6.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), MonomialCertificate A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, PreservesValuationRingOn (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.finite_places_not_cancelling fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => hFiniteTransfer _ (fun ν => (hPlacesA ν).fin f) fun ν => (hPlacesB ν).fin f,
    hFiniteTransfer _ (fun ν => kf _ _ (hPlacesA ν) (hA ν).1 (hAFrac ν)) fun ν => kf _ _ (hPlacesB ν) (hB ν).1 (hBFrac ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [hMu6.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have hUniformizerBound : ∀ O, IsDiscreteValuationRingOver k O → ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := hSecondFamily O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * map_log_jacobian_det (D₂ ν) (z₂ ν) := by
      rw [map_log_jacobian_det, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, jacobian_det_chain_rule2 F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (map_log_jacobian_det (D₂ ν) z * map_log_jacobian_det D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have hJacNe : map_log_jacobian_det (D₂ ν) z * map_log_jacobian_det D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * map_log_jacobian_det (D₂ ν) z ^ M ∈ O := by
      refine filteredWindow o.valuation_div_eq_one_iff F (hPlacesB ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul hJacNe) _ (fun O' h' u i h1 h2 => ?_) O sub
      have hKeep := fun b => (hPlacesB ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨good_and_contains, hDimSpec⟩ := (hPlacesB ν).good_and_contains O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact mul_jacobian_pow_mem F _ O' hKeep h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (hDimSpec _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (hDimSpec _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have hBLe14 := ((o.hOrderBound9 k E F.fg (Fin P) z D F O' good_and_contains).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at hBLe14
        have hStable16 := (o.dvr_of_transcendence_center k E F.fg (Fin P) O' u i h1).2.1
        exact mul_jacobian_pow_mem_of_valuation_le F _ O' u (u i) h2.1 h2.2.1.le (jacobian_valuation_le_of_row_bound _ O' u (fun a b => hKeep a _ (hStable16 b)) i _ fun a => h2.2.2 _
          (tangent2 O' good_and_contains _ (hKeep a) (e ν) (hB ν).2.2.1 h4 (hDimSpec _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) hBLe14
    rcases o.valuation_div_eq_one_iff k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact heightConductorBound_zero_iff.2 ((O.valuation_le_one_iff _).2 hq)
      · exact bounded_succ_of_bounded_one h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.left_supplement_of_base k E F.fg (Fin P) u h1.1
      obtain ⟨-, hStable16, -, -, h3, -⟩ := o.dvr_of_transcendence_center k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [jacobian_det_chain_rule2 F' D] at e2 hJacNe
      have hValPos : 0 < O.valuation (map_log_jacobian_det D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul hJacNe))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ hValPos] at h4
      refine ⟨u, hStable16, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (map_log_jacobian_det (D₂ ν) z) * O.valuation (map_log_jacobian_det D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (map_log_jacobian_det (D₂ ν) z) ^ M * O.valuation (map_log_jacobian_det D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (map_log_jacobian_det D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := hFirstFamily O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, hAMem, F', hz⟩ := hA ν
    have e1 : map_log_jacobian_det (D₁ ν) z * map_log_jacobian_det D (z₁ ν) = 1 := by
      rw [← jacobian_det_chain_rule2 F, map_log_jacobian_det, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * map_log_jacobian_det (D₁ ν) z ^ M ∈ O := by
      refine filteredWindow o.valuation_div_eq_one_iff F (hPlacesA ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((hPlacesA ν).good_and_contains O' h').2 _ (hAMem ⟨j, rfl⟩)] at h3
      exact mul_jacobian_pow_mem F _ O' (fun b => (hPlacesA ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * map_log_jacobian_det (D₁ ν) z ^ M * map_log_jacobian_det D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * map_log_jacobian_det (D₁ ν) z ^ M) * O.valuation (map_log_jacobian_det D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := hUniformizerBound O hO π hπ
      simpa [hμ] using this
    · rcases o.valuation_div_eq_one_iff k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using hUniformizerBound O hO π hπ
        · exact bounded_succ_of_bounded_one h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end ProjectiveVarieties2.K.LogJacobianValuation
