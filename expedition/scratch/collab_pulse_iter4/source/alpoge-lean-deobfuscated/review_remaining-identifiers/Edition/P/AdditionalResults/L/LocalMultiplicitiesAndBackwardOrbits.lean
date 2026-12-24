/- Reading edition
Establishes multiplicativity and bounds for local multiplicities, transports valuation
centers along iterates and proves conjugacy and shift properties of generic backward
orbits.
-/

import P.AdditionalResults.C.CompatibleLiftDescent
import P.AdditionalResults.P.PeriodicIdealsAndDegreeGrowth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : PolarizedDynamicalSystem k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem local_multiplicity_spec (hS : S.ShiftChainCondition) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.minLocalExponent l D) ∧ 0 < S.minLocalExponent l D ∧
    S.minLocalExponent l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.minLocalExponent l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.exists_unique_bounded_local_degree hS l h h'
  have : S.minLocalExponent l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem iterate_push_prime_and_divisor_iff (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.IsPrimeDivisor (S.push^[l] D) ↔ S.IsPrimeDivisor D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.push_isPrime ih.1 ih.2.1).trans ih.2.2⟩
theorem local_multiplicity_add_and_zero (hS : S.ShiftChainCondition) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.minLocalExponent (a + b) D = S.minLocalExponent a D * S.minLocalExponent b (S.push^[a] D) ∧ S.minLocalExponent 0 D = 1 := by
  have hp := iterate_push_prime_and_divisor_iff h h' a
  refine ⟨(local_multiplicity_spec hS _ h h').2.2.2 _ (S.loc_mono hS (local_multiplicity_spec hS a h h').1 (local_multiplicity_spec hS b hp.1 hp.2.1).1), ?_⟩
  have := local_multiplicity_spec hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem aeval_mem {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  mem_of_is_integral_adjoin_range hO ht (is_integral_adjoin_aeval t P)
omit [IsAlgClosed k] in
theorem center_iterate_push (h : IsValuationCenter O x D) (l : ℕ) : IsValuationCenter O (S.map_mem2^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => aeval_mem ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem iterate_backward_orbit_eq_sub (h : S.isGenericBackwardOrbit y) (b : ℤ) (l : ℕ) : S.map_mem2^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem eventually_iterate_eq_of_admissible (h : S.IsAdmissibleZeta y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.map_mem2^[l] (y' b) = S.map_mem2^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [iterate_backward_orbit_eq_sub h.hShift10, iterate_backward_orbit_eq_sub h.targetCondition, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← iterate_backward_orbit_eq_sub h.hShift10,
    ← iterate_backward_orbit_eq_sub h.targetCondition, ha]
theorem is_integral_iff_of_iterate_eq (h : S.On2 x) (h' : S.On2 x') {l l' : ℕ} (he : S.map_mem2^[l] x = S.map_mem2^[l'] x') (a : Ω) :
    IsIntegral (hFlatRep k x) a ↔ IsIntegral (hFlatRep k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.On2 x → (IsIntegral (hFlatRep k x) a ↔ IsIntegral (hFlatRep k (S.map_mem2^[l] x)) a) := fun x l h =>
    ⟨is_integral_adjoin_trans (coord_is_integral_over_iterate_step h l),
      is_integral_adjoin_trans fun j => isIntegral_algebraMap (x := (⟨_, iterate_coord_mem_adjoin x l j⟩ : hFlatRep k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem eventually_eval_at_single_orbit_point (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.isGenericBackwardOrbit w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.map_mem2^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, iterate_backward_orbit_eq_sub hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem generic_backward_orbits_conjugate [IsAlgClosed Ω] (hAnnihilating : S.IsAlgebraicallyClosedUnderAction Ω) (h : S.isGenericBackwardOrbit y) (h' : S.isGenericBackwardOrbit y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.isGenericBackwardOrbit w → Algebra.IsAlgebraic (coordinateField2 k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    is_algebraic_of_le_intermediate_field (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (hAnnihilating _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := exists_alg_equiv_of_defect_ideal_eq (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (eventually_eval_at_single_orbit_point (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [defectIdeal, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem vanishing_ideal_comp_alg_hom {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : defectIdeal k (f ∘ w) = defectIdeal k w := by
  ext P
  simp only [defectIdeal, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem vanishing_ideal_comp_aut {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : defectIdeal k (τ ∘ w) = defectIdeal k w := vanishing_ideal_comp_alg_hom (τ : Ω →ₐ[k] Ω) w
theorem generic_backward_orbit_aut_shift (h : S.isGenericBackwardOrbit y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.isGenericBackwardOrbit fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (vanishing_ideal_comp_aut τ _).trans (h.1 _), fun b => ?_⟩
  show S.map_mem2^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [iterate_map_comp_alg_equiv, iterate_backward_orbit_eq_sub h]
  congr 2; push_cast; ring
theorem admissible_pair_aut_shift (hS : S.ShiftChainCondition) (h : S.IsAdmissibleZeta y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.IsAdmissibleZeta (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  PolarizedDynamicalSystem.IsAdmissibleZeta.map_algHom2 S hS h (generic_backward_orbit_aut_shift h.hShift10 τ c) (generic_backward_orbit_aut_shift h.targetCondition τ c) c fun b => by
    rw [← Sum.comp_elim, vanishing_ideal_comp_aut]
omit [IsAlgClosed k] in
theorem admissible_pair_refl (h : S.isGenericBackwardOrbit y) : S.IsAdmissibleZeta y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem exists_aut_of_center_le [IsAlgClosed Ω] (hAnnihilating : S.IsAlgebraicallyClosedUnderAction Ω) (h : S.GeneralPosition2 x) (h' : S.GeneralPosition2 x') (hc : IsValuationCenter V x D) (hc' : IsValuationCenter O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ ImportedBelow k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := exists_alg_equiv_of_defect_ideal_eq (k := k) (h.trans h'.symm) (hAnnihilating _ h) (hAnnihilating _ h')
  rw [← hτ] at hc'
  have h0 := (center_comap_aut_iff τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := hRelation3 (V := V) (O := O.comap (τ : Ω →+* Ω)) (hFlatRep k x) (is_integrally_closed_of_generic h) (algebraic_over_coordinate_algebra (hAnnihilating _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_adjoin_range_iff_exists_aeval.1 ha; exact aeval_mem hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := mem_adjoin_range_iff_exists_aeval.1 ha; exact aeval_mem h0.1 h0.2.1 P)
    (fun a ha hWitness => by obtain ⟨P, rfl⟩ := mem_adjoin_range_iff_exists_aeval.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 hWitness)))
  refine ⟨τ * ρ, ?_, fun a ha hWitness => (comap_valuation_lt_one_iff11 _ _ _).2 ((comap_valuation_lt_one_iff11 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha hWitness))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem exists_place_liesOver [IsAlgClosed Ω] (hAnnihilating : S.IsAlgebraicallyClosedUnderAction Ω) (h : S.GeneralPosition2 x) (hc : IsValuationCenter O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, IsValuationCenter V x D ∧ ImportedBelow k x V O := by
  obtain ⟨V, hV⟩ := exists_valuation_subring_centered x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := exists_aut_of_center_le hAnnihilating h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (center_comap_aut_iff τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha hWitness => ?_⟩
  have := (comap_valuation_lt_one_iff11 _ _ _).1 (h2 _ (is_integral_of_aut_fixing_generators h3 ha) ((comap_valuation_lt_one_iff11 _ _ _).1 hWitness))
  simpa using this
theorem has_bounded_annihilator_of_is_algebraic (h : S.GeneralPosition2 x) (ha : Algebra.IsAlgebraic (S.kerFixedField x) Ω) : S.IsAlgebraicallyClosedUnderAction Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.kerFixedField x) (A := Ω)
  have e2 := trdeg_add_eq k (S.kerFixedField x') (A := Ω)
  have hTrdeg : Algebra.trdeg k (S.kerFixedField x) = S.n := (S.generalPosition_iff (on_of_generic h)).1 h
  have hTrdegPrime : Algebra.trdeg k (S.kerFixedField x') = S.n := (S.generalPosition_iff (on_of_generic h')).1 h'
  rw [trdeg_eq_zero (A := Ω), hTrdeg] at e1
  rw [hTrdegPrime, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem iterate_push_defining_ideal (S : PolarizedDynamicalSystem k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_restricted_action
  have := vanishing_ideal_iterate_step w l
  rw [(generic_iterate_step_iff (on_of_generic hw) l).2 hw, hw] at this
  exact this.symm
theorem finite_nonLocal_divisors (hS : S.ShiftChainCondition) : {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.exists_generic_fiber_control hS
  exact (S.finite_divisors_containing (g := bind₁ S.F Δ) fun h => h1 ((iterate_push_defining_ideal S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem local_fiber_mono {l l' : ℕ} (h : l ≤ l') : S.localIterateFiber O l x ⊆ S.localIterateFiber O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem local_degree_lt_of_fiber_difference [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (h : S.GeneralPosition2 x) (hc : IsValuationCenter V x D) (hc' : IsValuationCenter O x D') (hb : ImportedBelow k x V O) {l : ℕ}
    (h₁ : x' ∈ S.localIterateFiber O l x) (h₂ : x' ∉ S.localIterateFiber V l x) : S.minLocalExponent l D < S.minLocalExponent l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (hFlatRep k w) (w i) := fun w i => by simpa using is_integral_adjoin_aeval (k := k) w (X i)
  rw [← (local_multiplicity_spec hS l (is_prime_and_ker_le_of_centered hc).1 ((on_of_generic h).trans (is_prime_and_ker_le_of_centered hc).2)).1 Ω x V h hc,
    ← (local_multiplicity_spec hS l (is_prime_and_ker_le_of_centered hc').1 ((on_of_generic h).trans (is_prime_and_ker_le_of_centered hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.finite_iterate_fiber2 l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((is_integral_iff_of_iterate_eq hw.1 (on_of_generic h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem coordinate_field_comp_aut (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.kerFixedField (τ ∘ x) = (S.kerFixedField x).map (τ : Ω →ₐ[k] Ω) := by
  rw [PolarizedDynamicalSystem.kerFixedField, PolarizedDynamicalSystem.kerFixedField, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem inertia_fixed_comp_aut (τ : Ω ≃ₐ[k] Ω) (h : S.HasDivisorialValueCoverage x x' D) : S.HasDivisorialValueCoverage (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [coordinate_field_comp_aut] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((center_comap_aut_iff τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((comap_valuation_le_iff16 _ _ _ _).1 e.le) ((comap_valuation_le_iff16 _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem grid_boundary_of_iterate_push {C : Set (Ideal S.R)} {i : ℕ} (h : S.GridBoundary C (S.push^[i] D)) : S.GridBoundary C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end BoundContext.TranscDegree
