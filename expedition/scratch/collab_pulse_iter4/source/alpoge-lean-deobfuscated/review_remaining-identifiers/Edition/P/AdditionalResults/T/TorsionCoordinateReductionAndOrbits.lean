/- Reading edition
Proves integrality and separation up to sign of normalized torsion coordinates and
constructs polynomial expressions for invariant functions and finite modular orbits.
-/

module
public import P.AdditionalResults.I.IntegralExpansionsOnLatticeFrames

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace LargeGaloisImages.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem natCast_ne_zero3 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem cyclotomic_mem_valuation_subring {z : ℂ} (h : z ∈ Modular2.cyclotomicIntegers N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine mem_of_pow_mem3 (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem inverses_mem_of_six_level_inv_mem (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := natCast_ne_zero3 (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem hom_torsion_x (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := natCast_ne_zero3 (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, mem_of_integral_shifted_expansion ((Modular2.torsionWeierstrassP_series_expansion N a ha).const_mul2 ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (inverses_mem_of_six_level_inv_mem h).1 h) (cyclotomic_mem_valuation_subring (Modular2.twelve_p_mul_coeff_mem N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [SixthRootPoint.x, Pi.mul_apply, pow_one, periodScale]; field_simp

theorem exists_finite_orbit_factor {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', inverseTorsionAction (N := N) g = inverseTorsionAction g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (inverseTorsionAction (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨inverseTorsionAction g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem coeff_prod_apply {ι : Type} (s : Finset ι) (F : ι → SixthRootPoint → ℂ) (P : SixthRootPoint) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem modular_orbit_value_mem (Φ : SL(2, ℤ) → SixthRootPoint → ℂ) (h : ∀ g g', inverseTorsionAction (N := N) g = inverseTorsionAction g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (act2 k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ integralQExpansionRing O N) {P : SixthRootPoint} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := exists_finite_orbit_factor Φ h (fun k F => F ∘ act2 k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (root_mem_of_monic2 (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := invariant_eq_integral_poly_in_j (Hom.mem_qExpansionRing (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [coeff_prod_apply, coeff_prod_apply]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← coeff_prod_apply s fun F => F, hH, j_eq_c4_cube, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem torsion_x_mem (h : (6 * N : ℂ)⁻¹ ∈ O) {P : SixthRootPoint} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := modular_orbit_value_mem (N := N) (fun g P => P.x N (inverseTorsionAction g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [x_modular_action, inverse_torsion_action_mul]) (fun g => Hom.mem_qExpansionRing (k := 1) ((hom_torsion_x h (inverse_torsion_action_ne_zero g ha)).pow 6)) c
  rw [inverse_torsion_action_one] at this
  exact mem_of_pow_mem3 (by norm_num) this
theorem torsion_x_sub_not_mem_nonunits (h : (6 * N : ℂ)⁻¹ ∈ O) {P : SixthRootPoint} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := Modular2.wp_difference_units_of_orbits modular_function_polynomial_in_j j_invariant_core_facts.1 N
  have := modular_orbit_value_mem (N := N) (fun g P => (P.x N (inverseTorsionAction g a) - P.x N (inverseTorsionAction g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [x_modular_action, x_modular_action, inverse_torsion_action_mul, inverse_torsion_action_mul]) (fun g => by
      obtain ⟨-, m, A, β, β', hScaledBound, -, hFourierExp⟩ := W _ _ (inverse_torsion_action_ne_zero g ha) (inverse_torsion_action_ne_zero g hb) ((inverse_torsion_action_injective g).ne h1)
        fun e => h2 (inverse_torsion_action_injective g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (constant_mem_expansion_ring (pow_mem (inverses_mem_of_six_level_inv_mem h).2.2 m)) (mem_of_integral_fourier_expansion hFourierExp fun n => cyclotomic_mem_valuation_subring (hScaledBound n).2) using 1
      funext P
      have := natCast_ne_zero3 (N := N)
      simp only [Pi.mul_apply, wpDifferenceRatio, SixthRootPoint.x, ← P.u_pow_six, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [inverse_torsion_action_one] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [SixthRootPoint.x, SixthRootPoint.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (frame_u_ne_zero P),
    mem_of_pow_mem3 (by norm_num) this⟩

theorem torsionIntegralDistinct_holds : TorsionIntegralDistinct := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨torsion_x_mem h c ha, fun b hb k => not_not.1 fun n => torsion_x_sub_not_mem_nonunits h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def NonzeroInvariants (P : SixthRootPoint) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def invariantSubring2 (θ : SixthRootPoint → ℂ) : Subring (SixthRootPoint → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = SixthRootPoint.c₄ ∨ F = SixthRootPoint.c₆ ∨ F = θ}
variable {θ : SixthRootPoint → ℂ}
theorem constant_mem_generated_ring {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ invariantSubring2 O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem c4_mem_generated_ring : SixthRootPoint.c₄ ∈ invariantSubring2 O θ := Subring.subset_closure (.inr (.inl rfl))
theorem c6_mem_generated_ring : SixthRootPoint.c₆ ∈ invariantSubring2 O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem theta_mem_generated_ring : θ ∈ invariantSubring2 O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem base_ring_le_generated_ring : invariantSubring2 O 0 ≤ invariantSubring2 O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [constant_mem_generated_ring h, c4_mem_generated_ring, c6_mem_generated_ring, zero_mem _])
theorem invariant_hom_eq_base_ring_element {k : ℕ} {F : SixthRootPoint → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (act2 g P) = F P) :
    ∃ R ∈ invariantSubring2 O 0, ∀ P, NonzeroInvariants P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := invariant_eq_integral_poly_in_j (Hom.mem_qExpansionRing (e ▸ (h.mul (hom_c4.pow (a + 1))).mul (hom_c6.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, c4_modular_action, c6_modular_action]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have hRootDvd : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : SixthRootPoint, modularJ P.τ = z := fun z =>
    let ⟨τ, h⟩ := j_invariant_core_facts.1.1 z; let ⟨P, e⟩ := exists_frame_over τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := hRootDvd H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((j_eq_c4_cube P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := hRootDvd H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((j_sub_1728_eq_c6_sq P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨SixthRootPoint.c₄ ^ a' * SixthRootPoint.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (SixthRootPoint.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem c4_mem_generated_ring _) (pow_mem c6_mem_generated_ring _))
      (sum_mem fun i _ => mul_mem (constant_mem_generated_ring (H.coeff i).2) (pow_mem (pow_mem c4_mem_generated_ring _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [j_sub_1728_eq_c6_sq, j_eq_c4_cube, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem orbit_polynomial_and_interpolation {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → SixthRootPoint → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (act2 k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → SixthRootPoint → ℂ), (∀ i, R i ∈ invariantSubring2 O 0) ∧ ∀ P, NonzeroInvariants P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → SixthRootPoint → ℂ, (∀ x ∈ s, r x ∈ integralQExpansionRing O N) → (∀ k x P, r x (act2 k P) = r (T k x) P) →
      ∃ S ∈ invariantSubring2 O (t x₀), ∀ P, NonzeroInvariants P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (SixthRootPoint → ℂ)[X], (∀ i, ∃ R ∈ invariantSubring2 O 0, ∀ P, NonzeroInvariants P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → SixthRootPoint → ℂ), (∀ i, R i ∈ invariantSubring2 O 0) ∧ ∀ P, NonzeroInvariants P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => invariant_hom_eq_base_ring_element (Hom.coeff t1 i) fun k P => by
      rw [coeff_prod_apply, coeff_prod_apply]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine invariant_hom_eq_base_ring_element (k := 0 + 1 * (s.card - 1 - i)) (Hom.sum2 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, coeff_prod_apply, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (base_ring_le_generated_ring (a i))
    (pow_mem (neg_mem theta_mem_generated_ring) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end LargeGaloisImages.A
