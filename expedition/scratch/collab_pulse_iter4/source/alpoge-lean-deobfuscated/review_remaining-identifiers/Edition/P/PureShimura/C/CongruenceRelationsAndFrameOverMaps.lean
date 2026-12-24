/- Reading edition
Develops the congruence relation on ring maps modulo an ideal, matrix identities for
rational isogenies and translations, and transport of frame data along over maps between
level charts.
-/

import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over inSomeLocalChart)
open Transfer4 (queryKey)

abbrev EnvironmentProperty := ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → Prop
abbrev consistentBlockSum (P : EnvironmentProperty) : Prop := forAllLargePrimeData fun e _ => P e
theorem consistentBlockSum.conj2 {P Q : EnvironmentProperty} (a : consistentBlockSum P) (b : consistentBlockSum Q) : consistentBlockSum fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem consistentBlockSum.mono {P Q : EnvironmentProperty} (a : consistentBlockSum P) (h : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p), P e → Q e) : consistentBlockSum Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem consistent_prime_gt_three : consistentBlockSum fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem congMod_refl : AsympMonotone I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem congMod_symm (h : AsympMonotone I x y) : AsympMonotone I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem congMod_trans (h : AsympMonotone I x y) (k : AsympMonotone I y z) : AsympMonotone I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem congMod_comp (h : AsympMonotone I x y) (η : R' →+* R) : AsympMonotone I (x.comp η) (y.comp η) := fun f => h (η f)
theorem comp6 (h : AsympMonotone I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : AsympMonotone J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem span_le_comap_of_mem {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem span_natCast_le_comap2 {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  span_le_comap_of_mem β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ}
theorem hMax2 (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.hMemIff14 _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.hMemIff14 _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem abs_weight_dot_le_one (s : TaggedSlotIndex) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem lowerTriangular_iff (s : TaggedSlotIndex) {A : Type} [CommRing A] {g : SquareMatrix s.s.N A} : normProduct.isWeightTriangular g ↔ isWeightTriangular s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem injective11 (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem C_map_subtype (e : Loc p) (k : SquareMatrix e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem C_mul6 (e : Loc p) (g h : SquareMatrix e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem map_frobenius_subtype (e : Loc p) (k : SquareMatrix e.s.N e.W) : (k.map e.frobeniusOnValuationRing).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : SquareMatrix D.n ℚ} {y y' : Vec2 D.n ℝ} {γ : IntGL D.n}
theorem subFamily_refl2 {v : normProduct.Place2 p} {j} (h : inSomeLocalChart v 𝒞 y) : normProduct.SubFamily v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem subFamily_symm {v : normProduct.Place2 p} {j} (h : normProduct.SubFamily v 𝒞 M j y y') : normProduct.SubFamily v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem exists_rightInverse {s : normProduct.GradedPairingData} {E} (h : normProduct.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem mul_inv_eq_one2 (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α * ratMatrixToComplex α⁻¹ = 1 := by rw [← rat_cast_int_matrix_mulVec, admissible_mul_inv h, rat_cast_single_one]
theorem inv_mul_eq_one3 (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α⁻¹ * ratMatrixToComplex α = 1 := mul_eq_one_comm.1 (mul_inv_eq_one2 h)
theorem mul_right_cancel_of_hom {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : IsBoundedIsogeny D D d α) (k : E * ratMatrixToComplex α = E' * ratMatrixToComplex α) : E = E' := by
  simpa only [Matrix.mul_assoc, mul_inv_eq_one2 h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * ratMatrixToComplex α⁻¹) k
theorem translate_inv_translate (h : IsBoundedIsogeny D D d α) : translateWitt α⁻¹ (translateWitt α y) = y := by rw [← rational_action_mul, admissible_inv_mul h, rational_action_one]
theorem hom_degree_mul (h : IsBoundedIsogeny D D d α) (k : 0 < d') : IsBoundedIsogeny D D (d * d') α := mul_one α ▸ isogeny_trans h (admissible_one2 k)
theorem matrix_intertwines_adjoint (h : D.Hom D α) : ratMatrixToComplex α * D.complexAdjoint y = D.complexAdjoint (translateWitt α y) * ratMatrixToComplex α := by
  have k : ∀ v, ratMatrixToComplex α * ad D.L ℂ v = ad D.L ℂ (ratMatrixToComplex α *ᵥ v) * ratMatrixToComplex α := fun v => by
    have a : ∀ x : Vec2 D.n ℚ, ratMatrixToComplex (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.ad_sum, mulVec_smul, L.ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg ratMatrixToComplex (h.1 (Pi.single i 1))
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [Datum2.complexAdjoint, k]
  congr 2; ext i; simp [permutationTags, translateWitt, mulVec, dotProduct]
theorem lowerTriangular_of_frame_relation (s : TaggedSlotIndex) {E E'} {Γ : SquareMatrix s.s.N ℂ} {c : ℂ} (f : normProduct.Frame s.s y E) (f' : normProduct.Frame s.s (translateWitt α y) E') (h : D.Hom D α)
    (k : c • (E' * ratMatrixToComplex α) = Γ * E) : normProduct.isWeightTriangular Γ := by
  obtain ⟨S, hS⟩ := exists_rightInverse f
  obtain ⟨S', hS'⟩ := exists_rightInverse f'
  let Q : SquareMatrix s.s.N ℂ → SquareMatrix s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have hIntertwining : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : SquareMatrix m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, normProduct.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ permutationTags y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ permutationTags y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := exists_rightInverse f
    have z : ∀ X : SquareMatrix s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← hIntertwining E (-D.complexAdjoint y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [bracket2, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← hIntertwining E (D.complexAdjoint y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ permutationTags y)
  set J' := ad s.s.L ℂ (E' *ᵥ permutationTags (translateWitt α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (matrix_intertwines_adjoint h)
  have u : IsUnit (killingMatrix2 s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (killingMatrix2 s.s.L S).det = ((killingMatrix2 s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 s.s.L ℤ)).symm
    have := s.hH.1.killingMatrix2
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → killingMatrix2 s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.inducedMap _ _ _ (left_ne_zero_of_mul z); have := s.s.inducedMap _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, killingMatrix2 s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * killingMatrix2 s.s.L ℂ := fun x => by
    rw [hIntertwining _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.ad_transpose_killing, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : SquareMatrix s.s.N ℂ) b, killingMatrix2 s.s.L ℂ * X = Yᵀ * killingMatrix2 s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have expand_linked_factors : ∀ (X : SquareMatrix s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := expand_linked_factors _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← hIntertwining Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ permutationTags y)); rw [L.ad_neg, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := expand_linked_factors _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, hIntertwining Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : Environment D 𝒞 p} {a : GaussianRayAgreement e.w 𝒞 e.s L} {b : GaussianRayAgreement e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : EnvironmentMatrix e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : CoordinateFamily e}
theorem pos_of_coprime (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using h)
theorem height_of_coprime {j : ℕ} (h : IsBoundedIsogeny D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, densityProperty q 1 (auxWidth p α)) (u' : ∀ q, densityProperty q 1 (auxWidth p α⁻¹)) :
    IsBoundedIsogeny D D (p ^ j) α := by
  have k : ∀ α : SquareMatrix D.n ℚ, (∃ A, queryKey A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, densityProperty q 1 (auxWidth p α)) → ∃ A, queryKey A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => mem_all_valuation_iff_integral.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (pos_of_coprime c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine not_dvd_den_of_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (norm_natCast_le_one5 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 h
  exact absoluteHeight_iff.2 ⟨pow_pos fact_prime.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem mono41 {k} (h : k ∈ levelCongruenceSet D p L) (l : M ∣ L) : k ∈ levelCongruenceSet D p M :=
  ⟨h.1, congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 h.2.1 q).mono (norm_natCast_le_of_dvd q l), h.2.2⟩
theorem congruence_image_mem_levelSet (h : γ ∈ D.level2 M) : auxWidth p (castMap2 γ) ∈ levelCongruenceSet D p M :=
  ⟨mem_gen_of_admissible (height_of_mem_congruence h), congruent_one_of_mem_congruence h fact_prime, congruent_one_zero_iff.2 fun _ => by rw [padic_inv_eq_of_admissible (height_of_mem_congruence h), castGL_inv]; exact entry_bound_one_castInt _⟩
theorem hgIntegrable (h : a.On2 x y E) : inSomeLocalChart e.w 𝒞 y := (a.fr _ _ _ h).1
theorem family_mem (h : a.On2 x y E) : y ∈ D.X := (hgIntegrable h).elim fun _ c => c.1
theorem mul_right_cancel3 (h : a.On2 x y E) {A B : SquareMatrix e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := exists_rightInverse (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : EnvironmentMatrix e => M * S) k
theorem chart_iff_exists_congruence (h : a.On2 x y E) : a.On2 x y' E' ↔ ∃ γ ∈ D.level2 L, y' = translateWitt (castMap2 γ) y ∧ E' * ratMatrixToComplex (castMap2 γ) = E := by
  simp only [mulVec_castInt_eq, complexCast_castInt]; exact (a.fr _ _ _ h).2.2 y' E'
theorem on_translate (u : γ ∈ D.level2 L) (h : a.On2 x (translateWitt (castMap2 γ) y) E) : a.On2 x y (E * ratMatrixToComplex (castMap2 γ)) := (chart_iff_exists_congruence h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← castGL_inv, translate_inv_translate (height_of_mem_congruence u)], by rw [← castGL_inv, Matrix.mul_assoc, mul_inv_eq_one2 (height_of_mem_congruence u), Matrix.mul_one]⟩
theorem valuation_lt_one_iff_congMod : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ AsympMonotone (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem additional_joint_input_proof (h : a.On2 x y E) (s : normProduct.SubFamily e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.On2 x' y' E') ∧ AsympMonotone (maximalIdeal _) x' x := by
  simpa only [valuation_lt_one_iff_congMod] using (a.additional_joint_input_proof _ _ _ h y').1 s
theorem target_matches (h : a.On2 x y E) (h' : a.On2 x' y E') (m : AsympMonotone (maximalIdeal _) x x') : x = x' :=
  (additional_joint_input_proof h' (subFamily_refl2 (hgIntegrable h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, congMod_refl⟩
theorem subFamily_of_residue (h : a.On2 x y E) (h' : a.On2 x' y' E') (m : AsympMonotone (maximalIdeal _) x x') : normProduct.SubFamily e.w 𝒞 L 0 y y' :=
  (a.additional_joint_input_proof _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, valuation_lt_one_iff_congMod.2 (congMod_symm m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => target_matches t h' (congMod_trans (valuation_lt_one_iff_congMod.1 u) m)⟩
theorem exists_lift_over {b : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : IsBoundedIsogeny D D d α) (m : y ∈ D.X) (o : b.On2 z (translateWitt α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.On2 x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.approxData.exists_lift_over M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem sum_smul_eq (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem over_refl : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : SquareMatrix e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, sum_smul_eq, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (rational_action_one y).symm ▸ h, by
    rw [rat_cast_single_one, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem over_automorphism (o : Over a b η g α) : isLatticeAutomorphism e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem over_lowerTriangular (o : Over a b η g α) : isWeightTriangular e.H e.μ g.1 := (lowerTriangular_iff e.toTaggedSlotIndex).1 o.2.1
theorem over_derivation_compat (o : Over a b η g α) (φ φ' i) : isGaugeCompatible e.H (e.selectCoordinateBlock a φ) (e.selectCoordinateBlock b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← sum_smul_eq (a := a) i] at this
theorem map_mul_inv_eq_one2 {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem map_inv_mul_eq_one {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (map_mul_inv_eq_one2 x)
def modularAction (α : SquareMatrix D.n ℚ) (P : CoordinateFamily e) : CoordinateFamily e := ⟨translateWitt α P.y, auxWidth p α * P.a, P.E * ratMatrixToComplex α⁻¹⟩
theorem action_frame_mul (h : IsBoundedIsogeny D D d α) : (modularAction α P).E * ratMatrixToComplex α = P.E := by rw [modularAction, Matrix.mul_assoc, inv_mul_eq_one3 h, Matrix.mul_one]
theorem eq_modularAction2 (h : IsBoundedIsogeny D D d α) (c : d.Coprime p) : Eq P (modularAction α P) := ⟨d, c, α, h, rfl, rfl, action_frame_mul h⟩
theorem eq_of_congruence_translate (u : γ ∈ D.level2 M) (h : Q.y = translateWitt (castMap2 γ) P.y ∧ Q.a = auxWidth p (castMap2 γ) * P.a ∧ Q.E * ratMatrixToComplex (castMap2 γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, height_of_mem_congruence u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, absoluteHeight_self, (rational_action_one _).symm, by rw [adelic_map_one, one_mul], by rw [rat_cast_single_one, Matrix.mul_one]⟩
theorem symm12 (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, admissible_inv k, by rw [h1, translate_inv_translate k],
  by rw [h2, ← mul_assoc, padic_inv_mul_of_admissible k, one_mul], by rw [← h3, Matrix.mul_assoc, mul_inv_eq_one2 k, Matrix.mul_one]⟩
theorem trans8 (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, hComp10⟩ := h'
  ⟨_, c'.mul_left c, _, isogeny_trans k' k, by rw [g1, h1, rational_action_mul], by rw [g2, h2, adelic_map_mul, mul_assoc], by
    rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, hComp10, h3]⟩
theorem act6 (h : Eq P Q) (θ) : Eq (P.rightMulA θ) (Q.rightMulA θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem survives3 (h : Eq P Q) (g) : Eq (P.survives g) (Q.survives g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem withinBounds_of_eq (h : Eq P Q) (o : P.withinBounds) : Q.withinBounds := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.rowSchedule d α _ k o.1, h2 ▸ gen_mul_mem (mem_gen_of_admissible k) o.2⟩
theorem of_eq4 {c z h} (t : Eq P Q) (u : FieldInequalityAt P c z h) : FieldInequalityAt Q c z h :=
  let ⟨u1, hLeMul3, T, hTail17, u4⟩ := u; ⟨u1, withinBounds_of_eq t hLeMul3, T, trans8 (symm12 t) hTail17, u4⟩
theorem of_eq5 {h b} (t : Eq P Q) (u : CombinedMaskIndex P h b) : CombinedMaskIndex Q h b := let ⟨u1, c, z, hLeMul3, hTail17⟩ := u; ⟨u1, c, z, of_eq4 t hLeMul3, hTail17⟩
variable (h3 : 3 < p)
include h3
theorem linear_combination_not_torsion (i : inSomeLocalChart e.w 𝒞 y) (u : γ ∈ D.level2 3) (f : y = translateWitt (castMap2 γ) y) : castMap2 γ = 1 := ratVecEmbed_injective ((eq_of_congruent_all_levels fact_prime h3 fun M l => congruent_one_of_mem_congruence
  (roundedWeight_le_scaled (dvd_mul_left M 3) (((e.exists_iterated_contraction.expTower M 0 l.2.2).1 y y (subFamily_refl2 i)).2 γ u (by
    rw [← mulVec_castInt_eq, ← f]; exact subFamily_refl2 i)).1) fact_prime).trans adelic_map_one.symm)
theorem frame_unique_of_three_dvd (l : 3 ∣ L) (h : a.On2 x y E) (h' : a.On2 x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (chart_iff_exists_congruence h).1 h'
  rw [linear_combination_not_torsion h3 (hgIntegrable h) (roundedWeight_le_scaled l u) t, rat_cast_single_one, Matrix.mul_one]
theorem on_over_transport (l : 3 ∣ L) (o : Over a b η g α) (h : a.On2 x y E) :
    ∃ E', b.On2 (x.comp η) (translateWitt α y) E' ∧ E' * ratMatrixToComplex α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, frame_unique_of_three_dvd h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem on_over_trivial (l : 3 ∣ L) (o : Over a b η g 1) (h : a.On2 x y E) : b.On2 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := on_over_transport h3 l o h
  rwa [← u, rat_cast_single_one, Matrix.mul_one, ← rational_action_one y]
theorem exists_congruence_of_eq (h : Eq P Q) (u : P.a ∈ levelCongruenceSet D p 3) (v : Q.a ∈ levelCongruenceSet D p 3) :
    ∃ γ ∈ D.level2 3, Q.y = translateWitt (castMap2 γ) P.y ∧ Q.a = auxWidth p (castMap2 γ) * P.a ∧ Q.E * ratMatrixToComplex (castMap2 γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := exists_congruence_of_height k c three_pos (finiteness_branch_of_auxiliary_results h3) (by
    have := levelSet_mul_mem v (levelSet_inv_mem h3 u); rwa [t.2.1, mul_assoc, gen_mul_inv h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem frame_of_height_bound {c z h} (t : FieldInequalityAt P c z h) (u : P.a ∈ levelCongruenceSet D p 3) : ∃ E, c.On2 z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := exists_congruence_of_eq h3 t u v
  exact ⟨_, on_translate m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem congr_iff_mem_levelSet {k k'} (h : k ∈ levelCongruenceSet D p 3) (h' : k' ∈ levelCongruenceSet D p 3) : congruentModAwayFromP M k k' ↔ k'⁻¹ * k ∈ levelCongruenceSet D p M :=
  have i := levelSet_inv_mem h3 h'
  ⟨fun t => ⟨(levelSet_mul_mem i h).1, congruentMod_iff_entry_bounds.2 fun q => gen_inv_mul h3 h'.1 ▸ (entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 t q) (norm_nonneg _)
    (entry_bound_one_of_mem_levelSet i) (entry_bound_one_of_mem_levelSet h'), (levelSet_mul_mem i h).2.2⟩, fun t => congruentMod_iff_entry_bounds.2 fun q => by
      have := (entry_bound_sub_self (a := k') (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 t.2.1 q) (norm_nonneg _) (entry_bound_one_of_mem_levelSet h') one_entries_norm_le_one
      rwa [← mul_assoc, gen_mul_inv h3 h'.1, one_mul, mul_one] at this⟩

end PureShimura2.LatticeModel.X
