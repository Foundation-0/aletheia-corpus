/- Reading edition
Relates rational centralizers in a Lie algebra to their complex spans, showing dual
functionals commute with adjoint action, centralizer relations are symmetric and pass to
complexifications, and special points satisfy a weight condition.
-/

import P.PureShimura.M.MaximalTorusAndWeights

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.EffectivePrimeBound
open Matrix Finset PureShimura2.hasTranslationInvariantSize PureShimura2.L PureShimura2.BinaryPolynomial2.A Polynomial
open LatticeModel (isAdmissibleTorusPoint)
open LatticeModel.H (exists_finite_fiber_values matrixCastHom prob)
open E (ComplexSubfield)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : LieLattice2 n} {L' : LieLattice2 m} {v : Vec2 n R}
abbrev ratCastMatrix (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem eq_zero_of_dual (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem dual_comp_mulVec (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : Vec2 n R) : φ ∘ (ratCastMatrix R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem dual_comp_ad_mulVec_cast (φ : R →ₗ[ℚ] ℚ) (v : Vec2 n R) (a : Vec2 n ℚ) : φ ∘ (ad L R v *ᵥ ratCastVec R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm _ a, ← dual_comp_mulVec, ratCastMatrix, map_ad]
  exact _root_.funext fun _ => map_neg φ _
theorem cast_mulVec_cast3 (A : Matrix (Fin m) (Fin n) ℚ) (a : Vec2 n ℚ) : ratCastMatrix R A *ᵥ ratCastVec R a = ratCastVec R (A *ᵥ a) := (map_comp_mulVec3 (Rat.castHom R) A a).symm
theorem matrix_ext_of_mulVec {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ ratCastVec R a = B *ᵥ ratCastVec R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, ratCastVec, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem castVec_add (a b : Vec2 n ℚ) : ratCastVec R (a + b) = ratCastVec R a + ratCastVec R b := _root_.funext fun _ => Rat.cast_add _ _
theorem intertwine_ad_cast {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : Vec2 n R) :
    ratCastMatrix R α * ad L R v = ad L' R (ratCastMatrix R α *ᵥ v) * ratCastMatrix R α := matrix_ext_of_mulVec fun a => sub_eq_zero.1 (eq_zero_of_dual fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, cast_mulVec_cast3, show ∀ a b : Vec2 m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, dual_comp_mulVec, dual_comp_ad_mulVec_cast, dual_comp_ad_mulVec_cast, dual_comp_mulVec, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem exists_eigenvalue_functional (v : Vec2 n R) : ∃ ω : Vec2 n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← ad_mul_vec_antisymm, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : Datum2} {U V 𝔱 : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {δ : SquareMatrix D.n ℚ} {v w : Vec2 D.n ℂ}
theorem le_centralizer_symm (h : U ≤ D.lieCenter V) : V ≤ D.lieCenter U := fun a p => mem_centralizer_iff2.2 fun b q => by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (h q) a p, neg_zero]
theorem sup_le_centralizer_sup (a : U ≤ D.lieCenter U) (b : V ≤ D.lieCenter V) (c : U ≤ D.lieCenter V) : U ⊔ V ≤ D.lieCenter (U ⊔ V) :=
  sup_le (le_centralizer_symm (sup_le a (le_centralizer_symm c))) (le_centralizer_symm (sup_le c b))
theorem lieCenter_sub : D.Sub (D.lieCenter U) := fun a p b q => mem_centralizer_iff2.2 fun c r => by
  rw [base_scale_input, mem_centralizer_iff2.1 p c r, mem_centralizer_iff2.1 q c r, ad_zero, zero_mulVec, mulVec_zero, add_zero]
theorem degreeBlock_mono3 (h : U ≤ V) : degreeBlock U ≤ degreeBlock V := fun _ p => mem_rationalSpan_iff_forall_functional.2 fun φ => h (mem_rationalSpan_iff_forall_functional.1 p φ)
theorem cast_mem_complexSpan {a} (h : a ∈ U) : ratCastVec ℂ a ∈ degreeBlock U := Submodule.subset_span ⟨a, h, rfl⟩
theorem degreeBlock_sup : degreeBlock (U ⊔ V) ≤ degreeBlock U ⊔ degreeBlock V := span_le_of_real_mem fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact castVec_add (R := ℂ) a b ▸ Submodule.add_mem_sup (cast_mem_complexSpan p) (cast_mem_complexSpan q)
theorem ad_mulVec_eq_zero_of_le_centralizer (h : U ≤ D.lieCenter V) (a : v ∈ degreeBlock V) (b : w ∈ degreeBlock U) : ad D.L ℂ v *ᵥ w = 0 :=
  span_le_of_real_mem (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => eq_zero_of_dual fun φ => (dual_comp_ad_mulVec_cast φ v c).trans (mem_centralizer_iff2.1 (h p) _ (mem_rationalSpan_iff_forall_functional.1 a φ))) b
theorem commute_ad_of_ad_mulVec_eq_zero (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, h, ad_zero])
theorem le_lieCenter_of_derivation_bot (h : D.shiftDerivation U = ⊥) : U ≤ D.lieCenter U := fun a p => mem_centralizer_iff2.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem isSpecialPoint_of_minimal (mt : isAdmissibleTorusPoint D 𝔱 x) : D.IsSpecialPoint x :=
  have l : D.partner x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def upperHalf (x : Vec2 D.n ℝ) (W : Condition D.n ℂ) : Prop := W ≤ degreeBlock (D.partner x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → Vec2 D.n ℂ)
  (ω : ι → Vec2 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ degreeBlock (D.partner x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → degreeBlock (D.partner x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem weightCondition_of_special {W} (c : D.IsSpecialPoint x) (h : DetectsCenterCharacters x W) : upperHalf x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := LinearGroup.exists_common_denominator_vec (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have hInfEq : traceOrthogonalCenter x = D.partner x := inf_eq_left.2 (le_lieCenter_of_derivation_bot c.2)
  have := h.2 _ A _ _ (fun j => hInfEq ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (span_le_of_real_mem fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : ratCastVec ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (hInfEq ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (size2 : LogarithmExistence) (P : Place2 l) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (fin : ThetaTorsionAndClosedSubgroupBounds) {C : D.ThetaFamilyData} {C' : D'.ThetaFamilyData} {k k' : ComplexSubfield} {y'}
    (h : C.Support2 k y) (h' : C'.Support2 k' y') {W} (H : ∀ σ g X g' X', BoundedRepresentation C y σ g X → BoundedRepresentation C' y' σ g' X' → P.j ∘ X' ∈ projective_height_properties C' k' y' P → P.j ∘ X ∈ W) :
    projective_height_properties C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep size2 P zilber_pink_of_orthogonal_to_both fin h'
  have := h.2.1
  rw [← adicSpan_eq_of_le size2 P (le_sup_left : k ≤ k ⊔ E)]
  refine le_iff2.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (le_iff2.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def IsSelfAdjointProjection (π : SquareMatrix D.n ℂ) : Prop := π * π = π ∧ ∀ σ : IsIntegralAutomorph, (π.map σ)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem exists_selfAdjoint_weight_projections (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties) (mt : isAdmissibleTorusPoint D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → SquareMatrix D.n ℂ) (ω : ℂ → Vec2 D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ degreeBlock 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, IsSelfAdjointProjection (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ degreeBlock 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := LatticeModel.H.annihilates_of_separable sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : Vec2 D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → ratCastMatrix R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (eq_zero_of_dual fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [dual_comp_mulVec, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (idealUnit D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (mem_real_span_iff_rho_add_central.1 mt.1.2.2))).2.2.1
  have hm : harm D.L (matrixCastHom ℂ δ) := intertwine_ad_cast sp.1.1.1
  have e1 : ∀ b, matrixCastHom ℂ δ * prob (exists_finite_fiber_values δ) δ b = b • prob (exists_finite_fiber_values δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.norm_charpoly_root_le, smul_mulVec]
  have e2 : ∀ b ∈ exists_finite_fiber_values δ, ∀ c ∈ exists_finite_fiber_values δ, prob (exists_finite_fiber_values δ) δ b * prob (exists_finite_fiber_values δ) δ c = if b = c then prob (exists_finite_fiber_values δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact LatticeModel.H.projector_mulVec_eigenvector p (s ▸ K.norm_charpoly_root_le _ v)
      · exact (LatticeModel.H.aeval_mulVec_eigenvector2 (K.norm_charpoly_root_le c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have hEigen : ∀ b ∈ exists_finite_fiber_values δ, ∀ t ∈ degreeBlock 𝔱, ad D.L ℂ t * prob (exists_finite_fiber_values δ) δ b = ω b t • prob (exists_finite_fiber_values δ) δ b ∧
      prob (exists_finite_fiber_values δ) δ b * ad D.L ℂ t = ω b t • prob (exists_finite_fiber_values δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (prob (exists_finite_fiber_values δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show matrixCastHom ℂ δ *ᵥ t = t from fx ℂ t (mem_rationalSpan_iff_forall_functional.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.norm_charpoly_root_le b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → SquareMatrix D.n ℂ} {Z : SquareMatrix D.n ℂ}, ∑ b ∈ exists_finite_fiber_values δ, p b = 1 → ∑ b ∈ exists_finite_fiber_values δ, q b = 1 → ∀ T ⊆ exists_finite_fiber_values δ,
      (∀ b ∈ T, ∀ c ∈ exists_finite_fiber_values δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : SquareMatrix D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨exists_finite_fiber_values δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (prob (exists_finite_fiber_values δ) δ b))), K.one2, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.one2 K.one2 T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots p
    have i := LatticeModel.H.projector_mulVec_eigenvector p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, hEigen b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ exists_finite_fiber_values δ, τ.mapMatrix (prob (exists_finite_fiber_values δ) δ b) = 1 ∧ ∀ b, matrixCastHom ℂ δ * τ.mapMatrix (prob (exists_finite_fiber_values δ) δ b) =
        τ b • τ.mapMatrix (prob (exists_finite_fiber_values δ) δ b) := fun τ => ⟨by rw [← map_sum, K.one2, map_one], fun b => by
      rw [← show τ.mapMatrix (matrixCastHom ℂ δ) = matrixCastHom ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨hScaledLe, hTagCapacity⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.killingMatrix2 (g' := matrixCastHom ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ exists_finite_fiber_values δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (prob (exists_finite_fiber_values δ) δ b))ᵀ * killingMatrix2 D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (prob (exists_finite_fiber_values δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (mem_rootSet_of_galois σ (mem_finiteFiberValues_iff.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, hTagCapacity, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (prob (exists_finite_fiber_values δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) hScaledLe T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ exists_finite_fiber_values δ, ∀ c ∈ exists_finite_fiber_values δ, ω b t ≠ ω c t → prob (exists_finite_fiber_values δ) δ b * Z * prob (exists_finite_fiber_values δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (hEigen c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (hEigen b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end PureShimura2.BinaryPolynomial2.EffectivePrimeBound
