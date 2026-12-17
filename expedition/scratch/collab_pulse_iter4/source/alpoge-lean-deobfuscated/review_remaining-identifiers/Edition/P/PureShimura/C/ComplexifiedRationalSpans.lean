/- Reading edition
Studies complex spans of rational vector sets, showing rational matrices preserving them
act compatibly after complexification and that integral generators land in the complex
center of the Lie lattice.
-/

import P.PureShimura.C.ConjugationStableMinimalProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.EquivariantBasisChanges
open Matrix HasTaggedMatrixLimit
open L (harm adLinear ad_mul_vec_antisymm mem_rationalSpan_iff_forall_functional killing_det_ne_zero killing_eq_trace_ad_mul matrix_ext_of_dot_mul_vec)
open GeometricPointStabilizers (toFamily2 hScaledBound IsEquivariantEmbedding IsTrivialModOnSubspace)
open SubdataAndModularForms (hMem8)
section
variable {n m : ℕ} {U : RationalSubspace n}
def ratToComplexLinear (n : ℕ) : Vec2 n ℚ →ₗ[ℚ] Vec2 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem degreeBlock_le_iff {P : Submodule ℂ (Vec2 n ℂ)} : degreeBlock U ≤ P ↔ ∀ a ∈ U, ratToComplexLinear n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem complexMatrix_mulVec_cast (A : Matrix (Fin m) (Fin n) ℚ) (a : Vec2 n ℚ) : hMem8 A *ᵥ ratToComplexLinear n a = ratToComplexLinear m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem complex_span_mapsTo_of_rational {V : RationalSubspace m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ degreeBlock U, hMem8 A *ᵥ a ∈ degreeBlock V :=
  (degreeBlock_le_iff (P := (degreeBlock V).comap (hMem8 A).mulVecLin)).2 fun a u => show hMem8 A *ᵥ ratToComplexLinear n a ∈ degreeBlock V by
    rw [complexMatrix_mulVec_cast]
    exact degreeBlock_le_iff.1 le_rfl _ (h a u)
theorem degreeBlock_galois_stable (σ : ℂ ≃+* ℂ) : ∀ x ∈ degreeBlock U, σ ∘ x ∈ degreeBlock U := fun _ h =>
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem ad_center_mulVec3 {L : LieLattice2 n} {ε : SquareMatrix n ℂ} (h : ε ∈ lieCenter L ℂ) (a : Vec2 n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm a, mulVec_neg]
theorem transpose_mul_killing_of_mem_center {L : LieLattice2 n} {ε : SquareMatrix n ℂ} (h : ε ∈ lieCenter L ℂ) : εᵀ * killingMatrix2 L ℂ = killingMatrix2 L ℂ * ε := matrix_ext_of_dot_mul_vec fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_center_mulVec3 h, ad_center_mulVec3 h, ← mul_assoc, h a]
end
section
variable {D : Datum2} {U : RationalSubspace D.n} {e : SquareMatrix D.n ℂ}
theorem complexMatrix_mem_center {ω : SquareMatrix D.n ℚ} (h : ω ∈ W.boundedIntegralGeneratorData D) : hMem8 ω ∈ lieCenter D.L ℂ := mem_lieCenter_of_commute fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (augmentedCoords ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, ad_intCast4, map_intCast_matrix2] at this
theorem degreeBlock_family_le_iff {P : Submodule ℂ (Vec2 D.n ℂ)} : degreeBlock (toFamily2 D U) ≤ P ↔ ∀ ω ∈ W.boundedIntegralGeneratorData D, ∀ a ∈ degreeBlock U, hMem8 ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (complex_span_mapsTo_of_rational (V := toFamily2 D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => degreeBlock_le_iff.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (ratToComplexLinear D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show ratToComplexLinear D.n _ ∈ P by
        rw [q, ← complexMatrix_mulVec_cast]
        exact h ω u _ (degreeBlock_le_iff.1 le_rfl a m))⟩
theorem stabilizes_degreeBlock_family {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ degreeBlock U, k.1 *ᵥ a ∈ degreeBlock U) : ∀ a ∈ degreeBlock (toFamily2 D U), k.1 *ᵥ a ∈ degreeBlock (toFamily2 D U) :=
  (degreeBlock_family_le_iff (P := (degreeBlock (toFamily2 D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ hMem8 ω *ᵥ x ∈ degreeBlock (toFamily2 D U) by
    rw [mulVec_mulVec, ← (mem_G_iff.1 a).2 _ (complexMatrix_mem_center u), ← mulVec_mulVec]
    exact degreeBlock_family_le_iff.1 le_rfl ω u _ (h x m)
theorem isAdaptedIdempotent_of_localRelation (h : IsEquivariantEmbedding D U e) : IsAdaptedIdempotent D.L (degreeBlock (toFamily2 D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (degreeBlock_le_iff (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ adLinear D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ adLinear D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (ratToComplexLinear _ a) * e = ad D.L ℂ (ratToComplexLinear _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (ratToComplexLinear _ a) = hMem8 (ad D.L ℚ a) from ad_map_ringHom (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = hMem8 (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem idempotent_bound_holds : BoundedIndexPreimageSubgroup := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (SquareMatrix D.n ℂ)).factorial *
    (Module.finrank ℂ (SquareMatrix D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ hRho h => by
  obtain ⟨-, -, -, hRelZero, -, -, N, -, mkLabeled⟩ := τ.pl l hl
  intro Γ₁
  have hFix : ∀ g, (∀ a ∈ degreeBlock (hScaledBound D i.U i.t), (padicGLToComplex (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      padicGLToComplex (τ.v l) (ϱ g) ∈ ⨅ a ∈ degreeBlock (hScaledBound D i.U i.t), vecStabilizer a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => mem_stabilizer_iff3.2 (f a m)
  have tor : ∀ (𝔱 : RationalSubspace D.n) (R : RootDecomposition D.L (degreeBlock 𝔱)) w, R.BoxRow i.e → hScaledBound D i.U i.t ≤ 𝔱 → w ∈ degreeBlock 𝔱 → (∀ j,
      IsBoundedApproximation (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ IsBoundedApproximation (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, IsTrivialModOnSubspace 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := tensor2 h (τ.v l) g
    have t := perm_apply_eq_of_fixes_torsion h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, mem_centralizer_iff9.2 ?_⟩, hFix g fun a m => t a (degreeBlock_le_iff.2 (fun a m => degreeBlock_le_iff.1 le_rfl a (le m)) m)⟩,
      mem_filtrationSubgroup_of_congruence hRelZero.le N a (mem_stabilizer_iff3.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine mul_eq_smul_one_of_reverse R (fun x u => ?_) (mem_G_iff.1 a.1).1 t
    rw [← comp_symm_comp2 σ x, ad_comp_ringEquiv, map_mul_map, map_mul_map, sl.1 _ (degreeBlock_galois_stable _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (SquareMatrix D.n ℂ)).factorial *
      (Module.finrank ℂ (SquareMatrix D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨proj2, le', hDetProp, sl, sl', -⟩ := s.proj2
  obtain f | f | ⟨rep, f⟩ := hRho.2
  · exact one (tor _ s.R τ.h sl proj2.mu.2.2.2.2.2 τ.htPos2.mem.1 (fun _ => ⟨isBoundedApproximation_refl hRelZero.le _, isBoundedApproximation_refl hRelZero.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.htPos2.w.1 N f)
  obtain ⟨hRep, h'⟩ := ex l rep
  have slotDegree := s.hy.2.2.1
  have d : (killingMatrix2 D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  have hEqRho := fun g => isActiveSlot h (τ.v l) g (f g).1
  have hIgnore := fun g => hIgnore h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ degreeBlock i.U', (padicGLToComplex (τ.v l) (hRep g)).1 *ᵥ a ∈ degreeBlock i.U' := fun g =>
    (degreeBlock_le_iff (P := (degreeBlock i.U').comap (padicGLToComplex (τ.v l) (hRep g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := slotDegree.iso.1.ge m
      have u' := degreeBlock_le_iff.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← complexMatrix_mulVec_cast, hIgnore g _ u']
      exact complex_span_mapsTo_of_rational (fun a m => slotDegree.iso.1.le ⟨a, m, rfl⟩) _ (hEqRho g _ u')
  obtain ⟨A, hAStable, A1, A2⟩ := diagonal_equalizer_stable d ((Units.coeHom _).comp ((padicGLToComplex (τ.v l)).comp ϱ)) (fun g => (mem_G_iff.1 (tensor2 h _ g).1).1)
    fun g => stabilizes_degreeBlock_family (tensor2 h _ g).1 (hEqRho g)
  obtain ⟨B, hBStable, hBInd, hBComm⟩ := diagonal_equalizer_stable (killing_det_ne_zero D'.mem) ((Units.coeHom _).comp ((padicGLToComplex (τ.v l)).comp hRep)) (fun g => (mem_G_iff.1 (tensor2 h' _ g).1).1)
    fun g => stabilizes_degreeBlock_family (tensor2 h' _ g).1 (ca' g)
  have hECommute := minimal_projector_of_block hDetProp.1 (isAdaptedIdempotent_of_localRelation slotDegree.fac.1)
  have ce : ∀ g ∈ A, i.e * (padicGLToComplex (τ.v l) (ϱ g)).1 = (padicGLToComplex (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ hECommute
  have hBCommute : ∀ g ∈ B, i.e' * (padicGLToComplex (τ.v l) (hRep g)).1 = (padicGLToComplex (τ.v l) (hRep g)).1 * i.e' := fun g m =>
    hBComm g m _ (minimal_projector_of_block hDetProp.2.1 (isAdaptedIdempotent_of_localRelation slotDegree.fac.2))
  have hPsiEps : i.ψ * s.ε = i.ψ := by
    rw [← slotDegree.psi.1, Matrix.mul_assoc, swap d hDetProp.1.2.1 (transpose_mul_killing_of_mem_center proj2.fa.2.2.1) proj2.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (padicGLToComplex (τ.v l) (ϱ g)).1 *ᵥ y = (padicGLToComplex (τ.v l) (hRep g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (degreeBlock_family_le_iff (P := (i.ψ.mulVecLin ∘ₗ (padicGLToComplex (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((padicGLToComplex (τ.v l) (hRep g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (hECommute.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (padicGLToComplex (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (padicGLToComplex (τ.v l) (hRep g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, slotDegree.psi.1] at this
    · obtain ⟨z, hz⟩ := proj2.fa.2.2.2 _ (complexMatrix_mem_center u)
      have k : ∀ b, i.ψ *ᵥ hMem8 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← hPsiEps, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (padicGLToComplex (τ.v l) (ϱ g)).1 *ᵥ hMem8 ω *ᵥ a = (padicGLToComplex (τ.v l) (hRep g)).1 *ᵥ i.ψ *ᵥ hMem8 ω *ᵥ a
      rw [mulVec_mulVec a, ← (mem_G_iff.1 (tensor2 h _ g).1).2 _ (complexMatrix_mem_center u), ← mulVec_mulVec, k, k, mulVec_smul, slotDegree.psi.2 _ (hEqRho g a v),
        slotDegree.psi.2 a v, ← hIgnore g a v, mulVec_mulVec _ i.e', hBCommute g m.2, ← mulVec_mulVec]
  obtain ⟨hLabel, hLabelProp⟩ := mkLabeled ((A ⊓ B).map ((padicGLToComplex (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨tensor2 h _ g, mem_centralizer_iff9.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).mul_vec_eq_of_cm_fixed_torsion b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at hLabel hLabelProp
  have hIndexDvd := Subgroup.index_dvd_of_le (K := Γ₁) (H := (filtrationApproxSubgroup D.L (τ.v l).toVal τ.h (τ.r l)).comap ((padicGLToComplex (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(tensor2 h _ g).1, mem_centralizer_iff9.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (hECommute.map σ degreeBlock_galois_stable))⟩, hFix g (perm_apply_eq_of_fixes_torsion h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at hIndexDvd
  have ne := mul_ne_zero hLabel (Subgroup.index_inf_ne_zero hAStable hBStable)
  exact ⟨ne_zero_of_dvd_ne_zero ne hIndexDvd, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) hIndexDvd).trans
    (Nat.mul_le_mul hLabelProp (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 hBInd)))⟩⟩⟩
end PureShimura2.PadicLevelBounds.EquivariantBasisChanges
