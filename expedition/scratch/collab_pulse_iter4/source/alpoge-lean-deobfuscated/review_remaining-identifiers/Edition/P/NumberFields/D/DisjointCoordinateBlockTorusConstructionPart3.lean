/- Reading edition
Constructs block data from disjoint coordinate embeddings and a common renaming, then uses
two-coordinate frame identities to establish block torus approximation.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

section Blocks
open AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Dg : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : withinBounds p (indicatorWeight U) lam)
include ok

private theorem smul_extended_rep_linear_combo {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

private theorem gram_extended_rep_eq_zero_of_disjoint {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Condition p m} {N' : Condition p m'}
    (hN : isTame N) (hN' : isTame N') : pairing2 (S.extendedRep (indicatorWeight U) lam ι N) (S.extendedRep (indicatorWeight U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.extendedRep_polar_supported ok hN
  let ⟨_, _, hOnOther⟩ := S.extendedRep_polar_supported ok hN'
  PrimeCoordinates.gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids h _ _ _ _) (S.extendedRep_polar_supported ok hN).1 on hOnOther

variable [NeZero p]

private theorem generator_eq_single_step_of_le {m n : ℕ} (hm : m < n) {L : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicatorWeight U) (m + 1) (i + 1) (PrimeCoordinates.reduce2 p (m + 1) ∘ L) =
      S.primePowerCombination (indicatorWeight U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.weightedGeneratorSum_single ok.pf hL, ← S.generator_up (Nat.succ_le_succ hi) hm]

private def blockDataOfDisjointEmbeddings {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, rename2 g (PrimeCoordinates.coord2 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = PrimeCoordinates.reduce2 p (j β + 1) ∘ E (β, b))
    (Ω : σ → FiniteRankModel.{0} (PrimeFieldClosure p)) (X : ∀ β, TorusOrbits (j β) (Ω β) (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : ∀ β, FiniteRankModel.PreservesDim (φ β))
    (e : ∀ β N, isTame N → FiniteRankModel.mapFiltration (φ β) (hφ β Unit) ((X β).ζ N) = S.extendedRep (indicatorWeight U) lam (ι β) N) :
    BlockData (S.primePowerCombination (indicatorWeight U) n) (logInner p (indicatorWeight U) (indicatorWeight U)) j E :=
  have val : ∀ β N, isTame N → FiniteRankModel.mapFiltration ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.hActDim g)) Unit) ((X β).ζ N) =
      g • S.extendedRep (indicatorWeight U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), size2 := fun β => (hφ β).comp (W.hActDim g)
    trace_zero_on_real_span := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', inner_smul_smul2]
      exact gram_extended_rep_eq_zero_of_disjoint S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    shiftValue := fun β y i hi => by
      rw [val β _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo S ok _ g (basis_image_zero_add_smul_one _) (Nat.succ_le_succ hi),
        ← generator_eq_single_step_of_le S ok (hj β) (nondegenerate_sheared_pair_first hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [coordForm, linear_form_add, linear_form_smul, linear_form_single_one, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PrimeCoordinates.reduce_add (hj β), PrimeCoordinates.reduce_mul (hj β), Z, X]
    unitValue := fun β i hi => by
      rw [val β _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo S ok _ g basis_image_one_vector (Nat.succ_le_succ hi),
        ← generator_eq_single_step_of_le S ok (hj β) (nondegenerate_pair_second hE β) hi, coordForm, linear_form_single_one, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem residueBasisMatrix_isFrame (z : ResidueClosureWittVectors p) : IsFrame2 (pairRow z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

private theorem blockPairRow_isFrame {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : ResidueClosureWittVectors p) :
    IsFrame2 (blockPairRow β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [blockPairRow] at this

private def pairSelectionMatrix3 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem residueBasisMatrix_mul_blockSelector {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : ResidueClosureWittVectors p) :
    pairRow z * (pairSelectionMatrix3 β).map (Int.cast : ℤ → ResidueClosureWittVectors p) = blockPairRow β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, pairRow, blockPairRow, pairSelectionMatrix3, h]

private theorem sum_pair_selection_matrix_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → SampleDomain → ZMod q)
    (b : Bool) (ω : SampleDomain) : ∑ α, ((pairSelectionMatrix3 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [pairSelectionMatrix3]

end Action

theorem block_torus_of_uniform_models : BlockTorusOfUniformModels := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree hAgreeAux ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_injective_variable_code hj hE
  choose Ω X φ hφ e using fun β => S.exists_equivariant_realization hU hI ok (j β) (ι β)
  refine ⟨blockDataOfDisjointEmbeddings S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨hFullLevel, hFullSpec⟩ := full (j β)
  obtain ⟨c, hc⟩ := hAgreeAux (j β) hFullLevel (ι β) (Ω β) (X β) (φ β) (hφ β) hFullSpec (e β) z
  have hLevelProp : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (j β + 1) (E α ω) := nondegenerate_coord_reduction hE fun _ => hj β
  have hLevelPropPair : Uniform2 fun ω b => PrimeCoordinates.reduce2 p (j β + 1) (E (β, b) ω) :=
    hLevelProp.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hEvalEq : ∀ b ω, shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b (g.1.symm ω) =
      PrimeCoordinates.reduce2 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [shearedPair, coordForm, PrimeCoordinates.linear_form_single_one] using this
  have hV0 : Uniform2 fun ω b => shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b ω := by
    convert hLevelPropPair.rename2 g⁻¹ using 1
    funext ω b
    simp [← hEvalEq, Equiv.Perm.inv_def]
  have rhs : ξ E (blockPairRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • hFullLevel (shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0) (pairRow z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (blockPairRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = hFullLevel (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) (blockPairRow β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ hFullLevel hξ hFullSpec E (blockPairRow β z) hE (blockPairRow_isFrame β z) trivial).symm
      _ = hFullLevel (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) (pairRow z * (pairSelectionMatrix3 β).map (Int.cast : ℤ → ResidueClosureWittVectors p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [residueBasisMatrix_mul_blockSelector]
      _ = hFullLevel (fun b ω => ∑ α, ((pairSelectionMatrix3 β b α : ℤ) : ZMod (p ^ (j β + 1))) * PrimeCoordinates.reduce2 p (j β + 1) (E α ω))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hFullSpec.2.pull _ _ _ _ hLevelProp (by convert hLevelPropPair using 1; funext ω b; exact sum_pair_selection_matrix_mul β (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) b ω) (residueBasisMatrix_isFrame z)).symm
      _ = hFullLevel (fun b => rename2 g (shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_pair_selection_matrix_mul β (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) b ω).trans (hEvalEq b ω).symm
      _ = _ := (hFullSpec.2.hEquivariant _ _ _ g hV0 (residueBasisMatrix_isFrame z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have hActDimMem := (approx_mapFilt_iff (W.hActDim g)).2 (hD x hx)
  rw [mapFilt_unitAction (W.hActDim g), map_wittTorusProduct _ _ (W.hActDim g)] at hActDimMem
  beta_reduce
  rw [rhs]
  exact hActDimMem

end ArithmeticCore.NumberFields.AuxiliaryEstimates
