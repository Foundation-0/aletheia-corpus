/- Reading edition
Computes the up and down parts of transported coordinate gradings, shows extended
representations have single shifted support moved by permutation-like renamings, and
proves a common compatible column extension exists.
-/

module

public import P.Zeta.T.TransportedGradingSpecifications
public import P.Auxiliary.L.LabelPreservingSwapPermutations
public import P.PrimeCoordinates.S.SignedCoordinateSumPolarCone
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.L.LocalRenamingPermutationGroups
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace CommonGradingForExtendedFamilies

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

theorem transported_coord_grading_one_up {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup) (a : ℕ) :
    (transportedCoordGrading R h 1 a).up = h • S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) (toFamily2 (basisVector a : LevelVector p m)) := by
  have one : mapFilt (R.X.act.hom_preserves_rank 1) (R.X.coordGrading a).up = (R.X.coordGrading a).up := Filtration2.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← TorusOrbits.coordGrading_up, ← one]
  exact Filtration2.ext (funext fun _ => rfl)

theorem transported_coord_grading_one_down {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup) (a : ℕ) :
    (transportedCoordGrading R h 1 a).down2 = h • S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) (hyp (1 : LinearGroup p m) a) := by
  have one : mapFilt (R.X.act.hom_preserves_rank 1) (R.X.coordGrading a).down2 = (R.X.coordGrading a).down2 := Filtration2.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (cofinite_hyp 1 a)), ← TorusOrbits.coordGrading_down, ← one]
  exact Filtration2.ext (funext fun _ => rfl)

theorem supported_on_extended_rep_basis_vector [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    PrimeCoordinates.SupportedOn {pairIndex p m ι a} (S.extendedRep γ lam ι (toFamily2 (basisVector a : LevelVector p m))) := by
  rw [S.extendedRep_of_fg (Submodule.fg_span_singleton _)]
  refine (S.finiteBlockFiltration_properties hγ (Submodule.fg_span_singleton _)).2.1.supported_on_of_depends_on fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show coordForm ι v.1 ω = coordForm ι v.1 ω'
  rw [← hc, coordForm, PrimeCoordinates.linear_form_smul]
  exact congrArg (c * ·) (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _) e)

theorem supported_on_singleton_smul_of_perm {X : Type} [MulAction PrimeCoordinates.RenamingGroup X] {y : X} {n : CoordSlot} (hy : PrimeCoordinates.SupportedOn {n} y)
    (σ : Equiv.Perm CoordSlot) (g : PrimeCoordinates.RenamingGroup)
    (hg : ∀ I : Finset CoordSlot, ConfigPartition.move g.1 (agreeOn I) = agreeOn (I.image σ) ∧
      ConfigPartition.move g.1 (agreeOff I) = agreeOff (I.image σ)) :
    PrimeCoordinates.SupportedOn {σ n} (g • y) := by
  have hB : (PrimeCoordinates.SignedDigitExpansion.mk g {n}).On2 (g • y) := by
    show PrimeCoordinates.SupportedOn {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (PrimeCoordinates.SignedDigitExpansion.on_iff_of_relations_eq (B := ⟨g, {n}⟩) (B' := PrimeCoordinates.SignedDigitExpansion.copySupport {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [PrimeCoordinates.SignedDigitExpansion.On2, PrimeCoordinates.SignedDigitExpansion.copySupport] using this
  · show ConfigPartition.move g.1 (agreeOn {n}) = ConfigPartition.move (1 : PrimeCoordinates.RenamingGroup).1 (agreeOn {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show ConfigPartition.move g.1 (agreeOff {n}) = ConfigPartition.move (1 : PrimeCoordinates.RenamingGroup).1 (agreeOff {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end CommonGradingForExtendedFamilies

open CommonGradingForExtendedFamilies in
theorem exists_common_grading_for_extended_families : CommonGradingForExtendedFamilies := by
  intro cs slotIndex postEquiv tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' fibreInterpInt hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1)) := fun l => coordForm ι (basisVector l : LevelVector p m)
  obtain ⟨I, hI⟩ := (coordinateRenaming m Z).2
  obtain ⟨I', hI'⟩ := (coordinateRenaming m Z').2
  set M := (I ∪ I').sup (fun n : CoordSlot => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have hNotMemUnion : ∀ b, PrimeCoordinates.digitIndex (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : CoordSlot => n.2) hb
    simp only [PrimeCoordinates.digitIndex, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (positiveIndexEmbedding A) F
  have hTInjective : Function.Injective t := by
    have low : ∀ x, positiveIndexEmbedding A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((positiveIndexEmbedding A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := positiveIndexEmbedding (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : CoordSlot → CoordSlot := fun n => (n.1, τ n.2)
  let I₀ : Finset CoordSlot := Finset.univ.image fun k => PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [hTInjective this]
  obtain ⟨σ, S₀, keep, hS0Spec, fix⟩ := ConfigRenaming.exists_finite_perm_extending_inj I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k)) = PrimeCoordinates.digitIndex (p ^ (m + 1)) (t k) := fun k => by
    rw [hS0Spec _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, hG0Act⟩ := exists_renaming_of_index_perm σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : PrimeCoordinates.RenamingGroup := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, PrimeCoordinates.rename2 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show coordForm ι (basisVector (c k)) (g₀.symm ω) = coordForm ι (basisVector (t k)) ω
    simp only [coordForm, basisVector, PrimeCoordinates.linear_form_single_one]
    show (((g₀.symm ω (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (PrimeCoordinates.digitIndex (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (PrimeCoordinates.digitIndex (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hRenamingSubset : ∀ {J : Finset CoordSlot} {g : PrimeCoordinates.RenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, PrimeCoordinates.rename2 g (V b) = V b := fun hIndexJ sub b =>
    PrimeCoordinates.Renaming.rename_eq_of_disjoint hIndexJ (Finset.disjoint_singleton_right.2 fun h => hNotMemUnion b (sub h))
      (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1))), PrimeCoordinates.Uniform2 (fun ω α => Y α ω) →
      (∀ b, PrimeCoordinates.rename2 (coordinateRenaming m Y) (V b) = V b) →
      ∀ k, PrimeCoordinates.rename2 (coordinateRenaming m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show PrimeCoordinates.rename2 (coordinateRenaming m Y) (PrimeCoordinates.rename2 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have hNondegTranspose : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1))), PrimeCoordinates.Uniform2 (fun ω α => Y α ω) →
      (∀ b, PrimeCoordinates.rename2 (coordinateRenaming m Y) (V b) = V b) → PrimeCoordinates.Uniform2 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding ι (1 : LinearGroup p m) c).rename2 (coordinateRenaming m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → PrimeCoordinates.SampleDomain → ZMod (p ^ (m + 1))) (hY : PrimeCoordinates.Uniform2 (fun ω α => Y α ω))
      (hc : ∀ b, PrimeCoordinates.rename2 (coordinateRenaming m Y) (V b) = V b) (b : B),
      IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) (realizedCombination R) (Sum.elim Y V) (.inr b)
        (transportedCoordGrading R (coordinateRenaming m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨postEquiv p W D S U lam m hU hUI ok R (Sum.elim Y V) (coordinateRenaming m Y * π) 1 (.inr b) (hNondegTranspose Y hY hc) rfl (actOn_one _)
             (carry Y hY hc),
      tm cs slotIndex p W D S U lam m hU hUI ok R (Sum.elim Y V) (coordinateRenaming m Y * π) 1 (.inr b) (hNondegTranspose Y hY hc) rfl (actOn_one _)
        (carry Y hY hc)⟩
  have hV := hRenamingSubset hI Finset.subset_union_left
  have hV' := hRenamingSubset hI' Finset.subset_union_right
  refine ⟨V, hNondegTranspose Z fibreInterpInt hV, hNondegTranspose Z' hZ' hV', fun b => ⟨_, level Z fibreInterpInt hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset CoordSlot} {g : PrimeCoordinates.RenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      PrimeCoordinates.SupportedOn {PrimeCoordinates.digitIndex (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hIndexJ sub y hy
    rw [mul_smul]
    refine supported_on_singleton_smul_of_perm hy σ π hG0Act g J hIndexJ (Finset.disjoint_singleton_left.2 fun h => hNotMemUnion b (sub ?_))
    rw [hσ] at h
    exact h
  have up := supported_on_extended_rep_basis_vector S ok.pf lam ι m (c (.inr b))
  have down2 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine GradingRep.ext ?_ ?_
  · rw [transported_coord_grading_one_up, transported_coord_grading_one_up, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [transported_coord_grading_one_down, transported_coord_grading_one_down, move hI Finset.subset_union_left down2, move hI' Finset.subset_union_right down2]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
