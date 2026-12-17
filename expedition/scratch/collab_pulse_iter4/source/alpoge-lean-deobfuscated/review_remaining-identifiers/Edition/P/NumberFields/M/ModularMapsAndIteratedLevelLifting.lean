/- Reading edition
Reduces surjective additive maps on integer tuples modulo q and proves the induced maps remain surjective.
Combines renaming, height transfer and centered norm estimates to lift through successive levels.
-/

import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.NumberFields.A.AdmissibleRescalingClass
import P.Arithmetic.N.NearFixednessUnderLabelSymmetryPart2
import P.Arithmetic.F.FiniteRenamingConjugation
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2
import P.PrimeCoordinates.L.LocalRenamingsAndDisjointSupports
import P.PrimeCoordinates.U.UniformCoordinatesAndIndependentLaws
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.G.GeodesicConvexityAndRigidity
import P.Arithmetic.I.IndependentCoordinateRenamingPart2
import P.Arithmetic.L.LevelLiftingByDisjointRenamingPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

private theorem norm_from_zero_centered_action {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    norm2 (W.actOn g z).centerByFirstMoment = norm2 z.centerByFirstMoment := by
  have e : (W.actOn g z).centerByFirstMoment = W.actOn g z.centerByFirstMoment := by rw [Filtration2.centerByFirstMoment, W.firstMoment_actOn]; rfl
  rw [e, MetricCone.norm2, MetricCone.norm2, ← (W.isometry_actOn g).dist_eq z.centerByFirstMoment 0, W.actOn_zero]

private theorem dist_modularAction_le {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    dist z (W.actOn g z) ≤ 2 * norm2 z.centerByFirstMoment := by
  have e : dist z (W.actOn g z) = dist z.centerByFirstMoment (W.actOn g z.centerByFirstMoment) := by
    rw [← Filtration2.dist_translate_translate z (W.actOn g z) (-z.firstMoment)]
    rfl
  have e0 : dist 0 (W.actOn g z.centerByFirstMoment) = norm2 z.centerByFirstMoment := by
    rw [← W.actOn_zero g, (W.isometry_actOn g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.centerByFirstMoment (W.actOn g z.centerByFirstMoment) ≤ dist z.centerByFirstMoment 0 + dist 0 (W.actOn g z.centerByFirstMoment) := dist_triangle _ _ _
    _ = 2 * norm2 z.centerByFirstMoment := by rw [e0, two_mul]; rfl

private theorem reduce_centered_norm {A : LocalExpansionData} (P : A.pairConsistencyIndicator) (y : A.M.F) :
    norm2 (A.reduceFiltration P y).centerByFirstMoment = norm2 y.centerByFirstMoment := by
  change norm2 ((A.reduceFiltration P y).translate2 (-(A.reduceFiltration P y).firstMoment)) = norm2 (y.translate2 (-y.firstMoment))
  rw [LocalExpansionData.degree_reduce, ← LocalExpansionData.reduce_translate, LocalExpansionData.norm_reduce]

private def modularAddHom {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem modularAddHom_intCast {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    modularAddHom q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hWitness : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hWitness]
  simp [modularAddHom, Finset.sum_apply]

private theorem modularAddHom_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : IsRightInvertible ψ) : Function.Surjective (modularAddHom q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hWitness⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [modularAddHom_intCast q hψ.1, hWitness]
  exact funext hk

theorem modular_input_estimates : ModularInputReduction := by
  intro hM hT hInput A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, scaleBound, hComponent, hComponentAux, -⟩ :=
    ArithmeticCore.E.witt_coordinate_laws
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP hNotMem97 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP hNotMem97
    exact ⟨S.point2 w a P E, fun g hg => (hInput S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.upper_companion P).actOn g (u ⊞₂ u') = u ⊞₂ u'
      rw [EquivariantModel.actOn_add]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have hModAux := MetricCone.dist_box_le_add_dist (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
      have degree_blockSum_ge := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨Filtration2.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry.filtration_map_comp
        (⟨((A.upper_companion P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.upper_companion P).M.Sub Unit →o (A.upper_companion P).M.Sub Unit) ((A.upper_companion P).hActDim g Unit)
        (((A.upper_companion P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (Filtration2.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFiltration P (Filtration2.comp φ hφ y) = Filtration2.comp φ hφ (A.reduceFiltration P y) :=
        ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry.filtration_map_comp (A.reduce2 P) (A.dim_red P) (A.reduction_top P) hφ
          hL.continuous y
      rw [e1]
      refine ((Filtration2.lipschitz_comp hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hScaleApplied := scaleBound _ (renameFamily2 g F) (map_mem2 φ F) _ p p' (hComponent _ F E p hE hloc g) hoff
    have hComponentApplied := hComponentAux _ (map_mem2 φ F) (fun α => rename2 g (E α)) (p + p') F (modularAddHom _ ψ) hScaleApplied
      (modularAddHom_surjective _ hψ) fun ω => by
        rw [modularAddHom_intCast _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => map_mem2 φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hComponentApplied
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change modularAddHom _ ψ (fun α => rename2 g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          modularAddHom _ ψ (fun α => rename2 g (E α) ω) β
        refine congrArg (fun v => modularAddHom _ ψ v β) (funext fun α => ?_)
        exact congrFun ((ArithmeticCore.E.InfiniteDepthScaling.rename_conjugate_rename g h (E α)).trans (congrArg (rename2 g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y from LocalExpansionData.reduce_action P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := LocalExpansionData.reduce_action P g y
    have hd' : dist (g • A.reduceFiltration P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => rename2 g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, rename2 (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [rename2] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := dist_modularAction_le (A.upper_companion P) g' (g • A.reduceFiltration P y)
      rw [show (A.upper_companion P).actOn g' (g • A.reduceFiltration P y) = g' • g • A.reduceFiltration P y from rfl] at hz
      have hc : norm2 (g • A.reduceFiltration P y).centerByFirstMoment = norm2 y.centerByFirstMoment :=
        (norm_from_zero_centered_action (A.upper_companion P) g (A.reduceFiltration P y)).trans (reduce_centered_norm P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFiltration P y) (g' • g • A.reduceFiltration P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFiltration P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open AuxiliaryTheory.PrimeCoordinates (pair2 SameLaw)

namespace EquivariantRenamingTransfer
variable {Γ : Type}
theorem approx_joint_laws_swap_of_indep {E₁ E₂ E₃ E₄ : SampleDomain → Γ} (h : Indep (pair2 E₄ E₃) (pair2 E₂ E₁))
    (hIndepOuter : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pair2 (pair2 E₄ E₃) (pair2 E₂ E₁))
        (pair2 (pair2 E₄ E₁) (pair2 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, prob (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      prob (fun ω => E₄ ω = a) * prob (fun ω => E₁ ω = b) *
               (prob (fun ω => E₂ ω = c) * prob fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, hIndepOuter.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (PrimeCoordinates.Locality.prob_congr fun ω => by tauto)))
  ring

theorem rename_inv_rename (g : finiteRenamingGroup) (E : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end EquivariantRenamingTransfer
open EquivariantRenamingTransfer

theorem equivariant_renaming_transfer : EquivariantRenamingReduction := by
  intro K _ W Γ E x δ loc fix hIndepBound
  have hSmulEqOfRenameEq : ∀ a b : finiteRenamingGroup, rename2 a E = rename2 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (rename2 b⁻¹) e).trans (rename_inv_rename b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have hDistLeOfIndep : ∀ a b : finiteRenamingGroup, Indep (rename2 a E) (rename2 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.rename2 b⁻¹
    rw [rename_inv_rename] at h'
    have := hIndepBound (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := PrimeCoordinates.Locality.exists_common_dependence loc (loc.rename2 h)
    obtain ⟨g, I', hRenamedUnion, hRenamedIndep2⟩ := PrimeCoordinates.exists_involutive_swap_disjoint I ∅
    rw [Finset.union_empty] at hRenamedUnion
    have hg := hRenamedIndep2.depends_on_rename (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := hIndepBound g (PrimeCoordinates.indep_of_disjoint_supports hg hE hRenamedUnion)
    have d₂ := hDistLeOfIndep g h (PrimeCoordinates.indep_of_disjoint_supports hg hh hRenamedUnion)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pair2 (rename2 (g' * g) E) (rename2 g' E)) (pair2 (rename2 g E) E) := h
    have hDistXLe : dist x (g' • x) ≤ δ :=
      hIndepBound g' (h'.mono (PrimeCoordinates.Locality.snd_factors_through_pair _ _)
          (PrimeCoordinates.Locality.snd_factors_through_pair _ _))
    have hDistSmulLe : dist (g • x) ((g' * g) • x) ≤ δ :=
      hDistLeOfIndep _ g (h'.mono (PrimeCoordinates.Locality.fst_factors_through_pair _ _)
          (PrimeCoordinates.Locality.fst_factors_through_pair _ _))
    obtain ⟨γ, hγ⟩ := PrimeCoordinates.conj' (h'.1.pair2 h'.2.1)
        (((loc.rename2 (g' * g)).pair2 loc).pair2 ((loc.rename2 g).pair2 (loc.rename2 g')))
      (approx_joint_laws_swap_of_indep h' (h₂₁.rename2 g') h₂₁ (PrimeCoordinates.Locality.same_law_of_action loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : finiteRenamingGroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.actOn_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_box_le_add_dist _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_box_le_add_dist _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistXLe
    have q := four_point_cauchy_schwarz_inequality (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace LevelStepLiftingProof

theorem activeKeysBounded_smul {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {y : A.M.F} (hy : S.ActiveKeysBounded y) (g : finiteRenamingGroup) :
    S.ActiveKeysBounded (g • y) :=
  ⟨hy.1.modularAction g, FiltrationApproximation.isIntegerStep_actOn hy.2.1 g, (A.D_modularAction g hy.1).trans_le hy.2.2⟩

end LevelStepLiftingProof

open LevelStepLiftingProof in
theorem level_step_lifting : LevelStepLiftingReduction2 := by
  classical
  intro hM hT hDistEstimate3 A n S I y δ e m hSetAux hTranslate
  have hK := hM S
  have hReduceSmul : ∀ (P : A.pairConsistencyIndicator) (k : finiteRenamingGroup), A.reduceFiltration P (k • y) = k • A.reduceFiltration P y := fun P k => A.reduce_action P k y
  refine ⟨?_, fun candidate h => ?_⟩
  · obtain ⟨exceptionalSet, hB1, h1⟩ := hTranslate
    obtain ⟨N₀, hN₀⟩ := ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.embedInterval S.W (fun P J => P ∉ exceptionalSet →
        ∃ (Γ : Type) (V : SampleDomain → Γ) (w : (A.upper_companion P).M.F), DependsOn V (J : Set CoordSlot) ∧
        Indep V (PrimeCoordinates.restrictTo I) ∧
        (∀ h : finiteRenamingGroup, rename2 h V = V → h • w = w) ∧ (∀ g : finiteRenamingGroup, Indep (rename2 g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.reduceFiltration P y) w ≤ e)
      (fun P J J' hIndexJ hq hP => by
        obtain ⟨Γ, V, w, hE, hCommute13⟩ := hq hP
        exact ⟨Γ, V, w, ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.dependsOn_finset_mono hE hIndexJ, hCommute13⟩)
      (fun P hP => by
        by_cases hNotMem97 : P ∈ exceptionalSet
        · exact ⟨∅, fun h => absurd hNotMem97 h⟩
        · obtain ⟨Γ, V, w, hFixed71, hCommute13⟩ := h1 P hP hNotMem97
          obtain ⟨J, hIndexJ⟩ := hFixed71.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hIndexJ, hFixed71, hCommute13⟩⟩)
    obtain ⟨g, K', hK', hRenaming⟩ := PrimeCoordinates.exists_involutive_swap_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hIDisjointUnion : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hKDisjointDiff : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hFixesI : ArithmeticCore.E.HasBoundedFibers.IsRenamingAwayFrom I g := ⟨(I ∪ N₀) \ I ∪ K', hIDisjointUnion, (PrimeCoordinates.isInvolutiveSwap.renaming hRenaming).1⟩
    refine ⟨g, hFixesI, ?_⟩
    obtain ⟨-, -, hFixed54⟩ := hT S y (g • y) hSetAux (activeKeysBounded_smul S hSetAux g)
    have hLocalWitnesses : S.ForMostGoodPrimes m fun P => ∃ (Γ : Type) (V : SampleDomain → Γ) (w : (A.upper_companion P).M.F),
        DependsOn V (N₀ : Set CoordSlot) ∧ Indep V (PrimeCoordinates.restrictTo I) ∧
        (∀ h : finiteRenamingGroup, rename2 h V = V → h • w = w) ∧
        (∀ g : finiteRenamingGroup, Indep (rename2 g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFiltration P y) w ≤ e :=
      ⟨exceptionalSet, hB1, fun P hP hNotMem97 => hN₀ P hP hNotMem97⟩
    refine hK.mono (hK.and hLocalWitnesses hFixed54) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, hVCondition, hFixed71, hfix, hSymBound, hdist⟩, -, h2b, -⟩ := hQ
    rw [hReduceSmul Q g] at h2b
    have hVDependsOnUnion : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset CoordSlot) : Set CoordSlot) :=
      ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting.dependsOn_finset_mono hVCondition (Finset.subset_union_right.trans hsub)
    have hRenamedIndep := ArithmeticCore.E.HasBoundedFibers.isWindowWeight.Indep.indep_rename_and_pair_restriction V I ((I ∪ N₀) \ I) K' g hIDisjointUnion hKDisjointDiff hVDependsOnUnion hRenaming hFixed71
    refine ⟨Γ × Γ, PrimeCoordinates.pair2 (rename2 g V) V, w ⊞₂ g • w, hRenamedIndep.2, fun h hh => ?_,
      fun g' => (hDistEstimate3 (A.upper_companion Q) V w δ hFixed71.1 hfix hSymBound).2 g g' hRenamedIndep.1, ?_⟩
    · have hA : rename2 h (rename2 g V) = rename2 g V := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).1) hh
      have hB : rename2 h V = V := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hFixSmul : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change rename2 g⁻¹ (rename2 h (rename2 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := EquivariantModel.actOn_add (A.upper_companion Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hFixSmul]
    · have hAddDistBound := MetricCone.dist_box_le_add_dist (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
      have hDistSmul3 := _root_.dist_smul g (A.reduceFiltration Q y) w
      have degree_blockSum_ge := dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, hFixed54⟩ := hT S y (h • y) hSetAux (activeKeysBounded_smul S hSetAux h)
    obtain ⟨P, hPMem, ⟨Γ, V, x, hFixed71, hfix, hSymBound, hdist⟩, -, -, hPointCondition, -⟩ :=
      hK.exists_of_lt_card (hK.and hTranslate hFixed54) candidate
    rw [hReduceSmul P h] at hPointCondition
    have hx := (hDistEstimate3 (A.upper_companion P) V x δ hFixed71.1 hfix hSymBound).1 h
    have a1 := dist_triangle4 (A.reduceFiltration P y) x (h • x) (h • A.reduceFiltration P y)
    have hDistSmul3 := _root_.dist_smul h x (A.reduceFiltration P y)
    have hDistSymm := dist_comm x (A.reduceFiltration P y)
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace IteratedLevelLifting

private theorem centered_add_centered5 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) :
    u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem centered_norm_box_smul_le {A : LocalExpansionData} (g : finiteRenamingGroup) (y : A.M.F) :
    MetricCone.norm2 (y ⊞₂ g • y).centerByFirstMoment ≤ 2 * MetricCone.norm2 y.centerByFirstMoment := by
  have hg : dist (g • y).centerByFirstMoment 0 = dist y.centerByFirstMoment 0 := by
    change dist (A.toEquivariantModel.actOn g y).centerByFirstMoment 0 = _
    rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, A.toEquivariantModel.firstMoment_actOn]
    change dist (A.toEquivariantModel.actOn g (y.translate2 (-y.firstMoment))) 0 = _
    calc _ = dist (A.toEquivariantModel.actOn g (y.translate2 (-y.firstMoment))) (A.toEquivariantModel.actOn g 0) := by
          rw [A.toEquivariantModel.actOn_zero]
      _ = _ := (A.toEquivariantModel.isometry_actOn g).dist_eq _ _
  have hb := MetricCone.dist_box_le_add_dist y.centerByFirstMoment (g • y).centerByFirstMoment 0 0
  rw [MetricCone.box_zero] at hb
  unfold MetricCone.norm2
  rw [← centered_add_centered5]
  linarith

private theorem sqrt_two_scale_succ (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end IteratedLevelLifting

open IteratedLevelLifting in
theorem iterated_level_lifting : IteratedLevelLiftingReduction := by
  intro hT hDistEstimate3 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.additionLawsExistIff.nonneg
  have hSizeCostNonneg : 0 ≤ S.sizeLogCost := by unfold IntervalDimensionModel.sizeLogCost; positivity
  have hTranslateNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨compatibility_of_successive_data, ly, hDefinable5⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hρ, by linarith⟩
    have hSymBound := (hDistEstimate3 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.translateWitt := by linarith
    have hle := hΦ.le y _ low hε fun l => hSymBound (h l)
    have hMulLe73 : a₁ * (2 * δ + 2 * e + S.translateWitt) ≤ a₁ * (2 * δ + 2 * (e + S.translateWitt)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨compatibility_of_successive_data, ly, hDefinable5⟩ := hy
    have hDNonneg : 0 ≤ A.D y := A.D_nonneg compatibility_of_successive_data
    have hRhoLeWidth : ρ ≤ S.depth5 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hDoubleRhoBound : 2 ^ j * (2 * ρ) ≤ S.depth5 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hPowBound : 2 ^ j * ((2 * D + S.sizeLogCost) + S.sizeLogCost) ≤ S.Db := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.sizeLogCost) + S.sizeLogCost) = 2 ^ (j + 1) * (D + S.sizeLogCost) := by ring
      rw [e2]; exact hD
    have hDLeDominated : D + S.sizeLogCost ≤ S.Db := by nlinarith
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hRhoLeWidth, by linarith⟩
    obtain ⟨⟨g, hoff, hgSpec⟩, -⟩ := hDistEstimate3 S I y δ e m low hsym
    have fg : A.isFiniteBasic (g • y) := compatibility_of_successive_data.modularAction g
    have hStepGy : LocalModels.IsIntegerStep (g • y) ρ := GrowthScaleModels.FiltrationApproximation.isIntegerStep_actOn ly g
    have Dg : A.D (g • y) = A.D y := A.D_modularAction g compatibility_of_successive_data
    have hActiveGy : S.ActiveKeysBounded (g • y) := ⟨fg, hStepGy.mono hRhoLeWidth, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hActiveGy
    have hb := hΦ.box y (g • y) low hActiveGy
    have hi := hΦ.inv g y hoff low
    have hStepBox : LocalModels.IsIntegerStep (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box hStepGy
    have hDBoxLe : A.D (y ⊞₂ g • y) ≤ 2 * D + S.sizeLogCost := by linarith
    have hTwoENonneg : 0 ≤ 2 * e + S.translateWitt := by linarith
    have hSqrtTwoDeltaNonneg : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.levelBounds3 + ((j : ℝ) + 1) * S.levelBounds3 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.sizeLogCost) (√2 * δ) (2 * e + S.translateWitt) (m + S.levelBounds3)
      ⟨compatibility_of_successive_data.box fg, hStepBox, hDBoxLe⟩ hDoubleRhoBound hPowBound hgSpec hSqrtTwoDeltaNonneg hTwoENonneg hm'
    rw [sqrt_two_scale_succ] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := MetricCone.norm2 y.centerByFirstMoment
    have hY : 0 ≤ Y := MetricCone.normOf_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have hMulLe73 : (a₀ + j * a') * MetricCone.norm2 (y ⊞₂ g • y).centerByFirstMoment ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (centered_norm_box_smul_le g y) hc
    have haYNonneg : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end
