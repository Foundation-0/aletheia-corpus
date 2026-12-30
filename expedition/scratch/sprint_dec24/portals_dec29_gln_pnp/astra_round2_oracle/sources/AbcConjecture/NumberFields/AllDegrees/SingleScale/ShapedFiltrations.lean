import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Moves
import AbcConjecture.NumberFields.Effective.Scale.ShapedMove
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

private theorem norm_center_renaming {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (g : GG) (z : W.M.F) :
    nrm (W.mv g z).ctr = nrm z.ctr := by
  have e : (W.mv g z).ctr = W.mv g z.ctr := by rw [Fil.ctr, W.mean_mv]; rfl
  rw [e, HCone.nrm, HCone.nrm, ← (W.isometry_mv g).dist_eq z.ctr 0, W.mv_zero]

private theorem dist_mv_le {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (g : GG) (z : W.M.F) :
    dist z (W.mv g z) ≤ 2 * nrm z.ctr := by
  have e : dist z (W.mv g z) = dist z.ctr (W.mv g z.ctr) := by
    rw [← Fil.dist_addConst z (W.mv g z) (-z.mean)]
    rfl
  have e0 : dist 0 (W.mv g z.ctr) = nrm z.ctr := by
    rw [← W.mv_zero g, (W.isometry_mv g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.ctr (W.mv g z.ctr) ≤ dist z.ctr 0 + dist 0 (W.mv g z.ctr) := dist_triangle _ _ _
    _ = 2 * nrm z.ctr := by rw [e0, two_mul]; rfl

private theorem norm_centre_reduction {A : Host} (P : A.FieldPair) (y : A.M.F) :
    nrm (A.reduceFiltration₂ P y).ctr = nrm y.ctr := by
  change nrm ((A.reduceFiltration₂ P y).addConst (-(A.reduceFiltration₂ P y).mean)) = nrm (y.addConst (-y.mean))
  rw [Host.reduceFiltration_mean, ← Host.reduceFiltration_addConst, Host.norm_reduceFiltration]

private def resHom {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem resHom_intCast {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    resHom q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hv : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hv]
  simp [resHom, Finset.sum_apply]

private theorem resHom_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : Onto ψ) : Function.Surjective (resHom q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hv⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [resHom_intCast q hψ.1, hv]
  exact funext hk

theorem shapedFiltrationLawsOf_holds : ShapedFiltrationLawsOf₂ := by
  intro hM hT hPt A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHatOff, hHatMv, hHatHom, -⟩ :=
    AbcNumberFields.E.varTop
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP hPB
    exact ⟨S.pt w a P E, fun g hg => (hPt S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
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
    · change (A.res P).mv g (u ⊞₂ u') = u ⊞₂ u'
      rw [LeveledPartitionPartyModel.mv_box]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have bx := HCone.dist_box (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') u u'
      have tri := dist_triangle (A.reduceFiltration₂ P (y ⊞₂ y')) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨Fil.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := AbcNumberFields.E.Spread.SymmetryLemma.Moves.mapVal_comp
        (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).act_length g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (Fil.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFiltration₂ P (Fil.comp φ hφ y) = Fil.comp φ hφ (A.reduceFiltration₂ P y) :=
        AbcNumberFields.E.Spread.SymmetryLemma.Moves.mapVal_comp (A.red P) (A.reduction_length P) (A.red_top_unit P) hφ
          hL.continuous y
      rw [e1]
      refine ((Fil.comp_lip hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgE := hHatOff _ (mvF g F) (app φ F) _ p p' (hHatMv _ F E p hE hloc g) hoff
    have hE' := hHatHom _ (app φ F) (fun α => variableMap₂ g (E α)) (p + p') F (resHom _ ψ) hgE
      (resHom_surjective _ hψ) fun ω => by
        rw [resHom_intCast _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => app φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hE'
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change resHom _ ψ (fun α => variableMap₂ g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          resHom _ ψ (fun α => variableMap₂ g (E α) ω) β
        refine congrArg (fun v => resHom _ ψ v β) (funext fun α => ?_)
        exact congrFun ((AbcNumberFields.E.Scale.rename_conj g h (E α)).trans (congrArg (variableMap₂ g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFiltration₂ P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration₂ P y from Host.reduceFiltration_renaming P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFiltration₂ P (g • y) = g • A.reduceFiltration₂ P y := Host.reduceFiltration_renaming P g y
    have hd' : dist (g • A.reduceFiltration₂ P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => variableMap₂ g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, variableMap₂ (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [variableMap₂] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := dist_mv_le (A.res P) g' (g • A.reduceFiltration₂ P y)
      rw [show (A.res P).mv g' (g • A.reduceFiltration₂ P y) = g' • g • A.reduceFiltration₂ P y from rfl] at hz
      have hc : nrm (g • A.reduceFiltration₂ P y).ctr = nrm y.ctr :=
        (norm_center_renaming (A.res P) g (A.reduceFiltration₂ P y)).trans (norm_centre_reduction P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFiltration₂ P y) (g' • g • A.reduceFiltration₂ P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFiltration₂ P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end AbcNumberFields.DegreeFree.Layer
