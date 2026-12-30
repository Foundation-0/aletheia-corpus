import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic
import AbcConjecture.NumberFields.Effective.SymmetryLemma.IndependentCopies
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Doubling

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone

namespace SymDoubleStage

theorem low_mv {A : Host} {n : ℕ} (S : Window A n) {y : A.M.F} (hy : S.Low y) (g : GG) :
    S.Low (g • y) :=
  ⟨hy.1.mv g, TameOperations.intLab_mv hy.2.1 g, (A.D_mv g hy.1).trans_le hy.2.2⟩

end SymDoubleStage

open SymDoubleStage in
theorem symDoubleOf : SymDoubleOf := by
  classical
  intro hM hT hSD A n S I y δ e m hLow hSym
  have hK := hM S
  have hmv : ∀ (P : A.FieldPair) (k : GG), A.reduceFiltration₂ P (k • y) = k • A.reduceFiltration₂ P y := fun P k => A.reduceFiltration_renaming P k y
  refine ⟨?_, fun hroom h => ?_⟩
  · obtain ⟨B1, hB1, h1⟩ := hSym
    obtain ⟨N₀, hN₀⟩ := AbcNumberFields.E.Spread.SymmetryLemma.Double.cover S.W (fun P J => P ∉ B1 →
        ∃ (Γ : Type) (V : NameSampleSpace → Γ) (w : (A.res P).M.F), DependsOn V (J : Set Name) ∧
        Indep V (JetTheory.CoordinateRestriction₂ I) ∧
        (∀ h : GG, variableMap₂ h V = V → h • w = w) ∧ (∀ g : GG, Indep (variableMap₂ g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.reduceFiltration₂ P y) w ≤ e)
      (fun P J J' hJ hq hP => by
        obtain ⟨Γ, V, w, hE, hrest⟩ := hq hP
        exact ⟨Γ, V, w, AbcNumberFields.E.Spread.SymmetryLemma.Double.dep_mono hE hJ, hrest⟩)
      (fun P hP => by
        by_cases hPB : P ∈ B1
        · exact ⟨∅, fun h => absurd hPB h⟩
        · obtain ⟨Γ, V, w, hInd, hrest⟩ := h1 P hP hPB
          obtain ⟨J, hJ⟩ := hInd.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJ, hInd, hrest⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := JetTheory.exists_exchange_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hOff : AbcNumberFields.E.Spread.FixesNamesIn I g := ⟨(I ∪ N₀) \ I ∪ K', hd1, (JetTheory.ExchangesNames.renaming hEx).1⟩
    refine ⟨g, hOff, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) hLow (low_mv S hLow g)
    have hSymN : S.Most m fun P => ∃ (Γ : Type) (V : NameSampleSpace → Γ) (w : (A.res P).M.F),
        DependsOn V (N₀ : Set Name) ∧ Indep V (JetTheory.CoordinateRestriction₂ I) ∧
        (∀ h : GG, variableMap₂ h V = V → h • w = w) ∧
        (∀ g : GG, Indep (variableMap₂ g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFiltration₂ P y) w ≤ e :=
      ⟨B1, hB1, fun P hP hPB => hN₀ P hP hPB⟩
    refine hK.mono (hK.and hSymN hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, hEN, hInd, hfix, hmove, hdist⟩, -, h2b, -⟩ := hQ
    rw [hmv Q g] at h2b
    have hEN' : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset Name) : Set Name) :=
      AbcNumberFields.E.Spread.SymmetryLemma.Double.dep_mono hEN (Finset.subset_union_right.trans hsub)
    have hXg := AbcNumberFields.E.Spread.SymmetryLemma.Indep.exchIndep V I ((I ∪ N₀) \ I) K' g hd1 hd2 hEN' hEx hInd
    refine ⟨Γ × Γ, JetTheory.pair (variableMap₂ g V) V, w ⊞₂ g • w, hXg.2, fun h hh => ?_,
      fun g' => (hSD (A.res Q) V w δ hInd.1 hfix hmove).2 g g' hXg.1, ?_⟩
    · have hA : variableMap₂ h (variableMap₂ g V) = variableMap₂ g V := congrArg (fun F : NameSampleSpace → Γ × Γ => fun ω => (F ω).1) hh
      have hB : variableMap₂ h V = V := congrArg (fun F : NameSampleSpace → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hgw : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change variableMap₂ g⁻¹ (variableMap₂ h (variableMap₂ g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := LeveledPartitionPartyModel.mv_box (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hgw]
    · have hbox := HCone.dist_box (A.reduceFiltration₂ Q y) (g • A.reduceFiltration₂ Q y) w (g • w)
      have b1 := _root_.dist_smul g (A.reduceFiltration₂ Q y) w
      have tri := dist_triangle (A.reduceFiltration₂ Q (y ⊞₂ g • y)) (A.reduceFiltration₂ Q y ⊞₂ g • A.reduceFiltration₂ Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) hLow (low_mv S hLow h)
    obtain ⟨P, hPW, ⟨Γ, V, x, hInd, hfix, hmove, hdist⟩, -, -, hyd, -⟩ :=
      hK.exist (hK.and hSym hTr) hroom
    rw [hmv P h] at hyd
    have hx := (hSD (A.res P) V x δ hInd.1 hfix hmove).1 h
    have a1 := dist_triangle4 (A.reduceFiltration₂ P y) x (h • x) (h • A.reduceFiltration₂ P y)
    have b1 := _root_.dist_smul h x (A.reduceFiltration₂ P y)
    have b2 := dist_comm x (A.reduceFiltration₂ P y)
    linarith

end AbcNumberFields.DegreeFree.Layer
