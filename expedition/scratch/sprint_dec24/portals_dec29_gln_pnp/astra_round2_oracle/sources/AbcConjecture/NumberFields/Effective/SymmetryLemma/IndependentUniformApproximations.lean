import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread.SymmetryLemma.UniformApproximation
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Spread

theorem hatOffIndep (hV : VarTop) : HatOffIndep := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHatMv, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p hVI hII' hE₀
  obtain ⟨⟨J, hJ⟩, -⟩ := hE₀.1
  obtain ⟨g, K, hK, hex⟩ := JetTheory.exists_exchange_disjoint (J \ I') (I ∪ I')
  have hren := (JetTheory.ExchangesNames.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : mvF g V = V := funext fun α => JetTheory.Renaming.varMove_eq_of_disjoint hren hdisj (hVI α)
  have hhat := hHatMv q V E₀ p hE₀ (fun α => ⟨I', hVI α⟩) g
  rw [hfix] at hhat
  refine ⟨fun α => variableMap₂ g (E₀ α), hhat, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset Name)) : Set Name) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJ
  have hJd : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hxI' := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hxI'
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hxI'))
  have hdep : DependsOn (fun ω α => variableMap₂ g (E₀ α) ω) (((J ∩ I' ∪ K : Finset Name)) : Set Name) :=
    JetTheory.ExchangesNames.dependsOn hex hJd hJ'
  refine JetTheory.indep_of_disjoint hdep (JetTheory.FreshCopies.coordinateRestriction_dependsOn I) ?_
  rw [Finset.disjoint_left] at hK hII' ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hII' hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem shapedSym (hW : SetupLemmas) : ShapedSym := by
  obtain ⟨-, -, -, -, -, -, -, hMono, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine hMono S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => variableMap₂ g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : variableMap₂ (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc variableMap₂ (g * h * g⁻¹) (fun ω α => E α ω) = variableMap₂ g (variableMap₂ h (variableMap₂ g⁻¹ (fun ω α => E α ω))) := rfl
        _ = variableMap₂ g (variableMap₂ g⁻¹ (fun ω α => E α ω)) := congrArg (variableMap₂ g) hh
        _ = variableMap₂ (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y := Arith.reduceFil_move P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem shapedMono (hW : SetupLemmas) : ShapedMono := by
  obtain ⟨-, -, -, -, -, -, -, hMono, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine hMono S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem hatOffIndep_of : HatOffIndep_of := fun hV _ => hatOffIndep hV
theorem shapedSym_of : ShapedSym_of := fun _ hW => shapedSym hW
theorem shapedMono_of : ShapedMono_of := fun _ hW => shapedMono hW

end AbcNumberFields.E.Spread.SymmetryLemma.UniformApproximation
