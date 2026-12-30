import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights AbcFoundations.JetTheory
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)

namespace StdRepIndependentCopy

private theorem gramDist_blockWeights {A : Host} {n : ℕ} (S : Window A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    gd S (blockWeights a a) 0 = √2 * gd S a 0 := by
  unfold gd Gam
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, blockWeights, gram]
  ring

end StdRepIndependentCopy

theorem rpDoubleOf : StdRepDoublingOf := by
  intro pairCountingLawsOf transfer representativeMoveLawsOf repBlock mildClosure A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hZ hy hc
  obtain ⟨hmild, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, hFresh, hFreshConfiguration, -, -, -, hMatch, -⟩ := AbcNumberFields.E.varTop
  choose I hI using hZ.1
  obtain ⟨V, I', hdisj, hV⟩ := hFresh (Finset.univ.biUnion I) z
  have hconf : IsConfiguration₂ (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hFreshConfiguration Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hZ (fun _ => le_rfl) (by simp [pr])
    simpa using h
  have hlocV : ∀ β, Loc (V β) := fun β => hconf.1 (.inr β)
  obtain ⟨g, hoff⟩ := hMatch Z V 0 hZ.1 hlocV (by rw [hV.2]; exact hZ.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h60 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.Q_ge]) (by norm_num)
    omega
  have laws := mildClosure K hK
  have hmild' : K.Mild c (g • y) := (laws.mv g y hmild.1).2.2.1 c hmild
  have ht := transfer K.S y (g • y) (laws.low c y hmild hQ) (laws.low c (g • y) hmild' hQ)
  refine ⟨g, V, hconf, ⟨?_, ?_⟩, StdRepIndependentCopy.gramDist_blockWeights K.S a⟩
  · have h := laws.box c c y (g • y) hmild hmild' (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (pairCountingLawsOf K.S).mono ((pairCountingLawsOf K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.lost_le_mu, hK.mu_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.RepAt P V w a (g • y) e (i * K.π) := by
        simpa using (representativeMoveLawsOf K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hZ.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := repBlock K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.tr hP hZ.1 hlocV hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.tr_le_one])⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
