import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.InducedTraces
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.ClosedSubfamilies
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.AdelicSubfamilies
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.CuspidalFunctions
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.SatakeParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.EigenformParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.ConjugatesAndTwists
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.SplitQuadraticFields

open NumberField Filter RamanujanSelberg AutomorphicGLn.Statement
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
namespace Known
variable {k : Type} [Field k] [NumberField k]

theorem splits (d : Module.finrank ℚ k = 2) {p : Pl ℚ} (h : quadChar k (ResidueFieldSize p) = 1) : Splits k p := by
  obtain ⟨T, hT, s, e, -⟩ := Main.Top.s_GodementJacquet_St_fib ℚ k p
  have c : (R.IndP.T k p).card = 2 := by
    have := R.IndP.card_T (k := k) p
    rw [h, one_add_one_eq_two] at this
    exact_mod_cast this
  have c' : 2 ≤ T.card := c ▸ Finset.card_le_card fun w hw => (hT w).2 (R.IndP.under_eq (R.IndP.mem_T.1 hw))
  have o : ∀ w ∈ T, 1 ≤ w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ) := fun w hw =>
    Nat.mul_pos (e w hw) (have := w.isPrime; Ideal.inertiaDeg_pos w.asIdeal (𝓞 ℚ))
  have := (Finset.sum_eq_sum_iff_of_le o).1 (le_antisymm (Finset.sum_le_sum o) (by rw [s, d]; simpa using c'))
  exact fun w hw => mul_eq_one.1 (this w ((hT w).2 hw)).symm

end Known

theorem s_known : St_known := by
  intro pre H L _ _ Θ hE γ h
  refine ⟨2, ∅, fun P _ => ?_⟩
  obtain ⟨k, _, _, q, hk, -⟩ := AutomorphicGLn.Converse.Rational.exists_field (P.sup fun p => ResidueFieldSize p)
  refine ⟨k, _, _, q.1.le, fun p hp => Known.splits q.1 (hk _ (Finset.le_sup (f := fun p : Pl ℚ => ResidueFieldSize p) hp) (R.IndP.prime_placeNorm_rat p)).2, ?_⟩
  obtain ⟨F, hP, V, hV⟩ := H k
  have known : (R.sub F fun σ => R.Eig (F.α σ)).SatisfiesClassicalTheorems :=
    ⟨R.sequenceTheoremsPassToClosedSubfamily_holds _ _ _ (R.s_cl _) hP, _, R.adelicHypothesesRestrictToSubfamily_holds _ _ V _ (R.s_vec R.s_cusp R.s_sat _ _ V hP hV) hV⟩
  obtain ⟨l, -, hl⟩ := FormsAsCovers.Close.exists_forms hE known ((pre L Θ hE).restrict k γ h)
  exact A.Ind.weakAutomorphic_of_sum ⟨l.map fun σ => F.α σ.1, fun c hc => by
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hc
    exact σ.2, hl.mono fun v h => by rw [Multiset.bind_map]; exact h⟩

end GeneralLinearForms.Descent
