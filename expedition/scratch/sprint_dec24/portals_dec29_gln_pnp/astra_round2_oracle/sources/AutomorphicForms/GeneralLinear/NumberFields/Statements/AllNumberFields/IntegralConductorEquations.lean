import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

theorem hasEquation {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (M : Model) (w : CompletedRiemannHypothesisSystems K) (pr : EpsilonFactors₂.Product K) (eq : EpsilonFactors₂.Equal K M.fam) {γ : Sys K} (wa : IsWeaklyAutomorphic γ) :
    ModelCorollaries.Statement.HasEquation γ := by
  have api := ((liftingCondition M).rules K).1
  obtain ⟨Y, h, c⟩ := api.full γ wa
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y _ h.2
  obtain ⟨T, b, μ, N, ε, Λ, m, h3, h4, h5, h6, h7, -, h9⟩ := w γ L wa hL
  obtain ⟨-, -, e, -⟩ := (pr Y γ h).2.2 μ N ε ⟨⟨_, fun v => ⟨(c v).1, fun z hz => ⟨by
    obtain ⟨_, _, -, -, po⟩ := api.ex γ wa v
    rintro rfl
    simpa [hz] using po 0, b v z hz⟩⟩⟩, h3, h4, h5, T, Λ, h6, h7, fun s hs => h9 s (by linarith)⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∏ᶠ v, q v ^ EpsilonFactors₂.cond Y v = k := finprod_induction (fun x : ℝ => ∃ k : ℕ, x = k) ⟨1, by simp⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by simp [ha, hb]⟩) fun v => by
        obtain ⟨p, t, ht⟩ := ((liftingCondition M).named K).1 v
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (eq Y γ h p t v ht).1
        exact ⟨Ideal.absNorm v.asIdeal ^ j, by simp [hj, q]⟩
    exact ⟨(discr K).natAbs ^ Y.rank * k, by simp [e, hk]⟩
  have cL : ∀ τ, (L τ).card = Y.rank := fun τ => by
    obtain ⟨Y', s, i⟩ := hL
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, a, a'⟩ := (h.2.and s).exists
    obtain ⟨l, hl, e⟩ := i τ
    rw [← AsaiFrobeniusLemmas.card a, AsaiFrobeniusLemmas.card a', e]
    simp [RealIsobaricSum.rank, Multiset.card_sum, Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (hl _)]
  let P (s : ℂ) : ℂ := (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod
  have dP : Differentiable ℂ P := by
    unfold P
    clear h9 P
    induction T using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih => simp only [Multiset.map_cons, Multiset.prod_cons]; fun_prop
  refine ⟨Y.rank, fun v => lr γ v + Multiset.replicate (Y.rank - (lr γ v).card) 0, μ, n, fun s => Λ s / P s, h.2.mono fun v a => ?_, fun v => ?_, ?_, by exact_mod_cast h4,
    fun s hs => ?_, fun s => (h6.analyticAt s).meromorphicAt.div (dP.analyticAt s).meromorphicAt, ε, .of_forall fun s => ?_⟩
  · simp [(api.sat Y γ h).2 v _ a, AsaiFrobeniusLemmas.card a]
  · simp [(c v).1]
  · have := congrArg Multiset.card m
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_sum, cL, Finset.sum_const, Finset.card_univ, smul_eq_mul, Embeddings.card K ℂ] at this
    omega
  · have f : ∀ v, ModelCorollaries.Statement.factor v (lr γ v + Multiset.replicate (Y.rank - (lr γ v).card) 0) s = (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹ := fun v => by
      simp [ModelCorollaries.Statement.factor, eulerFactorPolynomial, qs, q]
    have g : (μ.map fun x => Gammaℝ (s + x)).prod ≠ 0 := Multiset.prod_ne_zero fun z => by
      obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 z
      exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h3 x hx]) e
    have n0 : (n : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.2 (.inl (by exact_mod_cast h4.ne'))
    rw [tprod_congr f, (h9 s (by linarith)).tprod_eq, Multiset.prod_map_inv, ofReal_natCast]
    field_simp
    rfl
  · have : conj (P (1 - conj s)) = P s := by
      rw [map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun τ _ => by simp; ring)
    simp only [map_div₀, this]
    rw [h7 s, mul_div_assoc]

end GeneralLinearForms.MainTheorems₃
