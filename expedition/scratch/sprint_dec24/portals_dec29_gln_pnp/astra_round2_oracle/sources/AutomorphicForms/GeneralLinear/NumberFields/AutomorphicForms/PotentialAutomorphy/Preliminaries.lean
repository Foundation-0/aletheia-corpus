import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesAtOnePrime
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

theorem s_pre : St_pre := by
  intro L _ _ Θ hE
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  have chr : ∀ (E : Type) [Field E] [NumberField E] (e : Pl E → ℂ), Chr e → LanglandsGroupTheory.Represents Θ (ch e) := fun E _ _ e he => by
    obtain ⟨χ, hχ⟩ := (allFieldsUnramifiedCharacterRules_holds E).idele e he
    have h : LanglandsGroupTheory.Represents Θ fun v : Pl E => ({charAt v χ} : Multiset ℂ) := hE.character Θ ⟨χ, rfl⟩
    exact h.congr (.of_forall fun v => by rw [hχ]; rfl)
  refine ⟨fun E _ _ => ⟨level hA (Λ E)⟩, ⟨level hA (Λ ℚ), Local.s_sub (Local.slicesOverRationalsImplication_holds Local.s_one) L Z Θ N hE hA ℚ (Λ ℚ)⟩, chr ℚ _ (allFieldsUnramifiedCharacterRules_holds ℚ).one,
    fun _ _ _ _ _ a e => a.congr e, fun E _ _ r c h => ?_, fun E _ _ α e a he => ?_, fun K _ _ α a => ?_, fun K _ _ γ h => ?_⟩
  · exact Finset.sum_induction c _ (fun _ _ a b => a.add b) ⟨Z, N, Λ E, 0, 1, .of_forall fun v u _ => by simp⟩ fun i _ => h i
  · have h : LanglandsGroupTheory.Represents Θ fun v => tensor (α v) (ch e v) := a.tensor (chr E e he)
    refine h.congr (.of_forall fun v => ?_)
    simp [multiset_tensor_eq_ten, ten, tw, ch, Multiset.bind_singleton]
  · have d := degs K
    refine a.induce ((d.evP _ (indM K α α (spl K _ (level hA (Λ K)) α a).1).2.2).mono fun p hp w hw => ?_)
    replace hw := Maass.Legs.mem_primesAbove.1 hw
    refine ⟨fun h0 => by simpa using hp w hw 0 h0, fun x => ?_⟩
    have : {v : Pl K | v.under (𝓞 ℚ) = w} = Maass.Legs.primesAbove K p := Set.ext fun v => (Maass.Legs.mem_primesAbove.trans (d.mem p w hw v)).symm
    change ((inductionToRat α w).map fun z => 1 - z * x).prod = ∏ v ∈ Maass.Legs.primesAbove K p, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
    rw [inductionToRat, WhittakerExponentBound.ind, this, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, ← (d.deg v).1]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => prod_nthRoots ?_ z x)
    rw [primeDegreeK, ArithmeticFunction.cardFactors_pos_iff_one_lt]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  · refine h.restrict (Λ K) (.of_forall fun p w hw v hv => ?_)
    change res K γ v = (γ w).map (· ^ primeDegreeK v)
    rw [res, ((degs K).mem p w (Maass.Legs.mem_primesAbove.1 hw) v).1 (Maass.Legs.mem_primesAbove.1 hv), ((degs K).deg v).1]

end GeneralLinearForms.Descent
