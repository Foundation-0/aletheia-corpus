import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RealSpan
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.SpecialDomains
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def cmWith (t : Mat g ℚ) : Set (Pt g) :=
  {τ | τ ∈ siegel g ∧ ∀ A : Mat g ℚ, IsSymplecticLie A → A * t = t * A → cx τ * toR A = toR A * cx τ}

private lemma exists_centre (t : Mat g ℚ) (ht : IsSymplecticLie t) : ∃ 𝔠 : Lie g, ∀ τ ∈ cmWith t,
    Nor 𝔠 τ ∧ cx τ ∈ rs 𝔠 ∧ rs 𝔠 ⊓ anti τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, h𝔰, hr𝔰⟩, -, hz, -⟩ := L4_holds g
  obtain ⟨𝔷₁, h𝔷₁, hr𝔷₁⟩ := hz {t}
  obtain ⟨𝔷₂, -, hr𝔷₂⟩ := hz {B | IsSymplecticLie B ∧ B * t = t * B}
  refine ⟨sInf {𝔷₁, 𝔷₂, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({𝔷₁, 𝔷₂, 𝔰} : Set (Lie g)) → IsSymplecticLie A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(h𝔰 A).1 hA.2.2, (h𝔷₁ A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ rs (sInf ({𝔷₁, 𝔷₂, 𝔰} : Set (Lie g))), cx τ * Y = Y * cx τ := by
    intro Y hY
    have hle : rs (sInf ({𝔷₁, 𝔷₂, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (cx τ) - LinearMap.mulRight ℝ (cx τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, hAt⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs hAt
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have hJ := ((L1_holds g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro h𝔥
    rcases h𝔥 with h | h | h
    · rw [h, hr𝔷₁]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, hr𝔷₂]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, hr𝔰]
      exact hJ.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨hYc, hYa⟩ := Submodule.mem_inf.mp hY
    have hsum : cx τ * Y + Y * cx τ = 0 := by
      simpa only [anti, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using hYa
    rw [← hcomm Y hYc, ← two_smul ℝ] at hsum
    have h0 : cx τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(cx τ * cx τ) * Y := by rw [hJ.1, neg_neg, Matrix.one_mul]
      _ = -(cx τ * (cx τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem cmPointsCountable_holds : CMPointsCountable := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : Pt g | IsCMPoint₂ τ} ⊆ ⋃ t : Mat g ℚ, {τ | IsSymplecticLie t ∧ τ ∈ cmWith t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (Mat g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, h𝔠⟩ := exists_centre t ht
    obtain ⟨hnor, hcx, hbot⟩ := h𝔠 τ hτ
    obtain ⟨hnor0, hyp509, -⟩ := (specialDomainsAdmissible_holds g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := L9_holds g 𝔠 τ hnor
    have hsubset : ws 𝔠 τ ⊆ ws ⊥ τ := (h4 ⊥ hnor0).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ ws 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (h𝔠 τ' hτ').2.1 hcx⟩
    have := hsubset hmem
    rw [hyp509, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, h𝔠⟩ := exists_centre t ht
    obtain ⟨-, hcx, hbot⟩ := h𝔠 τ ⟨hs, hτ⟩
    have hmt : mt τ ≤ 𝔠 := ((L4_holds g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : rs (mt τ) ≤ rs 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : rs (mt τ) ⊓ anti τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd md
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end SiegelZilberPink
