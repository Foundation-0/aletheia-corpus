import Mathlib
import ZilberPink.ModularCurves.LocalCount.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.MonomialCounts

open Finset

noncomputable abbrev mo : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem intMonomial_add (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : intMonomial v (a + b) = intMonomial v a * intMonomial v b := by
  simp only [intMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem eval_eq_sum_coeff_mul_monomial (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * intMonomial v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem span_red (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : State z δ (Sg : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : Sg => intMonomial (x u) β) ∈ Submodule.span ℂ
      (((Red z δ D).image (fun γ => fun u : Sg => intMonomial (x u) γ) : Finset (Sg → ℂ)) :
        Set (Sg → ℂ)) := by
  set V := Submodule.span ℂ
    (((Red z δ D).image (fun γ => fun u : Sg => intMonomial (x u) γ) : Finset (Sg → ℂ)) :
      Set (Sg → ℂ)) with hV
  suffices main : ∀ s : mo.syn, ∀ b : Fin 8 →₀ ℕ, mo.toSyn b = s → ∑ j, b j = D →
      (fun u : Sg => intMonomial (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ Red z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have norms_le_uniformBound : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [Red, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, hJsub, hJ⟩ := Finset.exists_subset_card_eq norms_le_uniformBound
    obtain ⟨G, hG0, hGh, hGs, hGv⟩ := hS J hJ
    set γ := mo.degree G with hγdef
    have hγ : γ ∈ G.support := (mo.degree_mem_support_iff G).mpr hG0
    have hdeg : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := hGh (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra hne
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩
      exact hj (MvPolynomial.mem_supported.mp hGs this)
    have hγb : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := hdeg γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := hJsub hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with hb₁def
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le hγb
    have hsum1 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [hdeg γ hγ] at this
      omega
    have hIH : ∀ d ∈ G.support.erase γ, (fun u : Sg => intMonomial (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have hdγ : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : mo.toSyn d < mo.toSyn γ :=
        lt_of_le_of_ne (mo.le_degree hd') (fun h => hdγ (mo.toSyn.injective h))
      refine ih (mo.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [hdeg d hd']; omega
    have hzero : ∑ d ∈ G.support, G.coeff d • (fun u : Sg => intMonomial (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        intMonomial_add]
      have := hGv u u.2
      rw [eval_eq_sum_coeff_mul_monomial] at this
      calc ∑ d ∈ G.support, G.coeff d * (intMonomial (x u) ⇑b₁ * intMonomial (x u) ⇑d)
          = intMonomial (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * intMonomial (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at hzero
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : Sg => intMonomial (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left hzero]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (hIH d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end ZilberPinkModularCurves.H.MonomialCounts

namespace ZilberPinkModularCurves.H

theorem H2_holds : H2 := by
  intro n τ Sg x z δ D _ hS
  have hle : FSp τ Sg x D 0 ∅ ≤ Submodule.span ℂ
      (((Red z δ D).image (fun γ => fun u : Sg => intMonomial (x u) γ) : Finset (Sg → ℂ)) :
        Set (Sg → ℂ)) := by
    rw [FSp, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : Sg => mono τ x β 0 (u : ℂ)) = fun u : Sg => intMonomial (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact MonomialCounts.span_red Sg x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (FSp τ Sg x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((Red z δ D).image (fun γ => fun u : Sg => intMonomial (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (Red z δ D).card := Finset.card_image_le

end ZilberPinkModularCurves.H
