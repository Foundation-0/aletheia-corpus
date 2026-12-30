import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.AxSchanuel.LieSubalgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

theorem all_of_basis (P : (Fin 3 → ℚ) → Prop) (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact hadd _ _ (hadd _ _ (hsmul _ _ h0) (hsmul _ _ h1)) (hsmul _ _ h2)

theorem bracket_zero_right (p : Fin 3 → ℚ) : br p 0 = 0 := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_zero_left (p : Fin 3 → ℚ) : br 0 p = 0 := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_e0_e1_eq_e0 : br ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem half_smul_bracket_e0_e2_eq_e1 : (1 / 2 : ℚ) • br ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_basis_two_one : (-1 : ℚ) • br ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_basis_two_zero : (-1 / 2 : ℚ) • br ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem ideal_all (P : (Fin 3 → ℚ) → Prop) (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (t : ℚ) p, P p → P (t • p)) (hbr : ∀ r p, P p → P (br r p)) (p : Fin 3 → ℚ)
    (hp : P p) (hne : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hne; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hsmul _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • br ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [br, h1, h2]
        rw [← e]; exact hsmul _ _ (hbr _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • br ![1, 0, 0] (br ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [br]; field_simp
      rw [← e]; exact hsmul _ _ (hbr _ _ (hbr _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← bracket_basis_two_zero]; exact hsmul _ _ (hbr _ _ he0)
  have he2 : P ![0, 0, 1] := by
    rw [← bracket_basis_two_one]; exact hsmul _ _ (hbr _ _ he1)
  exact all_of_basis P hadd hsmul he0 he1 he2

theorem four_a : I4a := by
  intro J hJ hne
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [eq_top_iff]
  intro q _
  exact ideal_all (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) hJ p hp hp0 q

end LieBracketBasis

theorem I4a_holds : I4a := LieBracketBasis.four_a

end ZilberPinkModularCurves.I

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

theorem pderiv_deg {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem eq_C_of_pderiv {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem ideal_zero {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction hdeg : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra hne
      exact hne (ih _ (hdeg ▸ pderiv_deg b Q hne) _ rfl (hd Q hQ b))
    have e := eq_C_of_pderiv Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem four_b (h3b : I3b) : I4b := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, hadd, hsmul, hbrT⟩ := h3b n X.α0 X.S0
  have stepA : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ gLie X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨ξ0, hξ0, hξ0a, hξ0b⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have hξ0a' : ξ0 a = 0 := hξ0a
    have hξ0b' : ξ0 b ≠ 0 := hξ0b
    refine ideal_all (fun q => ∃ ξ ∈ gLie X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (ξ0 b)
      ⟨ξ0, hξ0, hξ0a', rfl⟩ hξ0b'
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨ξ', hξ', ha', hb'⟩
      exact ⟨ξ + ξ', hadd _ hξ _ hξ', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, hsmul t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, hηb⟩ := hsurj b.1 b.2 r
      have hηb' : η b = r := hηb
      refine ⟨brT η ξ, hbrT _ hη _ hξ, ?_, ?_⟩
      · simp only [brT, ha, bracket_zero_right]
      · simp only [brT, hb, hηb']
  have stepB : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ gLie X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A haA ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have hbA : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ gLie X.α0 X.S0, ξ b = br r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, hηb, hηA⟩ := ih b hbA r
        obtain ⟨ζ, hζ, hζa, hζb⟩ := stepA a b (Ne.symm hba) s
        refine ⟨brT η ζ, hbrT _ hη _ hζ, by simp only [brT, hηb, hζb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [brT, hζa, bracket_zero_right]
        · simp only [brT, hηA x hx, bracket_zero_left]
      refine all_of_basis (fun q => ∃ ξ ∈ gLie X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨ξ', hξ', hb1', hb2'⟩
        exact ⟨ξ + ξ', hadd _ hξ _ hξ', by simp [hb1, hb1'],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, hsmul t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans bracket_e0_e1_eq_e0, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, hsmul _ _ hξ, by rw [Pi.smul_apply, hb1, half_smul_bracket_e0_e2_eq_e1],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, hsmul _ _ hξ, by rw [Pi.smul_apply, hb1, bracket_basis_two_one],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have hder : ∀ b : X.S0, ∃ ξ ∈ gLie X.α0 X.S0, der ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := stepB (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [der, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [vecPoly]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [vecPoly]
  have hd : ∀ Q ∈ Iα X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ Iα X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := hder b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ Iα X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact ideal_zero _ hd hc Q hQ

theorem four_c (h3b : I3b) : I4c := by
  intro n X hsurj i hi k hk _ hker
  classical
  obtain ⟨_, hadd, hsmul, hbrT⟩ := h3b n X.α0 X.S0
  have hsub : ∀ ξ ∈ gLie X.α0 X.S0, ∀ ξ' ∈ gLie X.α0 X.S0, ξ - ξ' ∈ gLie X.α0 X.S0 := by
    intro ξ hξ ξ' hξ'
    have := hadd ξ hξ _ (hsmul (-1) ξ' hξ')
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ gLie X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := hker _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (hadd _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (hsmul t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have hsurjL : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, hξk⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, hξk]⟩
  have hinjL : Function.Injective L := LinearMap.injective_iff_surjective.mpr hsurjL
  have hbij : Function.Bijective L := ⟨hinjL, hsurjL⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hbrT _ (hFg p) _ (hFg r))
    simp only [brT, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end LieBracketBasis

theorem I4b_holds : I4b := LieBracketBasis.four_b lieSubalgebra_holds

theorem I4c_holds : I4c := LieBracketBasis.four_c lieSubalgebra_holds

end ZilberPinkModularCurves.I
