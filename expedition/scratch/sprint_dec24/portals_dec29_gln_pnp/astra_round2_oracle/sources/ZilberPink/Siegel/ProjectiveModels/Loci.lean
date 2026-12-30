import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F
open MvPolynomial

section
variable {κ : Type}

private theorem eval_smul_of_isHomogeneous {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem coeff_map_intCast_mem_range (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem eval_eq_zero_of_mem_relOver {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ relOver K x) : eval x Q = 0 := by
  have hle : relOver K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem algebraicClosure_le_of_isAlgClosed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    Qb ≤ K := by
  intro z hz
  have hzQ : z ∈ algebraicClosure ℚ ℂ := hz
  have hzK : IsIntegral K z := (mem_algebraicClosure_iff'.mp hzQ).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hzK))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem eq_smul_rat {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • rat θ c₀ τ := by
  funext c
  simp [rat, mul_div_cancel₀ _ h]

private theorem eval_rat_eq_zero {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (rat θ c₀ τ) F = 0 := by
  rw [eq_smul_rat h, eval_smul_of_isHomogeneous hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem eval_eq_zero_of_eval_rat {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (rat θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [eq_smul_rat h, eval_smul_of_isHomogeneous hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem exists_generic_point (hK2 : K2) (hG : GenericPointExists) (hM : Model X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : Subvariety X (fm θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ loc X θ K p := by
  have hWX : W ⊆ X := by
    obtain ⟨⟨T₀, -, hWeq⟩, -⟩ := hW
    rw [hWeq]
    exact fun τ h => h.1
  obtain ⟨τ₀, hτ₀⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (hWX hτ₀))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, hhz, T, hT, hTP⟩ := hB W hW ⟨τ₀, hτ₀, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (aff θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have hxT : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine hTP (hgen _ (fun m => Or.inr ?_) ?_)
    · have hmap : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [hmap]
      exact coeff_map_intCast_mem_range _ m
    · simp only [map_prod, eval_X]
      exact h0
  have hXW : aff θ c₀ X ≤ aff θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨hWX h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ hXW).1 x hx ⟨T, hT, hxT⟩
  rw [hhz] at hp
  refine ⟨p, hp, fun σ hσ => ⟨hWX hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, hFK, rfl⟩ hfp
  have hFx : eval x F = 0 := hpx ▸ eval_rat_eq_zero hpc hF hfp
  rw [← hhz] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (hFK m)) hFx) k hF

private theorem locus_of_isAlgClosed (hK1 : K1) (hK2 : K2) (hKR : KrullDimensionRank) (hP1 : P1)
    (hM : Model X θ 𝒯) (hX : DefOver θ Qb X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    Subvariety X (fm θ) (loc X θ K p) ∧ aff θ c₀ (loc X θ K p) = relOver K (rat θ c₀ p) ∧
      ∀ r, r ≤ dim X (fm θ) (loc X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (rat θ c₀ p ∘ j) := by
  have hprime : (relOver K (rat θ c₀ p)).IsPrime := (hP1 κ K (rat θ c₀ p)).1 hK
  have hone : rat θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ relOver K (rat θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [hone]⟩
    have hmap : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := hmap ▸ coeff_map_intCast_mem_range (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have hzEq : hz X θ (relOver K (rat θ c₀ p)) = loc X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, hFK, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨hFK, eval_rat_eq_zero hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k hQk => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (rat θ c₀ p)).2.1 Q hQ k hQk)
      · rintro F ⟨hF, hFK, hFx⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, hFK, rfl⟩ (eval_eq_zero_of_eval_rat hc₀ hF hFx)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ relOver K (rat θ c₀ p) := by
    obtain ⟨T, hT, hTne⟩ := hM.chi p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := eval_eq_zero_of_mem_relOver hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have hxi' : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp hTne i hi ((div_eq_zero_iff.mp hxi').resolve_right hc₀)
  have hXle : aff θ c₀ X ≤ relOver K (rat θ c₀ p) := by
    intro Q hQ
    have hQv : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (rat θ c₀ τ) Q = 0 := fun τ hτ hτc =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, hτc⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have hHy : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have hHX : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases hτc : θ τ c₀ = 0
      · simp [H, hτc]
      · exact eval_eq_zero_of_eval_rat hτc hH
          ((hHy (rat θ c₀ τ) (div_self hτc)).trans (hQv τ hτ hτc))
    have hHmem : H ∈ relOver K (rat θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ relOver K (rat θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH hHX)
      · rintro F ⟨hF, hFQb, hFX⟩
        exact Ideal.subset_span ⟨fun m => algebraicClosure_le_of_isAlgClosed K hK (hFQb m),
          eval_rat_eq_zero hc₀ hF (hFX p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have hmk : Ideal.Quotient.mk (relOver K (rat θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have hHQ : Ideal.Quotient.mk (relOver K (rat θ c₀ p)) H =
        Ideal.Quotient.mk (relOver K (rat θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hmk]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hHmem ⊢
    rw [← hHQ]
    exact hHmem
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hsv, isAffineOpen_coverInter⟩ := (hC _ hXle).2 hprime hT
  rw [hzEq] at hsv isAffineOpen_coverInter
  refine ⟨hsv, isAffineOpen_coverInter, fun r => ?_⟩
  rw [(hKR A κ X θ 𝒯 hM).2 _ c₀ hsv ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, isAffineOpen_coverInter,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (rat θ c₀ p)).2.2 r j

end
end SiegelZilberPink.F

theorem SiegelZilberPink.F.P2_of : SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.P1 → SiegelZilberPink.F.GenericPointExists → SiegelZilberPink.F.P2 := by
  intro hK1 hK2 hKR hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => exists_generic_point hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(locus_of_isAlgClosed hK1 hK2 hKR hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (locus_of_isAlgClosed hK1 hK2 hKR hP1 hM hX K hK hp hc₁).2⟩
