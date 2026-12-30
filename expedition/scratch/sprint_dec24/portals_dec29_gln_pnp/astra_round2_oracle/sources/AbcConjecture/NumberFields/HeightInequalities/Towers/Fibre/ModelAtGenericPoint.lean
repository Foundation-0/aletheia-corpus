module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws AbcNumberFields.V.Four AbcNumberFields.V.Taylor AbcNumberFields.V.FrameModel
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

namespace ModelAtGenericPoint

theorem evalAt_eq_aeval' {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem evalRoot_optionEquivLeft {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalRoot c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalRoot, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [evalAt]
  | add p q hp hq => simp [evalRoot, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalRoot, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, evalAt_eq_aeval']


theorem aeval_mul_of_isHomogeneous {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P = d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def homogenization {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aeval_homogenization {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ} (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (homogenization Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [homogenization, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aeval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem bounded_homogeneousComponent {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded g Q) (k : ℕ) :
    Bounded g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem bounded_homogenization {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded g Q) :
    Bounded (3 * g + 1) (homogenization Q g) := by
  have h := bounded_sum (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) : MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => bounded_mono (by omega)
      (bounded_mul (bounded_pow (bounded_X none) (g - k)) (bounded_rename (bounded_homogeneousComponent hQ k) some))
  rw [Finset.card_range] at h
  exact bounded_mono (by omega) h

theorem evalAt_eq_zero_of_independent {F K S γ ι : Type} [Field F] [Field K] [Algebra F K] [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : Satisfies (relations c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalAt (algebraMap F K ∘ c) t f = 0) : evalAt c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      evalAt a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (evalAt a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [evalAt, ψ]
      · cases i <;> simp [evalAt, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have hmap : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have hmap' : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) hmap
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) hmap'
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_symm_optionEquivLeft {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = evalRoot c x Θ p := by
  rw [← evalRoot_optionEquivLeft, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) = evalAt c x p := by
  rw [aeval_rename, evalAt_eq_aeval']
  rfl

theorem bounded_symm_optionEquivLeft {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : BoundedPoly N p) :
    Bounded (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  bounded_of_boundedPoly (by rwa [AlgEquiv.apply_symm_apply])

theorem boundedPoly_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : BoundedPoly g W) :
    BoundedPoly (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact bounded_zero _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact bounded_mul (hW.2 (k + 1)) (bounded_C (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem evalRoot_derivative_ne_zero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K) (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hWm : W.Monic) (hW : evalRoot c x ϑ W = 0)
    (hmin : IsMinimal c x ϑ W) : evalRoot c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [hWm.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalRoot] at hW
  have := hmin _ (Polynomial.degree_derivative_lt hWm.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), hWm.coeff_natDegree] at this
  simp [evalAt] at this
  exact_mod_cast this

theorem thousand_mul_succ_sq_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ fair a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem exists_denominator {G : ℕ → ℕ} (inverse : InverseInRoot G) {K γ : Type} {s N : ℕ} [Field K] (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hWm : W.Monic) (hW : BoundedPoly N W)
    (hWϑ : evalRoot c t ϑ W = 0) (hmin : IsMinimal c t ϑ W) {y : K} {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded N b₁) (h₂ : Bounded N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded (G N) D ∧
      Bounded (2 * G N + 1 + N) P ∧ evalAt c t D ≠ 0 ∧
      evalAt c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hq0, hqe⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) hWm hW
    (boundedPoly_optionEquivLeft h₂) hWϑ hmin (by rwa [evalRoot_optionEquivLeft])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq, bounded_mul (bounded_symm_optionEquivLeft hb') h₁, hq0, ?_⟩
  rw [map_mul, aeval_symm_optionEquivLeft, hqe, evalRoot_optionEquivLeft, mul_assoc, hy]

def clearing {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) → MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l => (optionEquivLeft ℤ _).symm (A l))

theorem clearing_spec {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K) (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : BoundedPoly g B) (hA : ∀ l, BoundedPoly g (A l))
    (hBA : ∀ l, evalRoot c t ϑ B * x l = evalRoot c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded g Q) :
    Bounded (10 * (g + 1) ^ 2) (aeval (clearing B A) (homogenization Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (clearing B A) (homogenization Q g)) =
        evalRoot c t ϑ B ^ g * evalAt c x Q := by
  constructor
  · refine bounded_mono ?_ (bounded_aeval (bounded_homogenization hQ) _ (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact bounded_mono (by omega) (bounded_symm_optionEquivLeft hB)
    · exact bounded_mono (by omega) (bounded_mul (bounded_symm_optionEquivLeft hB) (bounded_X _))
    · exact bounded_mono (by omega) (bounded_symm_optionEquivLeft (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (clearing B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalRoot c t ϑ B) fun i => evalRoot c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_symm_optionEquivLeft c t ϑ B
      · simp only [clearing, Option.elim_some, Sum.elim_inl, map_mul, aeval_symm_optionEquivLeft, aeval_X]
      · simp only [clearing, Option.elim_some, Sum.elim_inr, aeval_symm_optionEquivLeft, hBA]
    rw [this, aeval_homogenization hQ.1, evalAt_eq_aeval']

theorem aeval_allValues_rename_inl {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (allValues c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = evalAt c x p := by
  rw [aeval_rename, evalAt_eq_aeval']
  rfl

theorem aeval_allValues_eval₂ {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (allValues c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom (X (Sum.inr none))) =
      evalRoot c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalRoot]
  congr 1
  · ext q
    · simp [evalAt]
    · exact aeval_allValues_rename_inl c x Θ v (X _)
  · simp [allValues]

theorem aeval_allValues_rename_symbols {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (allValues c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))) p) =
      evalAt c (v ∘ co) p := by
  rw [aeval_rename, evalAt_eq_aeval']
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_sq (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem product_le_sq (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end ModelAtGenericPoint
open ModelAtGenericPoint in
theorem genericModelOf : GenericModelOf := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA hWm hind hx0
    hnd hWϑ hmin hBϑ hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := evalAt c' x θ with hϑ
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hk0, hϑk, hk2⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := evalRoot_derivative_ne_zero c' t ϑ hWm hWϑ hmin
  let N₁ := 10 * (g + 1) ^ 2
  let Frac : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded N₁ b₁ ∧ Bounded N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have hone : ∀ N, Bounded N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using bounded_C (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1) (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded N₁ p → Frac (ev p) := fun p hp => ⟨p, 1, hp, hone N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalRoot c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_symm_optionEquivLeft c' t ϑ B)
  have hβb : Bounded N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (bounded_pow (bounded_symm_optionEquivLeft hB) g)
  have hpoly : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → ∃ b, Bounded N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * evalAt c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := clearing_spec c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have hβ0 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hBϑ
  have hfpoly : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → Frac (evalAt c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := hpoly Q hQ
    exact ⟨b, _, hb, hβb, hβ0, hbe.symm⟩
  have hinv : ∀ y, Frac y → y ≠ 0 → Frac y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let Qt : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have hQt : evalAt c' x Qt = ∏ i, t i := by simp [Qt, evalAt]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image (fun f => evalAt c' x (num f) / evalAt c' x (den f)) ∪
    Finset.univ.image fun f => evalAt c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), evalRoot c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ Frac y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (bounded_symm_optionEquivLeft (hA l)),
        bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (bounded_symm_optionEquivLeft hB), ?_, ?_⟩
      · exact (aeval_symm_optionEquivLeft c' t ϑ B).trans_ne hBϑ
      · exact (congrArg (· * x l) (aeval_symm_optionEquivLeft c' t ϑ B)).trans
          ((hBA l).trans (aeval_symm_optionEquivLeft c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hn0, hd0⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := hpoly _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := hpoly _ hd
      refine ⟨div_ne_zero hn0 hd0, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero hβ0 hd0, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hfpoly _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← hQt]
      exact hfpoly Qt (bounded_mono (by simp; omega) (bounded_prod Finset.univ _ fun i _ => bounded_X _))
    · refine ⟨hϑk, ?_⟩
      have := hconst (X none + C k) (bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (bounded_add (bounded_X none) (bounded_C (by simpa using hk2))))
      simpa [ev] using this
    · refine ⟨hk0, ?_⟩
      have := hconst (C k) (bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (bounded_C (g := 1) (by simpa using hk2)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (bounded_symm_optionEquivLeft (boundedPoly_derivative hW)))
      rwa [aeval_symm_optionEquivLeft] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ Frac y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hF₁F₀ : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have hcard₀ : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWN : BoundedPoly N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => bounded_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      Bounded N₂ D ∧ Bounded N₂ P ∧ evalAt c' t D ≠ 0 ∧ evalAt c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, hDP⟩ := exists_denominator inverse c' t ϑ hWm hWN hWϑ hmin h₁ h₂ h0 hy
    exact ⟨D, P, bounded_mono (by omega) hD, hP, hD0, hDP⟩
  choose D P hD hP hD0 hDP using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hdl0 : evalAt c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {evalAt c' t dl, (evalAt c' t dl)⁻¹}
  have hFcases : ∀ y ∈ F, y ∈ F₀ ∨ y = evalAt c' t dl ∨ y = (evalAt c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hF₀F : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hFcases y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hdl0
    · exact inv_ne_zero hdl0
  have hFinv : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hFcases y hy with h | rfl | rfl
    · exact hF₀F _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_le_two (a := evalAt c' t dl) (b := (evalAt c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hel : ∀ f : {y // y ∈ F}, ∃ p, Bounded N₃ p ∧ evalAt c' t dl * f.1 = ev p := by
    intro f
    rcases hFcases f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), bounded_mono ?_
        (bounded_mul (hP _) (bounded_rename (bounded_prod _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← hDP, aeval_rename_some, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), bounded_mono ?_ (bounded_rename (bounded_mul
        (bounded_prod Finset.univ _ fun f' _ => hD f') (bounded_prod Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some, h, map_mul]
    · refine ⟨1, hone N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hdl0, map_one]
  choose elR helR hel using hel
  have memF : ∀ y ∈ F₁, y ∈ F := fun y hy => hF₀F _ (hF₁F₀ _ hy)
  have memF₁ : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hFinv _ (memF _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, memF _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨evalAt c' x (num f) / evalAt c' x (den f), memF _ (by simp [F₁])⟩
  let dinv : Ψ → Φ := fun f => ⟨(evalAt c' x (den f))⁻¹, memF₁ (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, memF _ (by simp [F₁])⟩
  let sa : Φ := ⟨ϑ + k, memF _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, memF _ (by simp [F₁])⟩
  let sb : Φ := ⟨(evalAt c' t dl)⁻¹, by simp [F]⟩
  let se : Φ := ⟨(evalRoot c' t ϑ (Polynomial.derivative W))⁻¹, memF₁ (by simp [F₁])⟩
  let 𝓜 : Model γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (elR f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hFinv f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      ph := fun _ => pt
      monic := ⟨hWm, fun _ => Polynomial.monic_one⟩
      rk_le := fun _ => Nat.zero_le _
      rk_root := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, evalAt c' t 𝓜.dl * f.1 = evalRoot c' t ϑ (𝓜.el f) := fun f =>
    (hel f).trans (evalRoot_optionEquivLeft c' t ϑ (elR f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      Satisfies (relations c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalRoot c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (allValues c' t ϑ Subtype.val) H = 0 →
        aeval (allValues c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hv H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' hWm hmin hWϑ hgen
      (fun f hf => evalAt_eq_zero_of_independent c t hind c'' T hc hf) hu hΘ hv H (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ := Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let Wd : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hcoord : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      Satisfies (relations c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalRoot c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hv i
    have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [allValues, co, t])
    simpa [allValues, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      Satisfies (relations c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalRoot c'' T Θ (𝓜.el f)) →
      v' se * evalRoot c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hv
    have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some se)) * Wd - 1) (by
      rw [map_sub, map_mul, map_one, aeval_allValues_eval₂, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_allValues_eval₂, aeval_X, sub_eq_zero] at h
  have holds : ModelHolds 𝓜 (relations c) := by
    intro S _ c'' T Θ v' hc hu hΘ hv
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hv), fun f => ?_,
      hcoord S c'' T Θ v' hc hu hΘ hv, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [allValues, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [allValues, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [allValues, pt])
      simpa [allValues, sub_eq_zero] using h
  have complete : ModelComplete 𝓜 (relations c) := by
    refine ⟨sa, sa', sb, se, fun S _ c'' T Θ v' hc hu hΘ hv => ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hv⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some sa)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [allValues, sa, sa'])
      simpa [allValues, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some sb)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, aeval_allValues_rename_inl, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hdl0))
      rwa [map_sub, map_mul, map_one, aeval_allValues_rename_inl, aeval_X, sub_eq_zero] at h
  have hlaw := thousand_mul_succ_sq_le_of_fair hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hlaw b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hlaw g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have h34 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hlin : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_sq g) ((hlaw g).trans (h12.trans (h23.trans h34)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := product_le_sq _
    exact e1.trans (e2.trans ((hlaw _).trans h34))
  have bounded : ModelBounded (G^[4] g) 𝓜 := by
    refine ⟨?_, bounded_mono ((?_ : _ ≤ N₃).trans hN₃) (bounded_prod Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => bounded_mono (by omega) (hW.2 j)⟩,
      fun f => boundedPoly_optionEquivLeft (bounded_mono hN₃ (helR f)), fun _ => bounded_zero _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨holds, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hdl0, hWϑ, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hv⟩
  refine ⟨funext (hcoord S c'' T Θ v' hc hu hΘ hv), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some (dinv f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_allValues_rename_symbols, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_allValues_rename_symbols, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hv (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_allValues_rename_symbols, aeval_allValues_rename_symbols, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_allValues_rename_symbols, aeval_allValues_rename_symbols, aeval_X, sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hv (rename ρ h) (by rw [aeval_allValues_rename_symbols]; exact hh)
    rwa [aeval_allValues_rename_symbols] at h'

end AbcNumberFields.Extra.Towers.Fibre
