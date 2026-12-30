import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.WeaklySpecialDomains

open MvPolynomial

private theorem differentiableOn_eval_ball {ι : Type} (G : ℂ → ι → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (p : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun t => MvPolynomial.eval (G t) p) (Metric.ball 0 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hG i)

private theorem eqOn_zero_or_eqOn_zero_of_mul {h₁ h₂ : ℂ → ℂ}
    (d₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1)) (d₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t * h₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, h₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₀, ht₀, hne₀⟩, ⟨t₁, ht₁, hne₁⟩⟩ := hc
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hev : h₂ =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt h₁ t₀ := (d₁.differentiableAt (hopen.mem_nhds ht₀)).continuousAt
    filter_upwards [hcont.eventually_ne hne₀, hopen.mem_nhds ht₀] with t ht hb
    exact (mul_eq_zero.1 (h t hb)).resolve_left ht
  exact hne₁ ((d₂.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ hev ht₁)

private theorem rkLe_sumElim {κ κ' : Type} (r n : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ)
    (e : κ' ≃ Fin n) (hr : RkLe r s) : RkLe (r + n) fun t => Sum.elim (s t) (f t) := by
  classical
  intro j
  by_cases hj : Function.Injective j
  · have : Fintype κ' := Fintype.ofEquiv _ e.symm
    let S := Finset.univ.filter fun i => ∃ k, j i = Sum.inl k
    let T := Finset.univ.filter fun i => ¬ ∃ k, j i = Sum.inl k
    have hT : T.card ≤ n := by
      have hsub : T.image j ⊆ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := (Finset.mem_filter.1 hi).2
        rcases hji : j i with k | k
        · exact absurd ⟨k, hji⟩ hi'
        · simp
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hj, Finset.card_map, Finset.card_univ,
        Fintype.card_congr e, Fintype.card_fin] at this
    have hS : r + 1 ≤ S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (r + n + 1) => ∃ k, j i = Sum.inl k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hST : S.card + T.card = r + n + 1 := h
      omega
    obtain ⟨emb⟩ : Nonempty (Fin (r + 1) ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS)
    have hk : ∀ i, ∃ k, j (emb i) = Sum.inl k := fun i => (Finset.mem_filter.1 (emb i).2).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hinj : Function.Injective fun i => ((emb i : S) : Fin (r + n + 1)) :=
      Subtype.val_injective.comp emb.injective
    refine ⟨rename (fun i => ((emb i : S) : Fin (r + n + 1))) P,
      fun h => hP0 (rename_injective _ hinj (by rw [h, map_zero])), fun t ht => ?_⟩
    rw [eval_rename]
    convert hP t ht using 2
    congr 1
    funext i
    simp [hk]
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, hab, hne⟩ := hj
    refine ⟨X a - X b, ?_, fun t _ => by simp [hab]⟩
    rw [sub_ne_zero]
    exact fun h => hne (X_injective h)


section DiscAlgebra

variable {ι : Type} (G : ℂ → ι → ℂ)

private def discFamily (i : ι) : Metric.ball (0 : ℂ) 1 → ℂ := fun x => G x i

private abbrev discAlgebra : Subalgebra ℂ (Metric.ball (0 : ℂ) 1 → ℂ) :=
  (aeval (discFamily G)).range

private def discGen (i : ι) : discAlgebra G := (aeval (discFamily G)).rangeRestrict (X i)

private def valueAt (y : Metric.ball (0 : ℂ) 1) : discAlgebra G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (discAlgebra G).val

private theorem valueAt_rangeRestrict (y : Metric.ball (0 : ℂ) 1) (p : MvPolynomial ι ℂ) :
    valueAt G y ((aeval (discFamily G)).rangeRestrict p) = MvPolynomial.eval (G y) p := by
  show (Pi.evalAlgHom ℂ (fun _ => ℂ) y) (aeval (discFamily G) p) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem valueAt_discGen (y : Metric.ball (0 : ℂ) 1) (i : ι) :
    valueAt G y (discGen G i) = G y i := by
  simp [discGen, valueAt_rangeRestrict]

private theorem valueAt_aeval {σ : Type} (y : Metric.ball (0 : ℂ) 1) (e : σ → discAlgebra G)
    (P : MvPolynomial σ ℂ) :
    valueAt G y (aeval e P) = MvPolynomial.eval (fun i => valueAt G y (e i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem eq_zero_iff_valueAt (a : discAlgebra G) : a = 0 ↔ ∀ y, valueAt G y a = 0 := by
  constructor
  · rintro rfl y
    exact map_zero _
  · intro h
    apply Subtype.ext
    funext y
    exact h y

private theorem noZeroDivisors_discAlgebra
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    NoZeroDivisors (discAlgebra G) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨p, rfl⟩ := (aeval (discFamily G)).rangeRestrict_surjective a
  obtain ⟨q, rfl⟩ := (aeval (discFamily G)).rangeRestrict_surjective b
  have hmul : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval (G t) p * MvPolynomial.eval (G t) q = 0 := by
    intro t ht
    have := congrArg (valueAt G ⟨t, ht⟩) hab
    rwa [map_mul, map_zero, valueAt_rangeRestrict, valueAt_rangeRestrict] at this
  rcases eqOn_zero_or_eqOn_zero_of_mul (differentiableOn_eval_ball G hG p)
    (differentiableOn_eval_ball G hG q) hmul with h | h
  · left
    rw [eq_zero_iff_valueAt]
    intro y
    rw [valueAt_rangeRestrict]
    exact h y y.2
  · right
    rw [eq_zero_iff_valueAt]
    intro y
    rw [valueAt_rangeRestrict]
    exact h y y.2

private theorem nontrivial_discAlgebra : Nontrivial (discAlgebra G) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (valueAt G ⟨0, Metric.mem_ball_self one_pos⟩) h
    simp at this

private theorem algebraicIndependent_discGen_iff {σ : Type} (m : σ → ι) :
    AlgebraicIndependent ℂ (fun i => discGen G (m i)) ↔
      ∀ P : MvPolynomial σ ℂ, (∀ t ∈ Metric.ball (0 : ℂ) 1,
        MvPolynomial.eval (fun i => G t (m i)) P = 0) → P = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => imp_congr_left ?_
  rw [eq_zero_iff_valueAt]
  simp only [valueAt_aeval, valueAt_discGen]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h y => h y y.2⟩

end DiscAlgebra

private theorem rkLe_of_isAlgebraic {κ κ' : Type} [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ)
    (f : ℂ → κ' → ℂ) (hs : Hol s) (hf : Hol f) (hr : RkLe r s)
    (halg : ∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (MvPolynomial.eval (s t)) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (MvPolynomial.eval (s t))).eval (f t j) = 0) :
    RkLe r f := by
  classical
  set G : ℂ → κ ⊕ κ' → ℂ := fun t => Sum.elim (s t) (f t)
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (k | k)
    · exact hs k
    · exact hf k
  have := noZeroDivisors_discAlgebra G hG
  have := nontrivial_discAlgebra G
  have : FaithfulSMul ℂ (discAlgebra G) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  let T : Set (discAlgebra G) := Set.range fun k => discGen G (Sum.inl k)
  let B := Algebra.adjoin ℂ T
  have hleft : ∀ k, IsAlgebraic B (discGen G (Sum.inl k)) := fun k =>
    isAlgebraic_algebraMap (⟨discGen G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩ : B)
  have hright : ∀ j, IsAlgebraic B (discGen G (Sum.inr j)) := by
    intro j
    obtain ⟨P, ⟨t₀, ht₀, hne⟩, hP⟩ := halg j
    let θ : MvPolynomial κ ℂ →ₐ[ℂ] B :=
      aeval fun k => ⟨discGen G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
    have hθ : ∀ y c, valueAt G y (θ c : discAlgebra G) = MvPolynomial.eval (s y) c := by
      intro y c
      have : (θ c : discAlgebra G) = aeval (fun k => discGen G (Sum.inl k)) c := by
        show B.val (θ c) = _
        rw [← AlgHom.comp_apply, comp_aeval]
        rfl
      rw [this, valueAt_aeval]
      simp only [valueAt_discGen]
      rfl
    refine ⟨P.map (θ : MvPolynomial κ ℂ →+* B), fun h0 => hne ?_, ?_⟩
    · ext n : 1
      have := congrArg (fun Q => valueAt G ⟨t₀, ht₀⟩ ((Q.coeff n : B) : discAlgebra G)) h0
      simpa [Polynomial.coeff_map, hθ] using this
    · rw [eq_zero_iff_valueAt]
      intro y
      rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      have hring : ((valueAt G y : discAlgebra G →+* ℂ).comp
          (algebraMap B (discAlgebra G))).comp (θ : MvPolynomial κ ℂ →+* B) =
            MvPolynomial.eval (s y) := RingHom.ext fun c => hθ y c
      rw [hring, AlgHom.coe_toRingHom, valueAt_discGen, ← Polynomial.eval_map]
      exact hP y y.2
  have : Algebra.IsAlgebraic B (discAlgebra G) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, rfl⟩ := (aeval (discFamily G)).rangeRestrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (aeval (discFamily G)).rangeRestrict (C c) =
          algebraMap B (discAlgebra G) (algebraMap ℂ B c) := by
        rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with k | k
      · exact hleft k
      · exact hright k
  obtain ⟨u, huT, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) T
  have hcard : Cardinal.mk u ≤ r := by
    have hfin : u.Finite := (Set.finite_range _).subset huT
    have := hfin.fintype
    rw [Cardinal.mk_fintype, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := u)
      (by simpa using hlt)
    have hk : ∀ i, ∃ k, discGen G (Sum.inl k) = ((emb i : u) : discAlgebra G) :=
      fun i => huT (emb i).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hind : AlgebraicIndependent ℂ (fun i => discGen G (Sum.inl (k i))) := by
      have := hu.1.comp emb emb.injective
      convert this using 1
      funext i
      exact hk i
    exact hP0 ((algebraicIndependent_discGen_iff G _).1 hind P hP)
  intro j
  by_contra hno
  push Not at hno
  have hind : AlgebraicIndependent ℂ (fun i => discGen G (Sum.inr (j i))) := by
    rw [algebraicIndependent_discGen_iff]
    intro P hP
    by_contra hP0
    obtain ⟨t, ht, hne⟩ := hno P hP0
    exact hne (hP t ht)
  have h1 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, ← hu.cardinalMk_eq_trdeg] at h1
  have h2 := h1.trans hcard
  norm_cast at h2
  omega

end SiegelZilberPink.WeaklySpecialDomains

theorem SiegelZilberPink.WeaklySpecialDomains.holomorphicDiscRank_holds : SiegelZilberPink.HolomorphicDiscRank := by
  intro κ κ' _ r s f hs hf hr
  exact ⟨fun n e => SiegelZilberPink.WeaklySpecialDomains.rkLe_sumElim r n s f e hr, SiegelZilberPink.WeaklySpecialDomains.rkLe_of_isAlgebraic r s f hs hf hr⟩
