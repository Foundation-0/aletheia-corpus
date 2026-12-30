import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.WeaklySpecialDomains

open MvPolynomial

private theorem rkLe_mono {κ : Type} {a b : ℕ} (hab : a ≤ b) {f : ℂ → κ → ℂ} (h : RkLe a f) :
    RkLe b f := by
  intro j
  have hle : a + 1 ≤ b + 1 := Nat.succ_le_succ hab
  obtain ⟨P, hP0, hP⟩ := h (j ∘ Fin.castLE hle)
  refine ⟨rename (Fin.castLE hle) P, fun h0 => hP0 ?_, fun t ht => ?_⟩
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [eval_rename]
    exact hP t ht

private theorem hasDerivAt_eval_line {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (v u : σ → ℂ) :
    HasDerivAt (fun e : ℂ => eval (v + e • u) P) (∑ a, eval v (pderiv a P) * u a) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simpa [pderiv_C] using hasDerivAt_const (0 : ℂ) z
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun e : ℂ => v i + e * u i) (u i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (u i)).const_add (v i)
    have h := hp.mul hX
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    convert h using 1
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, add_mul, Finset.sum_add_distrib, zero_mul, zero_smul, add_zero, Finset.sum_mul]
    simp only [apply_ite (eval v), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem exists_det_ne_zero_of_le {ι : Type} {m : ℕ} (J : ι → Fin m → ℂ)
    (U : Submodule ℂ (Fin m → ℂ)) (hU : ∀ y, (∀ i, J i ⬝ᵥ y = 0) → y ∈ U) :
    ∃ (k : ℕ) (ρ : Fin k → ι) (c : Fin k → Fin m), Function.Injective c ∧
      (Matrix.of fun a b => J (ρ a) (c b)).det ≠ 0 ∧ m ≤ k + Module.finrank ℂ U := by
  classical
  obtain ⟨κ₀, a₀, -, hspan₀, hli₀⟩ := exists_linearIndependent' ℂ J
  have : Finite κ₀ := hli₀.finite
  have : Fintype κ₀ := Fintype.ofFinite κ₀
  set k := Fintype.card κ₀
  let e₀ := (Fintype.equivFin κ₀).symm
  let ρ : Fin k → ι := a₀ ∘ e₀
  let R : Matrix (Fin k) (Fin m) ℂ := fun b => J (ρ b)
  have hliR : LinearIndependent ℂ R.row := hli₀.comp e₀ e₀.injective
  have hker : LinearMap.ker R.mulVecLin ≤ U := by
    intro y hy
    have hy' : ∀ b, J (ρ b) ⬝ᵥ y = 0 := fun b => congrFun (LinearMap.mem_ker.1 hy) b
    have hspan : ∀ v ∈ Submodule.span ℂ (Set.range (J ∘ a₀)), v ⬝ᵥ y = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, rfl⟩ := hx
        simpa [ρ, e₀] using hy' (e₀.symm q)
      | zero => simp
      | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
      | smul r x _ hx => rw [smul_dotProduct, hx, smul_zero]
    exact hU y fun i => hspan _ (hspan₀ ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hm : m ≤ k + Module.finrank ℂ U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    have h2 : Module.finrank ℂ (LinearMap.range R.mulVecLin) ≤ k := by
      simpa using Submodule.finrank_le (LinearMap.range R.mulVecLin)
    have h3 := Submodule.finrank_mono hker
    rw [Module.finrank_fin_fun] at h1
    omega
  have hrank : Module.finrank ℂ (Submodule.span ℂ (Set.range R.col)) = k := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hliR, Fintype.card_fin]
  obtain ⟨κ₁, c₁, hc₁, hspan₁, hli₁⟩ := exists_linearIndependent' ℂ R.col
  have : Finite κ₁ := hli₁.finite
  have : Fintype κ₁ := Fintype.ofFinite κ₁
  have hcard : Fintype.card κ₁ = k := by
    rw [← hrank, ← hspan₁, finrank_span_eq_card hli₁]
  let e₁ : Fin k ≃ κ₁ := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin k → Fin m := c₁ ∘ e₁
  refine ⟨k, ρ, c, hc₁.comp e₁.injective, ?_, hm⟩
  have hcols : LinearIndependent ℂ (Matrix.of fun a b => J (ρ a) (c b)).col :=
    hli₁.comp e₁ e₁.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

private theorem differentiableOn_eval_of_forall {σ : Type} (G : ℂ → σ → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (P : MvPolynomial σ ℂ) :
    DifferentiableOn ℂ (fun t => eval (G t) P) (Metric.ball 0 1) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hG i)

private theorem eqOn_zero_or_eqOn_zero_of_mul_eq_zero {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f t * g t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, g t = 0 := by
  rcases Classical.em (∀ t ∈ Metric.ball (0 : ℂ) 1, f t = 0) with hf0 | hf0
  · exact Or.inl hf0
  right
  push Not at hf0
  obtain ⟨t₀, ht₀, hne⟩ := hf0
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ nhds t₀ := Metric.isOpen_ball.mem_nhds ht₀
  have hloc : g =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt f t₀ := (hf.differentiableAt hnhds).continuousAt
    filter_upwards [hcont.eventually_ne hne, hnhds] with t hft ht
    exact (mul_eq_zero.1 (h t ht)).resolve_left hft
  intro t ht
  exact (hg.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ hloc ht

private theorem exists_field_of_disc {σ : Type} (G : ℂ → σ → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (φ : MvPolynomial σ ℂ →ₐ[ℂ] Ω),
      ∀ P, φ P = 0 ↔ ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (G t) P = 0 := by
  classical
  let ev : MvPolynomial σ ℂ →ₐ[ℂ] (Metric.ball (0 : ℂ) 1 → ℂ) := aeval fun i t => G t i
  have hev : ∀ P (t : Metric.ball (0 : ℂ) 1), ev P t = eval (G t) P := by
    intro P t
    change Pi.evalAlgHom ℂ (fun _ => ℂ) t (aeval _ P) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hzero : ∀ P, ev P = 0 ↔ ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (G t) P = 0 := by
    intro P
    constructor
    · intro h t ht
      rw [← hev P ⟨t, ht⟩, h]
      rfl
    · intro h
      funext t
      rw [hev]
      exact h t t.2
  let A := ev.range
  have hnzd : NoZeroDivisors A := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨p, rfl⟩ := ev.rangeRestrict_surjective a
    obtain ⟨q, rfl⟩ := ev.rangeRestrict_surjective b
    have hpq : ev (p * q) = 0 := by
      have := congrArg Subtype.val hab
      simpa using this
    rw [hzero] at hpq
    simp only [map_mul] at hpq
    rcases eqOn_zero_or_eqOn_zero_of_mul_eq_zero (differentiableOn_eval_of_forall G hG p)
      (differentiableOn_eval_of_forall G hG q) hpq with h | h
    · left
      exact Subtype.ext ((hzero p).2 h)
    · right
      exact Subtype.ext ((hzero q).2 h)
  have hnt : Nontrivial A := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    have h1 := congrFun (congrArg Subtype.val h) ⟨0, Metric.mem_ball_self one_pos⟩
    simp at h1
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] FractionRing A :=
    (IsScalarTower.toAlgHom ℂ A (FractionRing A)).comp ev.rangeRestrict
  refine ⟨FractionRing A, inferInstance, inferInstance, φ, fun P => ?_⟩
  rw [← hzero]
  change algebraMap A (FractionRing A) (ev.rangeRestrict P) = 0 ↔ _
  rw [IsFractionRing.to_map_eq_zero_iff]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

private theorem isAlgebraic_of_det_ne_zero (hJ : JacobianCriterionAlgebraic) {κ : Type} {m k : ℕ} {Ω : Type} [Field Ω]
    [Algebra ℂ Ω] (φ : MvPolynomial (κ ⊕ Fin m) ℂ →ₐ[ℂ] Ω) (E : Fin k → MvPolynomial (κ ⊕ Fin m) ℂ)
    (hE : ∀ a, φ (E a) = 0) (c : Fin k → Fin m) (hc : Function.Injective c)
    (hdet : (Matrix.of fun a b => φ (pderiv (Sum.inr (c b)) (E a))).det ≠ 0) (a : Fin k) :
    IsAlgebraic (φ.comp (rename (Sum.map id Subtype.val :
      κ ⊕ {j // j ∉ Set.range c} → κ ⊕ Fin m))).range (φ (X (Sum.inr (c a)))) := by
  classical
  set ψ := φ.comp (rename (Sum.map id Subtype.val :
    κ ⊕ {j // j ∉ Set.range c} → κ ⊕ Fin m)) with hψ
  set B := ψ.range
  have : FaithfulSMul B Ω :=
    (faithfulSMul_iff_algebraMap_injective B Ω).mpr Subtype.val_injective
  let _ : Algebra (FractionRing B) Ω := FractionRing.liftAlgebra B Ω
  have := FractionRing.isScalarTower_liftAlgebra B Ω
  set F := FractionRing B
  let f0 : ℂ →+* F := (algebraMap B F).comp (algebraMap ℂ B)
  have : CharZero F := charZero_of_injective_ringHom f0.injective
  rw [IsFractionRing.isAlgebraic_iff B F Ω]
  have hBF : ∀ x : B, algebraMap F Ω (algebraMap B F x) = (x : Ω) := fun x => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  let ι0 : κ ⊕ {j // j ∉ Set.range c} → F := fun i => algebraMap B F (ψ.rangeRestrict (X i))
  have hι0 : ∀ i, algebraMap F Ω (ι0 i) = φ (X (Sum.map id Subtype.val i)) := fun i => by
    simp only [ι0, hBF]
    change ψ (X i) = _
    rw [hψ, AlgHom.comp_apply, rename_X]
  let g : κ ⊕ Fin m → MvPolynomial (Fin k) F := Sum.elim (fun q => C (ι0 (Sum.inl q)))
    (fun j => if h : j ∈ Set.range c then X (Classical.choose h) else C (ι0 (Sum.inr ⟨j, h⟩)))
  let Ψ : MvPolynomial (κ ⊕ Fin m) ℂ →+* MvPolynomial (Fin k) F :=
    eval₂Hom ((C : F →+* MvPolynomial (Fin k) F).comp f0) g
  let s' : Fin k → Ω := fun b => φ (X (Sum.inr (c b)))
  have hg : ∀ i, aeval s' (g i) = φ (X i) := by
    rintro (q | j)
    · simp only [g, Sum.elim_inl, aeval_C]
      exact hι0 (Sum.inl q)
    · by_cases h : j ∈ Set.range c
      · simp only [g, Sum.elim_inr, h, ↓reduceDIte, aeval_X, s']
        rw [Classical.choose_spec h]
      · simp only [g, Sum.elim_inr, h, ↓reduceDIte, aeval_C]
        exact hι0 (Sum.inr ⟨j, h⟩)
  have hΨ : ∀ P, aeval s' (Ψ P) = φ P := by
    intro P
    have : ((aeval s').toRingHom.comp Ψ) = φ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp only [RingHom.comp_apply, Ψ, eval₂Hom_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          aeval_C, f0, hBF]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rfl
      · intro i
        simp only [RingHom.comp_apply, Ψ, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, hg]
    exact congrArg (fun f => f P) this
  have hgd : ∀ i b, aeval s' (pderiv b (g i)) = φ (pderiv (Sum.inr (c b)) (X i)) := by
    intro i b
    rw [pderiv_X, Pi.single_apply]
    rcases i with q | j
    · simp [g]
    · by_cases h : j ∈ Set.range c
      · simp only [g, Sum.elim_inr, h, ↓reduceDIte, pderiv_X, Pi.single_apply, Sum.inr.injEq]
        have hcj := Classical.choose_spec h
        by_cases hb : Classical.choose h = b
        · subst hb
          simp [hcj]
        · have hne' : j ≠ c b := fun h' => hb (hc (by rw [hcj, h']))
          simp [hb, hne']
      · have hne : ¬ (Sum.inr j : κ ⊕ Fin m) = Sum.inr (c b) := fun h' =>
          h ⟨b, (Sum.inr.inj h').symm⟩
        have h' : ¬ ∃ y, c y = j := h
        simp [g, h', hne]
  have hd : ∀ P b, aeval s' (pderiv b (Ψ P)) = φ (pderiv (Sum.inr (c b)) P) := by
    intro P b
    induction P using MvPolynomial.induction_on with
    | C z => simp [Ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have hX : Ψ (X i) = g i := eval₂Hom_X' _ _ _
      rw [map_mul, hX, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
        hp, hΨ, hg, ← hgd i b]
  have hdet' : (Matrix.of fun a b => aeval s' (pderiv b (Ψ (E a)))).det ≠ 0 := by
    simpa only [hd] using hdet
  exact hJ F Ω k s' (fun a => Ψ (E a)) (fun a => by rw [hΨ, hE]) hdet' a

private theorem exists_polynomial_of_isAlgebraic {σ τ : Type} (G : ℂ → σ → ℂ) {Ω : Type} [Field Ω]
    [Algebra ℂ Ω] (φ : MvPolynomial σ ℂ →ₐ[ℂ] Ω)
    (hφ : ∀ P, φ P = 0 ↔ ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (G t) P = 0) (f : τ → σ) (j : σ)
    (h : IsAlgebraic (φ.comp (rename f)).range (φ (X j))) :
    ∃ P : Polynomial (MvPolynomial τ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (fun i => G t (f i))) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (fun i => G t (f i)))).eval (G t j) = 0 := by
  set ψ := φ.comp (rename f) with hψ
  obtain ⟨p, hp0, hp⟩ := h
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (ψ.rangeRestrict : MvPolynomial τ ℂ →+* ψ.range)
    ψ.rangeRestrict_surjective p
  have hcomp : ((algebraMap ψ.range Ω).comp (ψ.rangeRestrict : MvPolynomial τ ℂ →+* ψ.range)) =
      φ.toRingHom.comp (rename f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom := by
    ext q <;> simp [ψ]
  refine ⟨P, ?_, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, (P.map (ψ.rangeRestrict : MvPolynomial τ ℂ →+* ψ.range)).coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp0 (Polynomial.ext fun n => by simpa using hall n)
    have hne : φ (rename f (P.coeff n)) ≠ 0 := by
      intro h0
      apply hn
      rw [Polynomial.coeff_map]
      exact Subtype.ext (by simpa [ψ] using h0)
    rw [Ne, hφ] at hne
    push Not at hne
    obtain ⟨t, ht, hne⟩ := hne
    refine ⟨t, ht, fun h0 => hne ?_⟩
    have := congrArg (fun Q => Q.coeff n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [eval_rename]
    exact this
  · have hR : φ (Polynomial.eval₂ (rename f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
        (X j) P) = 0 := by
      have h1 := Polynomial.hom_eval₂ P (rename f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
        φ.toRingHom (X j)
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hp
      exact h1.trans hp
    have h2 := (hφ _).1 hR t ht
    rw [Polynomial.hom_eval₂] at h2
    rw [Polynomial.eval_map]
    convert h2 using 2
    · ext q <;> simp
    · simp

private theorem card_compl_range {k m : ℕ} (c : Fin k → Fin m) (hc : Function.Injective c) :
    Fintype.card {j // j ∉ Set.range c} + k = m := by
  classical
  have h1 := Fintype.card_subtype_compl (fun j => j ∈ Set.range c)
  have h2 : Fintype.card (Set.range c) = k := by
    rw [Set.card_range_of_injective hc, Fintype.card_fin]
  have h3 : k ≤ m := by simpa using Fintype.card_le_of_injective c hc
  simp only [Fintype.card_fin] at h1
  have h4 : Fintype.card {j // j ∈ Set.range c} = k := by
    convert h2
  omega

end SiegelZilberPink.WeaklySpecialDomains

open MvPolynomial in
theorem SiegelZilberPink.WeaklySpecialDomains.rank_bound_of_jacobianCriterion : SiegelZilberPink.JacobianCriterionAlgebraic → SiegelZilberPink.HolomorphicDiscRank → SiegelZilberPink.T1a := by
  intro hJ hT κ ι _ m r w s E U hw hs hr hE hU
  classical
  set G : ℂ → κ ⊕ Fin m → ℂ := fun t => Sum.elim (w t) (s t) with hGdef
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (q | j)
    · exact hw q
    · exact hs j
  let J : ι → Fin m → ℂ := fun i j => eval (G 0) (pderiv (Sum.inr j) (E i))
  have hJU : ∀ y, (∀ i, J i ⬝ᵥ y = 0) → y ∈ U := by
    intro y hy
    apply hU
    intro i
    have hline : (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) =
        fun e : ℂ => eval (G 0 + e • Sum.elim (0 : κ → ℂ) y) (E i) := by
      funext e
      have hpt : Sum.elim (w 0) (s 0 + e • y) = G 0 + e • Sum.elim (0 : κ → ℂ) y := by
        funext q
        rcases q with q | j <;> simp [G]
      rw [hpt]
    rw [hline, (SiegelZilberPink.WeaklySpecialDomains.hasDerivAt_eval_line (E i) (G 0) (Sum.elim (0 : κ → ℂ) y)).deriv,
      Fintype.sum_sum_type]
    simpa [J, dotProduct, mul_comm] using hy i
  obtain ⟨k, ρ, c, hc, hdet, hm⟩ := SiegelZilberPink.WeaklySpecialDomains.exists_det_ne_zero_of_le J U hJU
  obtain ⟨Ω, _, _, φ, hφ⟩ := SiegelZilberPink.WeaklySpecialDomains.exists_field_of_disc G hG
  let D := {j // j ∉ Set.range c}
  have hn : Fintype.card D + k = m := SiegelZilberPink.WeaklySpecialDomains.card_compl_range c hc
  let w' : ℂ → κ ⊕ D → ℂ := fun t => Sum.elim (w t) (fun d => s t d.1)
  have h1 : RkLe (r + Fintype.card D) w' :=
    (hT κ D r w (fun t d => s t d.1) hw (fun d => hs d.1) hr).1 _ (Fintype.equivFin D)
  have hw' : Hol w' := by
    rintro (q | d)
    · exact hw q
    · exact hs d.1
  have hdetφ : (Matrix.of fun a b => φ (pderiv (Sum.inr (c b)) (E (ρ a)))).det ≠ 0 := by
    let M : Matrix (Fin k) (Fin k) (MvPolynomial (κ ⊕ Fin m) ℂ) :=
      Matrix.of fun a b => pderiv (Sum.inr (c b)) (E (ρ a))
    have e1 : (Matrix.of fun a b => φ (pderiv (Sum.inr (c b)) (E (ρ a)))) =
        (φ : MvPolynomial (κ ⊕ Fin m) ℂ →+* Ω).mapMatrix M := by
      ext a b
      rfl
    rw [e1, ← RingHom.map_det]
    intro h0
    have h00 := ((hφ _).1 h0) 0 (Metric.mem_ball_self one_pos)
    rw [RingHom.map_det] at h00
    exact hdet h00
  have h2 : RkLe (r + Fintype.card D) s := by
    refine (hT (κ ⊕ D) (Fin m) (r + Fintype.card D) w' s hw' hs h1).2 fun j => ?_
    have hw'G : ∀ t, w' t = fun i => G t (Sum.map id Subtype.val i) := by
      intro t
      funext i
      rcases i with q | d <;> rfl
    by_cases hj : j ∈ Set.range c
    · obtain ⟨a, rfl⟩ := hj
      have halg := SiegelZilberPink.WeaklySpecialDomains.isAlgebraic_of_det_ne_zero hJ φ (fun a => E (ρ a))
        (fun a => (hφ _).2 (hE (ρ a))) c hc hdetφ a
      obtain ⟨P, hP1, hP2⟩ := SiegelZilberPink.WeaklySpecialDomains.exists_polynomial_of_isAlgebraic G φ hφ _ _ halg
      refine ⟨P, ?_, ?_⟩
      · simpa only [hw'G] using hP1
      · intro t ht
        rw [hw'G]
        exact hP2 t ht
    · refine ⟨Polynomial.X - Polynomial.C (X (Sum.inr ⟨j, hj⟩)), ⟨0, Metric.mem_ball_self one_pos, ?_⟩,
        fun t _ => ?_⟩
      · simp [Polynomial.X_sub_C_ne_zero]
      · simp [w']
  exact SiegelZilberPink.WeaklySpecialDomains.rkLe_mono (by omega) h2
