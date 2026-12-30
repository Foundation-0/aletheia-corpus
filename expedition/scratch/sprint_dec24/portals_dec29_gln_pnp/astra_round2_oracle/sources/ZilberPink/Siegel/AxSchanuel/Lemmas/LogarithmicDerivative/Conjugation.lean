import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma linearMap_apply_eq_sum_entries (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma analyticAt_linearMap_entry (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => linearMap_apply_eq_sum_entries L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma deriv_linearMap_entry (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (entrywiseDirectionalDeriv ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => linearMap_apply_eq_sum_entries L (F s) p q,
    linearMap_apply_eq_sum_entries L (entrywiseDirectionalDeriv ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma conj_sub_mem_of_deriv_eq (hU1 : U1) (hU2 : U2) (hB0 : B0)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (hTo : IsOpen T) (hTc : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (hC0 : C 0 = 1) (hC : MatrixAnalyticOnNhd ℂ C T) (hdet : ∀ t ∈ T, (C t).det ≠ 0)
    (hΩ : ∀ t ∈ T, Ω t ∈ 𝔥) (hΩa : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, entrywiseDirectionalDeriv ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have hπs : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have hprod := (hU1 ℂ ℂ T).1
  have hCi : MatrixAnalyticOnNhd ℂ (fun t => (C t)⁻¹) T := ((hU1 ℂ ℂ T).2.2 n C hC).2.2 hdet
  have hbc : MatrixAnalyticOnNhd ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have hCb : MatrixAnalyticOnNhd ℂ (fun t => C t * b) T := (hprod n n n C (fun _ => b) hC hbc).1
  have hP : MatrixAnalyticOnNhd ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (hprod n n n (fun t => C t * b) (fun t => (C t)⁻¹) hCb hCi).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have hdz : ∀ t ∈ T, entrywiseDirectionalDeriv ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have hCt : MatrixAnalyticOnNhd ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (hU2 ℂ ℂ n C t 1 hCt (hdet t ht)).1
    have hCC : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet t ht))
    have e1 : entrywiseDirectionalDeriv ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = entrywiseDirectionalDeriv ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [entrywiseDirectionalDeriv]
    have hconst : entrywiseDirectionalDeriv ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [entrywiseDirectionalDeriv]
    rw [e1, (hprod n n n _ _ hCb hCi).2 t ht 1, (hprod n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [hCC, mul_one]
  have hode : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [hTo.mem_nhds h0] with t ht k
    rw [deriv_linearMap_entry π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, hdz t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, hπ0]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (hΩ t ht)) (hV _ (hΩ t ht) _ (hY ▸ hπs _))
    rw [hdiff]
    have hL := linearMap_apply_eq_sum_entries
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hAan : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := analyticAt_linearMap_entry
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      hΩa k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have hinit : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [hC0]
  have hev := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => analyticAt_linearMap_entry π (fun i j => hz i j 0 h0) k.1 k.2) hAan hode hinit
  intro t ht
  rw [← hπ0]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => analyticAt_linearMap_entry π (fun i j => hz i j s hs) p q) hTc h0
    (hev.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem B2_of_holds : B2_of := by
  intro hU1 hU2 hB0 hB1a d n _ _ _ _ c D 𝔥 hDo hDc hc hdet hom hw1 w hw
  obtain ⟨w1, hw1D, hc1⟩ := hw1
  refine ⟨hdet w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => w1 + t • (w - w1) := ⟨_, rfl⟩
  have hℓi : ∀ t i, ℓ t i = w1 i + t * (w i - w1 i) := fun t i => by simp [hℓ]
  have hℓa : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have hℓc : Continuous ℓ := by rw [hℓ]; fun_prop
  have hℓ0 : ℓ 0 = w1 := by simp [hℓ]
  have hℓ1 : ℓ 1 = w := by simp [hℓ]
  have hder : ∀ t i, deriv (fun s => ℓ s i) t = w i - w1 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - w1 i)).const_add (w1 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => w1 i + s * (w i - w1 i) from funext fun s => hℓi s i]
    exact h.deriv
  have hT0 : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hℓ0]; exact hw1D
  have hT1 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hℓ1]; exact hw
  have hTc : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := hDc hx hy ha he hae
    have hae' : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hℓi, Complex.real_smul]
    linear_combination (-(w1 i)) * hae'
  have hC : MatrixAnalyticOnNhd ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (hℓa t)
  obtain ⟨hom_an, -, hchain⟩ := hB1a d n c D hDo hc hdet
  have hΩ : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - w1 i) • om c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have hΩa : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - w1 i) • om c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - w1 i) • om c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - w1 i) * om c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((hom_an i p q (ℓ 0) hT0).comp (hℓa 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, entrywiseDirectionalDeriv ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - w1 i) • om c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (hℓa t) ht]
    simp only [hder]
  have key := conj_sub_mem_of_deriv_eq hU1 hU2 hB0 hV hb (hDo.preimage hℓc)
    hTc.isPreconnected hT0 (by rw [hℓ0]; exact hc1) hC (fun t ht => hdet _ ht) hΩ hΩa hd 1 hT1
  rwa [hℓ1] at key

end SiegelZilberPink.AxSchanuelOnArc
