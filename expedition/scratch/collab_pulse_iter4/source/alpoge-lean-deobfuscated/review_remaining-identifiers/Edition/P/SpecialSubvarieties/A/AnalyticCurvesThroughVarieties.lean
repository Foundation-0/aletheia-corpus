/- Reading edition
Proves derivatives of polynomials along analytic curves, an analytic implicit root
theorem, and that tangent vectors from bounded equations integrate to analytic curves
staying on the variety.
-/

import P.Siegel.A.AnalyticGeometryInputStatements
import P.SpecialSubvarieties.D.DerivationDescentStatements
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2 Siegel2.FrobeniusProjectiveFiltration Filter Topology MvPolynomial
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
open ZilberPink3.H (permutationTags)
variable {ι σ : Type}

theorem ord2 [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem has_deriv_at_aeval_curve [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (coordWeight (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, coordWeight_C]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, directional_deriv_add2]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, directional_deriv_mul2, aeval_X, coeff_deriv_X]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem analytic_at_aeval [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (has_deriv_at_aeval_curve a.hasDerivAt f).differentiableAt)
theorem local_chart_mono {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : LocalAlgebraicChart X Z z I P) (l : X ≤ X') : LocalAlgebraicChart X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem add_mul_self_le_slot {X : ℕ} (h : ScaleAtLeast65536 X) : X + X * X ≤ slotDegree 4 X := ((Le.pairSub le_rfl).add ((Le.pairSub (j := 2) le_rfl).mul (Le.pairSub le_rfl))) h
theorem aeval_cast_eq [Fintype ι] {k : MixedShimura2.Special2.ComplexSubfield} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (permutationTags z) f = ((aeval z f : k) : ℂ) :=
  (ring_hom_aeval_derivative (v := z) (algebraMap k ℂ) f).1.symm

theorem curve_vanishing_of_generation (hStep16 : hErrorNonneg2) (gen : PrimeToPTorsionGeneration) : derivationCurveVanishing := by
  intro ι _ k X Y z 𝒟 c st sz tan y hyPos hy f hf hAtZero3
  have hXLeY : X ≤ Y := (GrowthBounds.exponent_le_slotDegree 4 X).trans st.le
  have hHundredLe := st.hundred_le_lam.mono hXLeY
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := exists_compatible_local_charts (γ := Empty) st.diagonal_equalizer_stable (le_trans (by norm_num) st.hundred_le_lam)
    (hXLeY.trans (GrowthBounds.exponent_le_slotDegree 40 Y)) Empty.elim
  obtain ⟨q, cartanForm_map_one, complement_mul_add, hQSpec, -⟩ := gen _ _ k (slotDegree 5 Y) _ z _ P (local_chart_mono ch ((add_mul_self_le_slot st.hundred_le_lam).trans (st.le.trans (GrowthBounds.exponent_le_slotDegree 5 Y))))
    (hHundredLe.slotDegree 5) (st.card.trans (hXLeY.trans (GrowthBounds.exponent_le_slotDegree 5 Y))) (by rw [GrowthBounds.tower_comp]; exact GrowthBounds.tower_mono_height (by norm_num) Y)
  replace hQSpec := hQSpec 𝒟 fun j => complement_mul_add _ (fun t r r1 r2 => ?_) (by
    rw [aeval_derivation_poly]; exact tan _ (rename6 ((ch.sz j).mono (add_mul_self_le_slot st.hundred_le_lam)) _) (by rw [aeval_rename, ch.root]))
  · have hAnalytic40 : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine ord2 (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, complement_mul_add f (hf.mono (GrowthBounds.exponent_le_slotDegree 5 Y)) hAtZero3, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨analytic_at_aeval hAnalytic40 f, by simp only [hyPos, aeval_cast_eq, cartanForm_map_one f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, hQSpec f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(has_deriv_at_aeval_curve ht f).deriv, Fintype.sum_unique]
    simp only [aeval_derivation_poly]
    simp only [coordWeight, Finset.mul_sum, mul_assoc]
  rw [derivation_poly_eq_sum, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => HasPermutationExpansion.mul (sz l) ((hStep16 _ _ _ _ l).1
    (rename6 ((ch.sz j).mono ((add_mul_self_le_slot st.hundred_le_lam).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.pairSub le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) hHundredLe)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) hHundredLe)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans hXLeY).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem exists_analytic_implicit_root [Fintype σ] (c0 : AnalyticUniformization.ArithmeticComputability) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      AnalyticUniformization.polyEvalAt ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [aeval_eq_eval_option, AnalyticUniformization.polyEvalAt, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_hom_apply]
  obtain ⟨η, a1, a2, a3, hEvalZero47⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← pderiv_none_eq_derivative2, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, hEvalZero47.mono fun p h h' => h ((e P _).trans h')⟩

theorem local_tangent_of_computability (c0 : AnalyticUniformization.ArithmeticComputability) (gen : PrimeToPTorsionGeneration) : localAnalyticTangent := by
  intro γ ν _ _ k X Y κ x st v hv
  have hXLeY : X ≤ Y := (GrowthBounds.exponent_le_slotDegree 4 X).trans st.le
  have hLeY := (add_mul_self_le_slot st.hundred_le_lam).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, hChar⟩ := exists_compatible_local_charts st.diagonal_equalizer_stable (le_trans (by norm_num) st.hundred_le_lam) (hXLeY.trans (GrowthBounds.exponent_le_slotDegree 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, cartanForm_map_one, complement_mul_add, -, hQ⟩ := gen _ _ k Y _ _ _ P (local_chart_mono ch hLeY) (st.hundred_le_lam.mono hXLeY) (st.card.trans hXLeY)
    (GrowthBounds.tower_mono_height (by norm_num) Y)
  rw [mem_relative_tangent_iff] at hv
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch hChar cartanForm_map_one complement_mul_add hv
  rw [← hw] at hv
  rw [← hI] at ch hQ
  have hCoeNe : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 e3 _ using fun j => exists_analytic_implicit_root c0 (P j) (permutationTags (z ∘ extendIndex I j)) (by rw [aeval_cast_eq, ch.root, ZeroMemClass.coe_zero])
    (by rw [aeval_cast_eq]; exact hCoeNe (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have hlZero : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := hlZero ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have hAnalytic40 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la hlZero
  have hyPos : y 0 = permutationTags z := funext fun j => by rw [hy, hlZero]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (e3 j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have hVanish : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (extendIndex I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ extendIndex I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using analytic_at_aeval hAnalytic40 (rename (extendIndex I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ extendIndex I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [hyPos]; exact (aeval_cast_eq (z ∘ extendIndex I j) _).trans_ne (hCoeNe (ch.sep j))
  have hEvNe := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have hDerivZero : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ extendIndex I j) (pderiv none (P j)) ≠ 0 → coordWeight a u (rename (extendIndex I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * realPeriodCoords a I P s j := fun a u j h1 h2 => by
    rw [derivative_rename_option] at h2
    simp only [realPeriodCoords, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have hDeriv : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * realPeriodCoords (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 hAnalytic40, r2.eventually_nhds, hVanish.eventually_nhds, hEvNe]
      with t t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have hEvalZero47 : (fun t => aeval (y t) (rename (extendIndex I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := hEstimate13.mono fun _ h => h j
    simpa only [a1] using hDerivZero _ u j (zilber_pink_of_orthogonal_to_both j) ((has_deriv_at_aeval_curve hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hEvalZero47))
  have hPreserve : ∀ f, Condition Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s hAtZero3 => by
    refine ord2 (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, complement_mul_add f s hAtZero3, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => hQ s f hf
    refine ⟨analytic_at_aeval hAnalytic40 f, by simp only [hyPos, aeval_cast_eq, cartanForm_map_one f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ extendIndex I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (hDeriv.and hEvNe).mono fun t ht => ?_⟩
    simp only [(has_deriv_at_aeval_curve ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [coordWeight, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hConst : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, hEvalZero47⟩ := exists_analytic_implicit_root c0 (Q c) (permutationTags ((z ∘ Sum.inl) ∘ extendIndex I₀ c))
      (by rw [aeval_cast_eq, hChar.root, ZeroMemClass.coe_zero]) (by rw [aeval_cast_eq]; exact hCoeNe (hChar.sep c))
    have hTendsto : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 hAnalytic40 (.inl c)).continuousAt.tendsto
    rw [hyPos] at hTendsto
    filter_upwards [(tendsto_const_nhds.prodMk_nhds hTendsto).eventually hEvalZero47, r2, hPreserve (rename (Sum.inl ∘ extendIndex I₀ c) (Q c))
      (rename6 ((hChar.sz c).mono hLeY) _) (by rw [aeval_rename]; exact hChar.root c)] with t t1 t2 hEstimate13
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← hEstimate13, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 hAnalytic40 _,
    funext fun i => by simp only [hyPos, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 hDeriv.self_of_nhds _).congr_deriv ?_,
    fun f s hAtZero3 => ?_⟩
  · refine (hDerivZero (y 0) (permutationTags w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [hyPos]
    refine (ring_hom_aeval_derivative (algebraMap k ℂ) _).2.symm.trans ?_
    rw [hv _ (rename6 ((ch.sz _).mono (add_mul_self_le_slot st.hundred_le_lam)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (permutationTags κ) (permutationTags x) = permutationTags z from funext (by rw [hz]; rintro (_ | _) <;> rfl), aeval_cast_eq] at hAtZero3
    filter_upwards [hPreserve f s (ZeroMemClass.coe_eq_zero.1 hAtZero3), hConst] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end ZilberPink3.matrixTracedHeight
