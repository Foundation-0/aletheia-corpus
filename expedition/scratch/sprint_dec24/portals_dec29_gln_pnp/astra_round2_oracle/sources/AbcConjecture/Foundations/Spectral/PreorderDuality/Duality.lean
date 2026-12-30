module

public import AbcConjecture.Foundations.Spectral.PreorderDuality.DirectSum
public import AbcConjecture.Foundations.Spectral.PlacedFunctional
import AbcConjecture.Foundations.Spectral.Extension.Duality

@[expose] public section

open Finset

namespace AbcFoundations.OrderDual

open SpectralPoints (Cone BundledTensor tn Gauge Sp gauge_cone)

theorem exists_of_steps {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.bd _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.lim {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.sum p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have hsteps := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have hmass : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have hfirst := mul_le_mul_of_nonneg_left hmass (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : ThresholdClass}

noncomputable def ν (O : ThresholdClass) (B : (∀ v, Y v) → ℚ) (U : BundledTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | TensorLeModOne O U.f (kr (unitOn (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem ν_le {U : BundledTensor ℚ V} {J : ℕ} (h : TensorLeModOne O U.f (kr (unitOn (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem ν_mem (hB : Integral B) (h0 : B ≠ 0) (U : BundledTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ TensorLeModOne O U.f (kr (unitOn (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | TensorLeModOne O U.f (kr (unitOn (A := Fin J) univ) B)})
    ⟨_, TensorLeModOne.of_res ((integral_unitOn _).kr hB) (Extend.Cov.card U.f h0)⟩⟩

theorem gauge_ν (hB : Integral B) (h0 : B ≠ 0) : Gauge (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := ν_mem (O := O) hB h0 U
    exact e ▸ ν_le (hU.res_left ((integral_unitOn _).kr hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := ν_mem (O := O) hB h0 (tn F)
    obtain ⟨J', e', hG⟩ := ν_mem (O := O) hB h0 (tn G)
    rw [e, e', ← Nat.cast_add]
    exact ν_le (tLe_add hB h0 hF hG)
  zero A _ := le_antisymm
    ((ν_le (J := 0) (TensorLeModOne.of_res ((integral_unitOn _).kr hB) (zero_intRestriction _).res)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem tensorLeModOne_kronecker_trans {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : TensorLeModOne O S T) (h' : TensorLeModOne O (kr T U) B) : TensorLeModOne O (kr S U) B := by
  obtain ⟨q, hq, hU⟩ := exists_integral_smul U
  have back := Res.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.kr _ hU).trans hB (h'.res_left hB ((Res.refl T).kr (Res.smul _ U)))).res_left hB ((Res.refl S).kr back)

def modSet (O : ThresholdClass) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × BundledTensor ℚ V × ℝ × BundledTensor ℚ V) :=
  {r | ∃ S T : BundledTensor ℚ V, TensorLeModOne O S.f T.f ∧ r = (1, S, 1, T)}

theorem ν_mod (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ modSet O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := ν_mem (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact ν_le (tensorLeModOne_kronecker_trans ((integral_unitOn _).kr hB) h hU)

theorem ν_step {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : BundledTensor ℚ V) :
    ν O (pw (m + 1) T) (tn (pw (m + 1) S) * (tn T * W)) ≤ ν O (pw m T) (tn (pw m S) * (tn S * W)) := by
  obtain ⟨J, e, h⟩ := ν_mem (O := O) (hT.pw m) (tensorPow_ne_zero h0 m) (tn (pw m S) * (tn S * W))
  have hint := (integral_unitOn (A := Fin J) univ).kr (hT.pw (m + 1))
  rw [e]
  refine ν_le (((h.kr T hT).res_right hint ?_).res_left hint ?_)
  · exact (kronecker_tensor_assoc ..).1.res.trans ((Res.refl _).kr
      (((Res.refl _).kr (tensorPow_one T).2.res).trans (tensorPow_add₂ T m 1).2.res))
  · refine Res.sub' (S := kr (pw (m + 1) S) (kr T W.f)) (T := kr (kr (pw m S) (kr S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [kr, pw, Fin.prod_univ_succ, Fin.tail]
    ring

theorem exists_spectralPoint_separating {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬TensorLeModOne O S T) :
    ∃ φ : BundledTensor ℚ V → ℝ, Sp φ ∧ φ (tn T) < φ (tn S) ∧ ∀ S' T' : BundledTensor ℚ V, TensorLeModOne O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hfar⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬TensorLeModOne O (pw m S) (kr (unitOn (A := Fin J) univ) (pw m T)) := by
    by_contra! hcon
    exact h (TensorLeModOne.of_asymptotic hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => gauge_ν (O := O) (hT.pw m) (tensorPow_ne_zero h0 m)
  have hC := (gauge_cone (K := ℚ) (V := V)).cut (modSet O V)
  obtain ⟨f, hf, f1, hR⟩ := exists_of_steps hC (tn S) (tn T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (pw m T) (tn (pw m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, ν_mod (hT.pw m) (tensorPow_ne_zero h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, hJ⟩ := ν_mem (O := O) (hT.pw (m + 1)) (tensorPow_ne_zero h0 _) (tn (pw (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, gauge_cone.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => hfar _ J m.succ_pos hc hJ)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (ν_step S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := Gauge.sp hf.1 f1 (insert (Real.exp η, tn T, 1, tn S) (modSet O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.one_le T t ht
  have h2 : Real.exp η * φ (tn T) ≤ 1 * φ (tn S) := H _ (.inl rfl)
  nlinarith

theorem exists_placedFunctional {φ : BundledTensor ℚ V → ℝ} (hφ : Sp φ) (hmod : ∀ S T : BundledTensor ℚ V, TensorLeModOne O S.f T.f → φ S ≤ φ T) :
    ∃ F : PFun V, F.Mod O ∧ ∀ x : Placed V, F.val x = Real.log (φ (tn (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := PFun.exists_of_spectralPoint hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.onePlace S y fun v => isEmptyElim v, F.onePlace T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.one_le _ t ht)) (hmod _ _ (h.push y))

theorem tLe_of_points {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.Mod O → F.val (at' S id) ≤ F.val (at' T id)) : TensorLeModOne O S T := by
  by_contra hcon
  have h0' := push_ne_zero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, hmod⟩ := exists_spectralPoint_separating (O := O) (S := push id S) (hT.push id) h0' fun H =>
    hcon ((H.res_right hT (Extend.push_id_res T)).res_left hT (Extend.res_push_id S))
  obtain ⟨F, hF, hval⟩ := exists_placedFunctional hφ hmod
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0'
  have hle := h F hF
  rw [hval, hval] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.one_le _ t ht)) hlt))

end AbcFoundations.OrderDual
