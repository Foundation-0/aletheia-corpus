module

public import AbcConjecture.Foundations.Spectral.ExtensionModOne.Cover

@[expose] public section

open Finset

namespace AbcFoundations.ExtendMod.Setup
open Extend

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : Setup P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def Covered (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ TensorLeModOne D.O (kr (push Sum.inl B) U) T ∧ D.IsIntegerSumOfWeightLePrice T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem Covered.mono (h : D.Covered U r) (hr : r ≤ r') : D.Covered U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.φ_pos B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem Covered.nonneg (h : D.Covered U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.nonneg (D.φ_pos B)

variable [Nonempty P]

theorem Covered.res {W : (∀ v, Y' v) → ℚ} (h : D.Covered U r) (hW : Res W U) : D.Covered W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.res_left hT.integral ((Res.refl _).kr hW), hT⟩

theorem exists_integral_multiple {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ Res T T' ∧ Res T' T := by
  obtain ⟨q, hq, hT⟩ := exists_integral_smul T
  have := Res.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, Res.smul _ T⟩

theorem Covered.self (U : (∀ v, Y v) → ℚ) : D.Covered U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exists_integral_multiple U
  refine ⟨fun _ => Unit, inferInstance, unitOn univ, Y, inferInstance, T, integral_unitOn _, unitOn_ne_zero _,
    TensorLeModOne.of_res hT (Res.trans ?_ h₁), (IsIntegerSumOfWeightLePrice.self hT).mono ?_⟩
  · exact Res.sub' (fun _ => Prod.snd) fun x => by simp [kr, push, unitOn]
  · rw [φ, D.F.unit]
    simpa using D.u_mono h₂

theorem Covered.add (h : D.Covered U r) (h' : D.Covered U' r') : D.Covered (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h0', hle', hT'⟩ := h'
  have hne : T ≠ 0 := fun e => kronecker_ne_zero₂ (push_ne_zero h0 _) hU (eq_zero_of_tLe_zero (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => kronecker_ne_zero₂ (push_ne_zero h0' _) hU' (eq_zero_of_tLe_zero (e ▸ hle'))
  have p₁ := hT.kr (hB'.push Sum.inl)
  have p₂ := hT'.kr (hB.push Sum.inl)
  have l₁ : TensorLeModOne D.O (kr (push Sum.inl (kr B B')) U) (kr T (push Sum.inl B')) :=
    (hle.kr _ (hB'.push _)).res_left p₁.integral <| Res.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : TensorLeModOne D.O (kr (push Sum.inl (kr B B')) U') (kr T' (push Sum.inl B)) :=
    (hle'.kr _ (hB.push _)).res_left p₂.integral <| Res.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [kr, push]; ring
  obtain ⟨R, hR, pR⟩ := p₁.tLe_add p₂ (kronecker_ne_zero₂ hne (push_ne_zero h0' _)) (kronecker_ne_zero₂ hne' (push_ne_zero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, kr B B', _, inferInstance, R, hB.kr hB', kronecker_ne_zero₂ h0 h0', ?_, pR.mono (le_of_eq ?_)⟩
  · rwa [show kr (push Sum.inl (kr B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.u_push_inl h0, D.u_push_inl h0', D.phi_kronecker h0 h0']
    ring

theorem Covered.kronecker_left₂ (h : D.Covered U r) (W : (∀ v, Y' v) → ℚ) : D.Covered (kr W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exists_integral_multiple W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.kr hW
  refine Covered.res (U := kr W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.kr _ hW).res_left p.integral ?_, p.mono ?_⟩ (h₁.kr (Res.refl U))
  · exact Res.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [kr]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.u_mono h₂) hT.nonneg
      _ = _ := by ring

theorem Covered.of_kronecker_inl {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.Covered (kr (push Sum.inl T) U) r) :
    D.Covered U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exists_integral_multiple T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.res ((h₂.push Sum.inl).kr (Res.refl U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.res h₂ id) (D.F.res h₁ id)]
  refine ⟨_, inferInstance, kr B T', Y₁, _, R, hB.kr hT', kronecker_ne_zero₂ hB0 (h₁.ne_zero h0),
    hle.res_left hR.integral ?_, hR.mono (le_of_eq ?_)⟩
  · exact Res.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.phi_kronecker hB0 (h₁.ne_zero h0), hφ]
    field_simp [(D.φ_pos T).ne']

theorem Covered.of_tLe {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : TensorLeModOne D.O S T) (h : D.Covered (kr T U) r) :
    D.Covered (kr S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exists_integral_multiple U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.res ((Res.refl T).kr h₂)
  refine Covered.res (U := kr S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((Res.refl S).kr h₁)
  have step := (hST.kr _ ((hB.push Sum.inl).kr hU')).trans hR.integral (hle.res_left hR.integral
    (Res.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.res_left hR.integral (Res.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem Covered.one_le (h : D.Covered (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.res_left hT.integral (Res.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.φ_pos B)).1 this

variable (D)

noncomputable def ν (U : SpectralPoints.BundledTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.Covered U.f r}

variable {D} {A A' : SpectralPoints.BundledTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem ν_le (h : D.Covered A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => Covered.nonneg h⟩ h

theorem le_ν (h : ∀ r', D.Covered A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, Covered.self A.f⟩ h

theorem ν_le_mul {c : ℝ} (hc : 0 < c) (h : ∀ r, D.Covered A.f r → D.Covered A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact le_ν fun r hr => (div_le_iff₀' hc).2 (ν_le (h r hr))

theorem gauge_ν : SpectralPoints.Gauge D.ν where
  mono S T h := le_ν fun _ hr => ν_le (hr.res h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine le_ν fun r hr => ?_
    rw [sub_le_comm]
    exact le_ν fun r' hr' => sub_le_iff_le_add'.2 (ν_le (hr.add hr'))
  zero X _ := le_antisymm ((ν_le (Covered.self _)).trans_eq D.u_zero) (le_ν fun _ h => h.nonneg)

theorem ν_one : D.ν 1 = 1 := by
  refine le_antisymm ((ν_le (Covered.self _)).trans_eq ?_) (le_ν fun _ h => h.one_le)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.u_of_ne h1).trans (by rw [mean_one, zero_div, Real.exp_zero])

end AbcFoundations.ExtendMod.Setup
