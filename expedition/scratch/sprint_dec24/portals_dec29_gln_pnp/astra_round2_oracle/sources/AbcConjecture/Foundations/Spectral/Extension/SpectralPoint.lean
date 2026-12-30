module

public import AbcConjecture.Preliminaries.Tensor.Plane.BalancedNetworks

@[expose] public section

open Finset SpectralPoints TensorPlane

namespace AbcFoundations.Extend

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure Bounds (φ : BundledTensor K V → ℝ) (𝒲 : Set (BundledTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (tn (cj f w.1.f)) ≤ w.2

noncomputable def lift (φ : BundledTensor K V → ℝ) (𝒲 : Set (BundledTensor K (V ⊕ J) × ℝ)) (U : BundledTensor K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (tn (cj f (kr U.f w.1.f))) / w.2}

variable {φ : BundledTensor K V → ℝ} {𝒲 : Set (BundledTensor K (V ⊕ J) × ℝ)}

theorem Bounds.small (hw : Bounds φ 𝒲) (h : Sp φ) (U : BundledTensor K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (tn (cj f (kr U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := exists_res_junction ((hU.mul (Res.refl w.1.f)).trans (Res.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.res hf).trans (hw.le w hm f')

theorem Bounds.le_lift (hw : Bounds φ 𝒲) (h : Sp φ) (U : BundledTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (tn (cj f (kr U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.sum_le (fun y => cj f (kr (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (tn fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [cj, kr]
    rw [sum_comm]
    simp
  · convert delta_res U.f y (1 : BundledTensor K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem Bounds.lift_le (hw : Bounds φ 𝒲) (U : BundledTensor K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (tn (cj f (kr U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem Bounds.gauge (hw : Bounds φ 𝒲) (h : Sp φ) : Gauge (lift φ 𝒲) where
  mono S T H := hw.lift_le _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_res_junction (H.mul (Res.refl w.1.f)) f
    exact (h.res hf).trans (hw.le_lift h T hm f')
  add X _ F G := hw.lift_le _ fun w hm f => by
    have : cj f (kr (F + G) w.1.f) = cj f (kr F w.1.f) + cj f (kr G w.1.f) :=
      funext fun x => by simp [cj, kr, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (tn t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.le_lift h (tn F) hm f, hw.le_lift h (tn G) hm f]
  zero X _ := by
    refine le_antisymm (hw.lift_le _ fun w hm f => ?_) ?_
    · have : cj f (kr (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [cj, kr]
      exact le_trans (le_of_eq (congrArg (fun t => φ (tn t)) this)) (by simp [h.zero])
    · simpa using (h.nonneg _).trans (hw.le_lift h _ hw.one 0)

theorem Bounds.lift_one (hw : Bounds φ 𝒲) (h : Sp φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le _ fun w hm f => by simpa using hw.small h 1 (Res.refl _) hm f) ?_
  have := hw.le_lift h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.one_le _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem Bounds.lift_bound (hw : Bounds φ 𝒲) (h : Sp φ) {w} (hm : w ∈ 𝒲) (U : BundledTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := exists_res_junction (S := kr (kr w.1.f U.f) w'.1.f)
    (T := kr (kr (1 : BundledTensor K (V ⊕ J)).f U.f) (kr w.1.f w'.1.f))
    (Res.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.res hf).trans ((hw.le_lift h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem Bounds.lift_mul_le_mul_lift (hw : Bounds φ 𝒲) (h : Sp φ) (T : BundledTensor K V) (U : BundledTensor K (V ⊕ J)) :
    lift φ 𝒲 (tn (lf J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_res_junction (T := kr (lf J T.f) (kr (1 * U).f w.1.f)) (S := kr (kr (lf J T.f) U.f) w.1.f)
    (Res.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.res hf).trans ?_
  rw [cj_kr_lf, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.le_lift h _ hm _) (h.nonneg _)

theorem Bounds.mul_lift_le_lift_mul (hw : Bounds φ 𝒲) (h : Sp φ) (T : BundledTensor K V) (U : BundledTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (tn (lf J T.f) * U) := by
  classical
  rcases (h.nonneg T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.gauge h).nonneg _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (tn t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.lift_le _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_res_junction (S := kr (lf J T.f) (kr (1 * U).f w.1.f)) (T := kr (kr (lf J T.f) U.f) w.1.f)
    (Res.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.res hf).trans (hw.le_lift h (tn (lf J T.f) * U) hm f')
  rw [cj_kr_lf, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem Bounds.exists_spectralPoint_extension (hw : Bounds φ 𝒲) (h : Sp φ) : ∃ φ' : BundledTensor K (V ⊕ J) → ℝ, Sp φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : BundledTensor K V, φ' (tn (lf J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.gauge h).sp (hw.lift_one h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : BundledTensor K V, r = (φ T, 1, 1, tn (lf J T.f)) ∨
      r = (1, tn (lf J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_bound h hm U, hw.mul_lift_le_lift_mul h T U, hw.lift_mul_le_mul_lift h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem lf_cj_restriction {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : Res (lf J (cj f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right hv), zero_mul]

end AbcFoundations.Extend
