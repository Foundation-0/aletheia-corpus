import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OrderStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace CurveLawOfOrders

variable {n : ℕ} {σ B : Type}

theorem lev_eq_add (a : Fin n → ℝ≥0) (i : Fin n) : lev a i = a i + lev a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [lev, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem lev_of_le (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : lev a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def levGap (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  lev (fun j => a (top β, j)) l - lev (fun j => a (bot β, j)) l

def layers [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, levGap top bot a x.1 x.2 • orderWeight (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem layers_top (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : layers top bot a (top β, i) = levGap top bot a β i := by
  simp only [layers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [orderWeight]
  · rintro ⟨β', j⟩ _ hne
    simp only [orderWeight]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hne (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem layers_bot (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : layers top bot a (bot β, i) = levGap top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [layers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ x : B × Fin n, levGap top bot a x.1 x.2 * orderWeight (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then levGap top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [orderWeight]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [hterm]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hne
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hne (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, levGap, lev_of_le _ (by omega), lev_of_le _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem layers_off (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : layers top bot a (r, i) = 0 := by
  simp only [layers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [orderWeight]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem gap_le {x y : Fin n → ℝ≥0} (hI : Interlace x y) (i : Fin n) :
    lev x i - lev y i ≤ x i ∧ x i - (lev x i - lev y i) = lev y i - lev x ((i : ℕ) + 1) ∧
    lev x ((i : ℕ) + 1) - lev y ((i : ℕ) + 1) ≤ y i ∧
    y i - (lev x ((i : ℕ) + 1) - lev y ((i : ℕ) + 1)) = lev y i - lev x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1', -, -⟩ := hI ((i : ℕ) + 1)
  have hx := lev_eq_add x i
  have hy := lev_eq_add y i
  have r1 : ((lev x i - lev y i : ℝ≥0) : ℝ) = lev x i - lev y i := NNReal.coe_sub h1
  have r2 : ((lev x ((i : ℕ) + 1) - lev y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = lev x ((i : ℕ) + 1) - lev y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1'
  have r3 : ((lev y i - lev x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = lev y i - lev x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (lev x i : ℝ) = x i + lev x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (lev y i : ℝ) = y i + lev y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3' : (lev x ((i : ℕ) + 1) : ℝ) ≤ lev y i := NNReal.coe_le_coe.mpr h3
  have h1'' : (lev y ((i : ℕ) + 1) : ℝ) ≤ lev x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1'
  have l1 : lev x i - lev y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have l3 : lev x ((i : ℕ) + 1) - lev y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, l3, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, r3]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub l3, r2, r3]; linarith

theorem layers_le (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, Interlace (fun i => a (top β, i)) fun i => a (bot β, i)) : layers top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [layers_top top bot hinj]
      exact (gap_le (hI β) i).1
    · rw [layers_bot top bot hinj]
      exact (gap_le (hI β) i).2.2.1
  · push Not at h
    rw [layers_off top bot a r h]
    simp

theorem rest_row (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, Interlace (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - layers top bot a) (top β, i) = (a - layers top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, layers_top top bot hinj, layers_bot top bot hinj]
  exact (gap_le (hI β) i).2.1.trans (gap_le (hI β) i).2.2.2.symm

end CurveLawOfOrders

open CurveLawOfOrders

theorem curveLawOfOrders_holds : CurveLawOfOrders := by
  intro hLip hFW hBox hConst hOW hStd hTransferStatement₂ hOrb hNL p _ _ W n ζ ξ κ hn hp2 hEx hTor hTr hFR hWA
  refine hLip p W n ξ κ ζ hFR (hFW p W n ξ κ ζ hFR ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have hone : ∀ x : B × Fin n, ∃ c, IsWitness ξ κ Z w top bot N s a
      (levGap top bot a x.1 x.2 • orderWeight (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hne : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := hTransferStatement₂ hNL p W n ζ ξ κ hn hp2 hEx hTor hTr hFR
      (hStd hNL hOrb p W n ζ ξ κ hn hp2 hEx hTor hTr hFR hWA) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : JetTheory.Kb p)) (Finset.univ.image fun v => ((N v : Witt p).coeff 0 : JetTheory.Kb p)))
      hne hU hF
    exact ⟨_, hOW p W n ξ κ ζ hFR Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using hone
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, IsWitness ξ κ Z w top bot N s a
      (∑ x ∈ S, levGap top bot a x.1 x.2 • orderWeight (top x.1) (bot x.1) x.2 + (a - layers top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, hConst p W n ξ κ ζ hFR Z w top bot k N s a _ hU hF hinj (rest_row top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, hBox p W n ξ κ ζ hFR Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← layers, add_tsub_cancel_of_le (layers_le top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end AbcNumberFields.DegreeFree.Continued.Curve
