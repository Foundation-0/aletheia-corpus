import Conjectures.GrekosTypicalOrder.GapFinal5

/-!
# Magnitudes of the labels
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

def Mx : ℕ := O.sup id
def Sg (xv : Var → ℕ) : ℕ := ((smallsL O b c q).map xv).sum
def E0 (K : ℕ) : ℕ := q * (K + 1) + Mx O + b + 1

structure Win (xv : Var → ℕ) (J K W : ℕ) : Prop where
  hs : ∀ v ∈ smallsL O b c q, J < xv v ∧ xv v < J + 1 + q * (K + 1)
  hn : denF O b c q * W * (1 + Sg O b c q xv) ≤ xv Var.n
  hu : ∀ v ∈ usL O b c q, numF O b c q v * xv Var.n / denF O b c q ≤ xv v ∧
    xv v < numF O b c q v * xv Var.n / denF O b c q + q * (K + 1)
  hW : 4 * E0 O b q K + 2 * J + 20 ≤ W

theorem denF_pos : 100 ≤ denF O b c q := by
  unfold denF KK; omega

theorem numF_le {a : Y} (ha : a ∈ Ysel O b c q) : 2 * numF O b c q (Var.u a) ≤ denF O b c q := by
  have h1 : idxU O b c q a < (Ysel O b c q).card := by
    unfold idxU
    have := List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)
    simpa using this
  simp only [numF, denF, KK]; omega

theorem Mx_le {o : ℕ} (ho : o ∈ O) : o ≤ Mx O := Finset.le_sup (f := id) ho

theorem Sg_ge {xv : Var → ℕ} {v : Var} (hv : v ∈ smallsL O b c q) : xv v ≤ Sg O b c q xv :=
  List.le_sum_of_mem (List.mem_map.2 ⟨v, hv, rfl⟩)

theorem Nbig {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) :
    denF O b c q * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) ≤ xv Var.n := by
  refine le_trans ?_ hw.hn
  have h1 := hw.hW
  have : 4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20 ≤ W * (1 + Sg O b c q xv) := by
    have : W * (1 + Sg O b c q xv) = W + W * Sg O b c q xv := by ring
    rw [this]
    have h2 : 4 * Sg O b c q xv ≤ W * Sg O b c q xv := Nat.mul_le_mul_right _ (by omega)
    omega
  calc _ ≤ denF O b c q * (W * (1 + Sg O b c q xv)) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem usL_mem {a : Y} (ha : a ∈ Ysel O b c q) : Var.u a ∈ usL O b c q := by
  simp only [usL, List.mem_map, Finset.mem_toList]
  exact ⟨a, ha, rfl⟩

theorem u_facts {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) {a : Y}
    (ha : a ∈ Ysel O b c q) :
    denF O b c q * xv (Var.u a) ≤ numF O b c q (Var.u a) * xv Var.n + denF O b c q * (q * (K + 1)) ∧
    numF O b c q (Var.u a) * xv Var.n ≤ denF O b c q * xv (Var.u a) + denF O b c q ∧
    J < xv (Var.u a) ∧ 2 * (numF O b c q (Var.u a) * xv Var.n) ≤ denF O b c q * xv Var.n := by
  obtain ⟨h1, h2⟩ := hw.hu _ (usL_mem O b c q ha)
  have hD := denF_pos O b c q
  have hN := Nbig O b c q hw
  set P := numF O b c q (Var.u a) * xv Var.n with hP
  have hdm := Nat.div_add_mod P (denF O b c q)
  have hml := Nat.mod_lt P (show 0 < denF O b c q by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : denF O b c q * xv (Var.u a) ≤ denF O b c q * (P / denF O b c q + q * (K + 1)) :=
      Nat.mul_le_mul_left _ h2.le
    rw [Nat.mul_add] at this
    omega
  · have : denF O b c q * (P / denF O b c q) ≤ denF O b c q * xv (Var.u a) := Nat.mul_le_mul_left _ h1
    omega
  · have hnum : 46 ≤ numF O b c q (Var.u a) := by simp only [numF, KK]; omega
    have : (2 * J + 20) ≤ P / denF O b c q := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (2 * J + 20) * denF O b c q ≤ numF O b c q (Var.u a) * ((2 * J + 20) * denF O b c q) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ = numF O b c q (Var.u a) * (denF O b c q * (2 * J + 20)) := by ring
        _ ≤ numF O b c q (Var.u a) * xv Var.n := Nat.mul_le_mul_left _ (by nlinarith [hN])
    omega
  · have := Nat.mul_le_mul_right (xv Var.n) (numF_le O b c q ha)
    rw [hP]; linarith

theorem sL_mem {p : ℕ} (hp : p ∈ O.erase b) : Var.s p ∈ smallsL O b c q := by
  simp only [smallsL, List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList]
  exact Or.inl ⟨p, hp, rfl⟩

theorem zL_mem : Var.z ∈ smallsL O b c q := by simp [smallsL]

theorem tL_mem {i : ℕ} (hi : i < ell O b c q) : Var.t i ∈ smallsL O b c q := by
  simp only [smallsL, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]
  exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- Values of `D`-labels. -/
theorem Yval {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) {a : Y} (ha : a ∈ Dy O b) :
    0 ≤ evalV xv a.form ∧ evalV xv a.form ≤ (Mx O : ℤ) + Sg O b c q xv ∧
      (∀ p, a = Sum.inr p → (J : ℤ) < evalV xv a.form) := by
  unfold Dy at ha
  rcases Finset.mem_union.1 ha with h | h
  · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
    simp only [Y.form, evalV_const]
    refine ⟨by positivity, ?_, fun p' h' => by cases h'⟩
    have := Mx_le O ho
    have : (0 : ℤ) ≤ Sg O b c q xv := by positivity
    exact_mod_cast (by omega : o ≤ Mx O + Sg O b c q xv)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    simp only [Y.form, evalV_var]
    have h1 := (hw.hs _ (sL_mem O b c q hp)).1
    have h2 := Sg_ge O b c q (xv := xv) (sL_mem O b c q hp)
    refine ⟨by positivity, ?_, fun p' h' => ?_⟩
    · have : (0 : ℤ) ≤ Mx O := by positivity
      exact_mod_cast (by omega : xv (Var.s p) ≤ Mx O + Sg O b c q xv)
    · cases h'
      exact_mod_cast h1

theorem E0_ge (K : ℕ) : q * (K + 1) ≤ E0 O b q K ∧ Mx O ≤ E0 O b q K ∧ b ≤ E0 O b q K ∧
    1 ≤ E0 O b q K := by
  unfold E0; omega

theorem Rset_val {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) {h : RL}
    (hh : h ∈ Rset O b c q) :
    0 ≤ evalV xv (h.form b) ∧ ((∀ o, h ≠ RL.y (Sum.inl o)) → (J : ℤ) < evalV xv (h.form b)) ∧
      (denF O b c q : ℤ) * evalV xv (h.form b) ≤
        (ordO O b c q h : ℤ) * xv Var.n + (denF O b c q : ℤ) * (E0 O b q K + Sg O b c q xv) := by
  have hD := denF_pos O b c q
  have hDz : (0 : ℤ) ≤ denF O b c q := by positivity
  have e0 := E0_ge O b q K
  have hSg : (0 : ℤ) ≤ Sg O b c q xv := by positivity
  have hE : (0 : ℤ) ≤ E0 O b q K := by positivity
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · obtain ⟨y1, y2, y3⟩ := Yval O b c q hw ha
    refine ⟨y1, fun hne => ?_, ?_⟩
    · cases a with
      | inl o => exact absurd rfl (hne o)
      | inr p => exact y3 p rfl
    · simp only [RL.form, ordO]
      have : evalV xv a.form ≤ E0 O b q K + Sg O b c q xv := by
        have : (Mx O : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.1
        linarith
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left this hDz
  · have hm := zL_mem O b c q
    have h1 := (hw.hs _ hm).1
    have h2 := Sg_ge O b c q (xv := xv) hm
    simp only [RL.form, evalV_var, ordO]
    refine ⟨by positivity, fun _ => by exact_mod_cast h1, ?_⟩
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_left ?_ hDz
    have : (xv Var.z : ℤ) ≤ Sg O b c q xv := by exact_mod_cast h2
    linarith
  · obtain ⟨u1, u2, u3, u4⟩ := u_facts O b c q hw ha
    simp only [RL.form, evalV_var, ordO]
    refine ⟨by positivity, fun _ => by exact_mod_cast u3, ?_⟩
    have : (denF O b c q : ℤ) * xv (Var.u a) ≤ (numF O b c q (Var.u a) : ℤ) * xv Var.n +
        denF O b c q * (q * (K + 1)) := by exact_mod_cast u1
    have h3 : (q * (K + 1) : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.1
    nlinarith
  · obtain ⟨u1, u2, u3, u4⟩ := u_facts O b c q hw ha
    have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    obtain ⟨y1, y2, y3⟩ := Yval O b c q hw haD
    have hN := Nbig O b c q hw
    simp only [RL.form, evalV_sub, evalV_var, evalV_const, ordO]
    have hnum := numF_le O b c q ha
    have hn' : (denF O b c q * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) : ℤ) ≤ xv Var.n := by
      exact_mod_cast hN
    have u1' : (denF O b c q : ℤ) * xv (Var.u a) ≤ (numF O b c q (Var.u a) : ℤ) * xv Var.n +
        denF O b c q * (q * (K + 1)) := by exact_mod_cast u1
    have u2' : (numF O b c q (Var.u a) : ℤ) * xv Var.n ≤ denF O b c q * xv (Var.u a) + denF O b c q := by
      exact_mod_cast u2
    have u4' : 2 * ((numF O b c q (Var.u a) : ℤ) * xv Var.n) ≤ denF O b c q * xv Var.n := by
      exact_mod_cast u4
    have h3 : (q * (K + 1) : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.1
    have h4 : (b : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.1
    have h5 : (1 : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.2
    have hsub : ((denF O b c q - numF O b c q (Var.u a) : ℕ) : ℤ) =
        (denF O b c q : ℤ) - numF O b c q (Var.u a) := by
      rw [Nat.cast_sub (by omega)]
    -- 2u ≤ N + 2 q (K+1)
    have h6 : 2 * (xv (Var.u a) : ℤ) ≤ xv Var.n + 2 * (q * (K + 1)) := by
      have : (denF O b c q : ℤ) * (2 * xv (Var.u a)) ≤ (denF O b c q : ℤ) * (xv Var.n + 2 * (q * (K + 1))) := by
        nlinarith
      exact le_of_mul_le_mul_left this (by exact_mod_cast (by omega : 0 < denF O b c q))
    have hN100 : (100 * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) : ℤ) ≤ xv Var.n := by
      refine le_trans ?_ hn'
      have : (100 : ℤ) ≤ denF O b c q := by exact_mod_cast hD
      have h0 : (0 : ℤ) ≤ 4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20 := by positivity
      nlinarith
    refine ⟨?_, fun _ => ?_, ?_⟩
    · linarith
    · linarith
    · rw [hsub]
      have : (0 : ℤ) ≤ denF O b c q * (b + evalV xv a.form) := by positivity
      nlinarith
  · have hm := tL_mem O b c q (Finset.mem_range.1 hi)
    have h1 := (hw.hs _ hm).1
    have h2 := Sg_ge O b c q (xv := xv) hm
    simp only [RL.form, evalV_var, ordO]
    refine ⟨by positivity, fun _ => by exact_mod_cast h1, ?_⟩
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_left ?_ hDz
    have : (xv (Var.t i) : ℤ) ≤ Sg O b c q xv := by exact_mod_cast h2
    linarith

theorem Isel_val {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) {e : FItem}
    (he : e ∈ Isel O b c q) :
    0 ≤ evalV xv (e.form b) ∧
      ((∀ o, e ≠ FItem.r (Sum.inl (RL.y (Sum.inl o)))) → (J : ℤ) < evalV xv (e.form b)) := by
  have hD := denF_pos O b c q
  have hN := Nbig O b c q hw
  have hn' : (denF O b c q * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) : ℤ) ≤ xv Var.n := by
    exact_mod_cast hN
  have e0 := E0_ge O b q K
  have hN100 : (100 * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) : ℤ) ≤ xv Var.n := by
    refine le_trans ?_ hn'
    have : (100 : ℤ) ≤ denF O b c q := by exact_mod_cast hD
    have h0 : (0 : ℤ) ≤ 4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20 := by positivity
    nlinarith
  have hSg : (0 : ℤ) ≤ Sg O b c q xv := by positivity
  rcases Isel_cases O b c q he with ⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨h1, h2, i, j, rfl⟩
  · obtain ⟨v1, v2, _⟩ := Rset_val O b c q hw hh
    refine ⟨by simpa [FItem.form, Item.form] using v1, fun hne => ?_⟩
    have := v2 (fun o ho => hne o (by rw [ho]))
    simpa [FItem.form, Item.form] using this
  · have hz := zL_mem O b c q
    have ht := tL_mem O b c q hi
    have z2 := Sg_ge O b c q (xv := xv) hz
    have t2 := Sg_ge O b c q (xv := xv) ht
    have hz' : (xv Var.z : ℤ) ≤ Sg O b c q xv := by exact_mod_cast z2
    have ht' : (xv (Var.t i) : ℤ) ≤ Sg O b c q xv := by exact_mod_cast t2
    have hb : (b : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.1
    simp only [FItem.form, kForm, evalV_sub, evalV_var, evalV_const]
    refine ⟨by linarith, fun _ => by linarith⟩
  · obtain ⟨hs, hij⟩ := Isel_l O b c q he
    obtain ⟨m1, m2, _, _, _, hord⟩ := id hs
    obtain ⟨a1, _, a3⟩ := Rset_val O b c q hw m1
    obtain ⟨b1, _, b3⟩ := Rset_val O b c q hw m2
    have hlt := Qf_lt m1 m2
    rw [← hij] at hlt
    have t1 := Sg_ge O b c q (xv := xv) (tL_mem O b c q hlt.1)
    have t2 := Sg_ge O b c q (xv := xv) (tL_mem O b c q hlt.2)
    have t1' : (xv (Var.t i) : ℤ) ≤ Sg O b c q xv := by exact_mod_cast t1
    have t2' : (xv (Var.t j) : ℤ) ≤ Sg O b c q xv := by exact_mod_cast t2
    have hord' : ((ordO O b c q h1 + ordO O b c q h2 + 1 : ℕ) : ℤ) * xv Var.n ≤
        (denF O b c q : ℤ) * xv Var.n := by
      have : ((ordO O b c q h1 + ordO O b c q h2 + 1 : ℕ) : ℤ) ≤ denF O b c q := by
        exact_mod_cast hord
      exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at hord'
    have hb : (b : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.1
    have hb0 : (0 : ℤ) ≤ b := by positivity
    have hDz : (100 : ℤ) ≤ denF O b c q := by exact_mod_cast hD
    simp only [FItem.form, lForm, Pr.sum, evalV_sub, evalV_add, evalV_var, evalV_const]
    have key : (denF O b c q : ℤ) * ((xv Var.n : ℤ) + b - (evalV xv (h1.form b) + evalV xv (h2.form b)) -
        (xv (Var.t i) + xv (Var.t j))) ≥
        (xv Var.n : ℤ) - 2 * denF O b c q * (E0 O b q K + Sg O b c q xv) - 2 * denF O b c q * Sg O b c q xv := by
      have hD0 : (0 : ℤ) ≤ denF O b c q := by positivity
      have := mul_le_mul_of_nonneg_left t1' hD0
      have := mul_le_mul_of_nonneg_left t2' hD0
      nlinarith
    have hbig : (denF O b c q : ℤ) * (J : ℤ) <
        (xv Var.n : ℤ) - 2 * denF O b c q * (E0 O b q K + Sg O b c q xv) -
          2 * denF O b c q * Sg O b c q xv := by
      have hn'' : (denF O b c q : ℤ) * (4 * E0 O b q K + 4 * Sg O b c q xv + 2 * J + 20) ≤ xv Var.n := hn'
      nlinarith
    have hpos : (0 : ℤ) < denF O b c q := by positivity
    have : (J : ℤ) < (xv Var.n : ℤ) + b - (evalV xv (h1.form b) + evalV xv (h2.form b)) -
        (xv (Var.t i) + xv (Var.t j)) := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hpos.le
      linarith
    have hJ : (0 : ℤ) ≤ J := by positivity
    exact ⟨by linarith, fun _ => this⟩

end

end GapForms

end GrekosTypicalOrder
