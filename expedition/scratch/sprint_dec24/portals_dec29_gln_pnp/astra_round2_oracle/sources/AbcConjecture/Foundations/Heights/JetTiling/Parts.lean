module

public import AbcConjecture.Foundations.Heights.JetTiling.TilingLaws

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.JetTiling
open JetTheory Finset

variable {n : ℕ}

theorem lev_add (a b : Fin n → ℝ≥0) (m : ℕ) : lev (fun j => a j + b j) m = lev a m + lev b m := by
  simp only [lev, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem lev_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : lev (fun j => t * a j) m = t * lev a m := by
  simp only [lev, mul_sum, mul_ite, mul_zero]

theorem lev_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    lev (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, lev (a i) m := by
  simp only [lev]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem lev_succ (a : Fin n → ℝ≥0) (j : Fin n) : lev a j = a j + lev a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, lev, lev, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem lev_of_le (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : lev a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def dig (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_dig_mul_eq {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (dig n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [dig, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [dig]
    · intro j hj
      simp [dig, Fin.val_ne_of_ne hj]

theorem lev_dig_eq_ite {m : ℕ} (hm : m ≤ n) (i : ℕ) : lev (dig n m) i = if i < m then 1 else 0 := by
  have := sum_dig_mul_eq hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [lev, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem exists_parts {a a' : Fin n → ℝ≥0} (h : Interlace a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * dig n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * dig n j i := by
  have hc : ∀ m, lev a m = lev a' m + (lev a m - lev a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, lev a' m = lev a (m + 1) + (lev a' m - lev a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => lev a' j - lev a (j + 1), fun j => lev a j - lev a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (lev a j - lev a' j) * dig n (j + 1) i = lev a i - lev a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [dig]
      · intro j hj
        simp [dig, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := lev a (i + 1)) ?_
    rw [← lev_succ, add_right_comm, add_comm _ (lev a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (lev a j - lev a' j) * dig n j i = lev a (i + 1) - lev a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [dig]
        · intro j hj
          simp [dig, Fin.val_ne_of_ne hj.symm]
      · rw [lev_of_le a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [dig, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := lev a' (i + 1)) ?_
    rw [← lev_succ, add_assoc, add_comm _ (lev a' (i + 1)), ← hc, add_comm, ← hb]

theorem mass_parts {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * dig n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * dig n j i) (κ : ℝ) : mass n κ a - mass n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (dig n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using sum_dig_mul_eq (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (dig n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using sum_dig_mul_eq (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [mass, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then dig n m q.2.2 else 0
def phi (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem phi_swap (l : Λ) (j : Fin n) : (fun q => phi α γ l j (Equiv.swap α γ q.1, q.2)) = phi γ α l j := by
  funext q
  simp only [phi, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem phi_left (hne : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    phi α γ l j (α, l', i) = if l' = l then dig n (j + 1) i else 0 := by simp [phi, gen, hne]

theorem phi_right (hne : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    phi α γ l j (γ, l', i) = if l' = l then dig n j i else 0 := by simp [phi, gen, hne.symm]

theorem phi_other {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : phi α γ l j (δ, l', i) = 0 := by
  simp [phi, gen, h, h']

def gap (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (lev (fun j => w (α, l, j)) m : ℝ) - lev (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem gap_add (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    gap α γ (w + w') l m = gap α γ w l m + gap α γ w' l m := by
  simp only [gap, Pi.add_apply, lev_add, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem gap_smul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    gap α γ (t • w) l m = t * gap α γ w l m := by
  simp only [gap, Pi.smul_apply, smul_eq_mul, lev_mul, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem gap_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    gap α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, gap α γ (w i) l m := by
  simp only [gap, Finset.sum_apply, lev_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem gap_nonneg_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ gap α γ w l m ↔ lev (fun j => w (γ, l, j)) m ≤ lev (fun j => w (α, l, j)) m := by
  rw [gap, sub_nonneg, NNReal.coe_le_coe]

theorem gap_phi (hne : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    gap α γ (phi α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [gap, phi_left hne, phi_right hne]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [lev_dig_eq_ite (m := j + 1) j.2, lev_dig_eq_ite j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, lev]

variable [Fintype σ] {η : ℝ}

def form (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η

omit [DecidableEq σ] in
theorem form_add_left (w w' u : σ × Λ × Fin n → ℝ≥0) : form η (w + w') u = form η w u + form η w' u := by
  simp only [form, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem form_smul_left (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : form η (t • w) u = t * form η w u := by
  simp only [form, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem form_comm (w u : σ × Λ × Fin n → ℝ≥0) : form η w u = form η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem form_sum_left {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    form η (∑ i ∈ S, w i) u = ∑ i ∈ S, form η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [form]
  | cons i S hi ih => rw [sum_cons, sum_cons, form_add_left, ih]

theorem form_gen (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    form η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * wd η := by
  rw [form, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_dig_mul_eq hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * wd η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem form_phi_swap (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    form η (phi γ α l j) u = form η (phi α γ l j) u - gap α γ u l j * wd η := by
  have step : ∀ δ, form η (gen δ l (j + 1)) u = form η (gen δ l j) u + lev (fun i => u (δ, l, i)) j * wd η := by
    intro δ
    rw [form_gen δ l (m := j + 1) j.2, form_gen δ l j.2.le, lev, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [phi, phi, form_add_left, form_add_left, step, step, gap]
  ring

theorem form_phi_phi (hne : α ≠ γ) (l : Λ) (j : Fin n) :
    form η (phi α γ l j) (phi α γ l j) = (2 * j + 1) * wd η := by
  have up := sum_dig_mul_eq (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * wd η) (by simp)
  have down := sum_dig_mul_eq (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * wd η) (by simp)
  nth_rw 1 [phi]
  rw [form_add_left, form_gen α l (m := j + 1) j.2, form_gen γ l j.2.le]
  simp only [phi_left hne, phi_right hne, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem form_le (h0 : 0 ≤ wd η) (h1 : wd η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    form η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem sum_phi_le (l : Λ) (j : Fin n) : ∑ q, (phi α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := sum_dig_mul_eq hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [phi, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem exists_spread_parts (hne : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : Interlace (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, mass n κ (fun j => a (α, j)) - mass n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), spread η Λ a =
      spread η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • phi α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := exists_parts ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, mass_parts h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have window : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [spread, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [phi_left hne, window, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [phi_right hne, window, or_true, ite_true, h', add_mul]
  · simp [phi_other hα hγ, hα, hγ]

end AbcFoundations.Heights.JetTiling
