import PCurvature.Units.Defs

namespace PCurvatureTheory.Diag
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {n B B' : ℕ} {F G : List (σ → Fin p) → ℂ_[p]}

theorem IsSum.congr (h : IsSum n B F) (hB : B ≤ B') (e : ∀ w, w.length = n → G w = F w) : IsSum n B' G :=
  let ⟨J, _, ζ, x, y, h1, h2, h3, h4⟩ := h; ⟨J, _, ζ, x, y, h1.trans hB, h2, h3, fun w hw => (e w hw).trans (h4 w hw)⟩

theorem IsSum.single {ζ : ℂ_[p]} (hζ : ζ ^ (2 * p) = 1) (x y : σ → ℂ_[p]) (h : ∀ s, x s ^ p ^ n = x s ∧ y s ^ p ^ n = y s) :
    IsSum n 1 fun w : List (σ → Fin p) => ζ * ∏ s, x s ^ val w s * y s ^ (p ^ n - 1 - val w s) :=
  ⟨Unit, inferInstance, fun _ => ζ, fun _ => x, fun _ => y, by simp, fun _ => hζ, fun _ => h, by simp⟩

theorem IsSum.natCast (m : ℕ) : IsSum n m fun _ : List (σ → Fin p) => (m : ℂ_[p]) :=
  ⟨Fin m, inferInstance, 1, 1, 1, by simp, by simp, by simp, by simp⟩

theorem IsSum.add (h : IsSum n B F) (h' : IsSum n B' G) : IsSum n (B + B') fun w => F w + G w := by
  obtain ⟨J, _, ζ, x, y, h1, h2, h3, h4⟩ := h
  obtain ⟨J', _, ζ', x', y', g1, g2, g3, g4⟩ := h'
  exact ⟨J ⊕ J', inferInstance, Sum.elim ζ ζ', Sum.elim x x', Sum.elim y y', by simpa using Nat.add_le_add h1 g1, Sum.rec h2 g2, Sum.rec h3 g3,
    fun w hw => by simp [h4 w hw, g4 w hw]⟩

theorem IsSum.neg (h : IsSum n B F) : IsSum n B fun w => -F w :=
  let ⟨J, _, ζ, x, y, h1, h2, h3, h4⟩ := h; ⟨J, _, -ζ, x, y, h1, by simpa using h2, h3, fun w hw => by simp [h4 w hw]⟩

theorem IsSum.sub (h : IsSum n B F) (h' : IsSum n B' G) : IsSum n (B + B') fun w => F w - G w := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem IsSum.mul (h : IsSum n B F) (h' : IsSum n B' G) : IsSum n (B * B') fun w => F w * G w := by
  obtain ⟨J, _, ζ, x, y, h1, h2, h3, h4⟩ := h
  obtain ⟨J', _, ζ', x', y', g1, g2, g3, g4⟩ := h'
  refine ⟨J × J', inferInstance, fun i => ζ i.1 * ζ' i.2, fun i => x i.1 * x' i.2, fun i => y i.1 * y' i.2, by simpa using Nat.mul_le_mul h1 g1,
    by simp [mul_pow, h2, g2], by simp [mul_pow, h3, g3], fun w hw => ?_⟩
  simp only [h4 w hw, g4 w hw, Finset.sum_mul_sum, Fintype.sum_prod_type, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
  congr! 2; ring

theorem IsSum.sum {J : Type*} (S : Finset J) {F : J → List (σ → Fin p) → ℂ_[p]} (h : ∀ i ∈ S, IsSum n B (F i)) :
    IsSum n (S.card * B) fun w => ∑ i ∈ S, F i w := by
  induction S using Finset.cons_induction with
  | empty => simpa using IsSum.natCast (p := p) (σ := σ) (n := n) 0
  | cons a S ha ih =>
    rw [Finset.forall_mem_cons] at h
    exact (h.1.add (ih h.2)).congr (by simp [add_mul, add_comm]) (by simp)

def Traces (C C' : ℕ) (F : List (σ → Fin p) → ℂ_[p]) : Prop :=
  ∀ n > 0, IsSum n ((p ^ n) ^ C') fun w => ((p : ℂ_[p]) ^ n * ((p : ℂ_[p]) ^ n - 1)) ^ C * F w

variable {C C' D D' : ℕ}

theorem Traces.mul (h : Traces C C' F) (h' : Traces D D' G) : Traces (C + D) (C' + D') fun w => F w * G w :=
  fun n hn => ((h n hn).mul (h' n hn)).congr (pow_add ..).ge fun _ _ => by rw [pow_add, mul_mul_mul_comm]

theorem Traces.one (C : ℕ) : Traces C (2 * C) fun _ : List (σ → Fin p) => 1 := fun n _ =>
  (IsSum.natCast ((p ^ n * (p ^ n - 1)) ^ C)).congr (by rw [pow_mul, sq]; gcongr; omega) (by simp [Nat.one_le_pow _ _ hp.out.pos])

theorem Traces.add (h : Traces C C' F) (h' : Traces D D' G) : ∃ E E', Traces E E' fun w => F w + G w := by
  refine ⟨C + D, (C' + 2 * D) + (2 * C + D') + 1, fun n hn =>
    ((h.mul (.one D) n hn).add ((Traces.one C).mul h' n hn)).congr ?_ (by simp [mul_add])⟩
  have : 2 ≤ p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  refine le_trans ?_ (Nat.mul_le_mul_left _ this)
  rw [mul_two]; refine Nat.add_le_add (Nat.pow_le_pow_right ?_ ?_) (Nat.pow_le_pow_right ?_ ?_) <;> omega

theorem Traces.integral {M : Machine p σ} (h : Traces C C' F) (e : ∀ w ≠ [], ∑' i, M.word w i i = F w) : M.Integral :=
  ⟨C, C', fun n hn => (h n hn).congr le_rfl fun w hw => by rw [e w (List.ne_nil_of_length_pos (hw ▸ hn))]⟩

end PCurvatureTheory.Diag
