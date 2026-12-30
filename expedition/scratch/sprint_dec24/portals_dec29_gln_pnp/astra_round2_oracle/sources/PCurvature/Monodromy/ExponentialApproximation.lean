import PCurvature.Hull.Use.Main

namespace PCurvatureTheory.Monodromy
open Hull Filter Real
variable {σ V V' E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [SeminormedAddCommGroup E]

def Close (T : Set E) (η : ℝ) (x : E) : Prop := ∃ y ∈ T, ‖x - y‖ ≤ η

namespace Close
variable {T T' : Set E} {η η' r s : ℝ} {x y : E}

theorem mono (h : Close T η x) (le : η ≤ η') : Close T η' x := h.imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem subset (h : Close T η x) (le : T ⊆ T') : Close T' η x := h.imp fun _ h => ⟨le h.1, h.2⟩

theorem of_norm_le (h : Close T η y) (le : ‖x - y‖ ≤ η') : Close T (η' + η) x :=
  h.imp fun _ h => ⟨h.1, (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add le h.2)⟩

variable [NormedSpace ℂ E]

theorem smul (h : Close {x | Combo T s x} η x) (c : ℂ) : Close {x | Combo T (‖c‖ * s) x} (‖c‖ * η) (c • x) := by
  obtain ⟨y, h, le⟩ := h
  exact ⟨c • y, Combo.smul c h, by rw [← smul_sub, norm_smul]; gcongr⟩

theorem combo' {S : Set V} {x : V} (f : V →ₗ[ℂ] E) (h : Combo S r x) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (h' : ∀ y ∈ S, Close {x | Combo T s x} η (f y)) : Close {x | Combo T (r * s) x} (r * η) (f x) := by
  induction h with
  | zero => exact ⟨0, by simpa using Combo.zero, by simp⟩
  | mem h => simpa using h' _ h
  | add _ _ a b =>
    obtain ⟨a, ha, la⟩ := a; obtain ⟨b, hb, lb⟩ := b
    rw [add_mul, add_mul, map_add]
    exact ⟨a + b, Combo.add ha hb, by rw [add_sub_add_comm]; exact norm_add_le_of_le la lb⟩
  | smul c _ a => simpa [mul_assoc] using a.smul c
  | mono _ le a => exact (a.mono (by gcongr)).subset fun _ h => Combo.mono h (by gcongr)

theorem _root_.PCurvatureTheory.Monodromy.combo_mem {I : Submodule ℂ V} {x : V} (h : Combo (I : Set V) r x) : x ∈ I := by
  induction h with
  | zero => simp
  | mem h => exact h
  | add _ _ a b => exact add_mem a b
  | smul c _ a => exact I.smul_mem c a
  | mono _ _ a => exact a

theorem combo {S : Set V} {x : V} {I : Submodule ℂ E} (f : V →ₗ[ℂ] E) (h : Combo S r x) (hη : 0 ≤ η)
    (h' : ∀ y ∈ S, Close I η (f y)) : Close I (r * η) (f x) :=
  (combo' f h zero_le_one hη fun y hy => (h' y hy).subset fun _ => Combo.mem).subset fun _ => combo_mem

theorem smul' {I : Submodule ℂ E} (h : Close I η x) (c : ℂ) : Close I (‖c‖ * η) (c • x) :=
  ((h.subset (T' := {x | Combo (I : Set E) 1 x}) fun _ => Combo.mem).smul c).subset fun _ => combo_mem

end Close

theorem combo_subset {S S' : Set V} {r x} (h : Combo S r x) (le : S ⊆ S') : Combo S' r x := by
  simpa using h.trans (fun _ h => .mem (le h)) zero_le_one

theorem combo_multilinear [Fintype σ] (T : MultilinearMap ℂ (fun _ : σ => V) V') {S : Set V} {S' : Set V'} {r : ℝ} (hr : 0 ≤ r)
    (hS : ∀ x : σ → V, (∀ s, x s ∈ S) → T x ∈ S') {x : σ → V} (h : ∀ s, Combo S r (x s)) : Combo S' (r ^ Fintype.card σ) (T x) := by
  classical
  suffices ∀ (t : Finset σ) (x : σ → V), (∀ s ∈ t, Combo S r (x s)) → (∀ s ∉ t, x s ∈ S) → Combo S' (r ^ t.card) (T x) from
    this .univ x (fun s _ => h s) (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun x _ h => by simpa using Combo.mem (hS x (by simpa using h))
  | insert a t ha ih =>
    intro x h h'
    have := ((h a (by simp)).map (T.toLinearMap x a)).trans (S' := S') (s := r ^ t.card) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ih (Function.update x a y) (by grind) (by grind)) (by positivity)
    simpa [ha, pow_succ'] using this

variable {N : ℕ} {a b c x y : ℝ}

theorem exp_le (h : a ≤ b) : exp (a * N) ≤ exp (b * N) := by gcongr

theorem mul_le_exp (hx : x ≤ exp (a * N)) (hy : y ≤ exp (b * N)) (h : a + b ≤ c := by linarith) (h0 : 0 ≤ y := by positivity) :
    x * y ≤ exp (c * N) :=
  (mul_le_mul hx hy h0 (exp_nonneg _)).trans (by rw [← exp_add, ← add_mul]; exact exp_le h)

theorem pow_le_exp (hx : x ≤ exp (a * N)) (n : ℕ) (h0 : 0 ≤ x := by positivity) : x ^ n ≤ exp (n * a * N) := by
  rw [mul_assoc, exp_nat_mul]; gcongr

theorem add_le_exp (hN : 1 ≤ N) (hx : x ≤ exp (a * N)) (hy : y ≤ exp (b * N)) (ha : a + 1 ≤ c := by linarith) (hb : b + 1 ≤ c := by linarith) :
    x + y ≤ exp (c * N) := by
  have : 2 ≤ exp (1 * N) := by linarith [add_one_le_exp (1 * N), (Nat.one_le_cast (α := ℝ)).2 hN]
  have : 2 * exp ((c - 1) * N) ≤ exp (c * N) := mul_le_exp this le_rfl
  linarith [exp_le (N := N) (le_sub_iff_add_le.2 ha), exp_le (N := N) (le_sub_iff_add_le.2 hb)]

theorem poly_le (K : ℝ) (n : ℕ) : ∀ᶠ N : ℕ in atTop, K * N ^ n ≤ exp (1 * N) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_exp_atTop (n := n)).const_mul_left K).bound one_pos)] with N h
  exact (le_abs_self _).trans (by simpa using h)

theorem const_le (K : ℝ) : ∀ᶠ N : ℕ in atTop, K ≤ exp (1 * N) := by simpa using poly_le K 0

theorem card_le (σ : Type) [Fintype σ] [DecidableEq σ] (K : ℝ) (w : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * Fintype.card (Unit × (σ → Fin (w * N))) ≤ exp (1 * N) := by
  simpa [mul_pow, mul_assoc] using poly_le (K * w ^ Fintype.card σ) (Fintype.card σ)

theorem norm_sum_le_card [Fintype σ] {f : σ → E} (h : ∀ s, ‖f s‖ ≤ x) : ‖∑ s, f s‖ ≤ Fintype.card σ * x :=
  (norm_sum_le_of_le _ fun s _ => h s).trans (by simp)

end PCurvatureTheory.Monodromy
