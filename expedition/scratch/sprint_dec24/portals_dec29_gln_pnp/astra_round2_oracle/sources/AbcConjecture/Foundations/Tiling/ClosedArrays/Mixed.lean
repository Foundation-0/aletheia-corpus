module

public import AbcConjecture.Foundations.Tiling.Array
public import AbcConjecture.Foundations.Tiling.ClosedArrays.CausalBounds

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.ClosedArrays
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def slotLetter (z : (V → Fin m) → A) (x : ∀ s : Free V m, Ξ s.1.2) (t : V → Fin (m + 1)) (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, tileAt q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def mixed (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : Free V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (slotLetter r z x t)

theorem slotLetter_tileAt (z : (V → Fin m) → A) (x : ∀ s : Free V m, Ξ s.1.2) (q : V → Fin m) (v : V) :
    slotLetter r z x (tileAt q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, tileAt q' v = tileAt q v := ⟨q, rfl⟩
  rw [slotLetter, dite_eq_left h, tileAt_injective v h.choose_spec]

theorem slotLetter_free (z : (V → Fin m) → A) (x : ∀ s : Free V m, Ξ s.1.2) (s : Free V m) :
    slotLetter r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2

theorem slotLetter_update (z : (V → Fin m) → A) (x : ∀ s : Free V m, Ξ s.1.2) {q : V → Fin m} (a : A)
    {t : V → Fin (m + 1)} {v : V} (h : tileAt q v ≠ t) :
    slotLetter r (Function.update z q a) x t v = slotLetter r z x t v := by
  by_cases ht : ∃ q' : V → Fin m, tileAt q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [slotLetter_tileAt, slotLetter_tileAt, Function.update_of_ne fun e => h (by rw [e])]
  · rw [slotLetter, slotLetter, dite_eq_right ht, dite_eq_right ht]

theorem mixed_sum {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    mixed r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, mixed r θ fun t => G (c t) := by
  funext x
  simp only [mixed, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem ne_zero_of_mixed {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : mixed r θ G ≠ 0) (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]

variable {θ}

theorem abs_mixed_le (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : Free V m, Ξ s.1.2) :
    |(mixed r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (slotLetter r z x t) : ℝ)| := by
  rw [mixed, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]

theorem mixed_dvd (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} {N : ℕ}
    {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) (x : ∀ s : Free V m, Ξ s.1.2) :
    ∃ n : ℤ, mixed r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hθ' (q a) : ∃ k : ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using hθ'
  refine ⟨∑ z : (V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (slotLetter r z x t), ?_⟩
  simp only [mixed, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]

variable {Zi Wo : V → Type} [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)] {R ν : ℕ} (T : (∀ v, Zi v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, Zi v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, Zi v) × Fin R) → ℚ)

theorem close_eq_mixed : ((arrayObj T m R).pw ν).close u θ =
    mixed (Ξ := fun v => Fin ν → Zi v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => pw ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold slotLetter
  split_ifs <;> rfl

theorem close_power_eq_mixed_orientedPower (x) : ((arrayObj T m R).pw ν).close u θ x =
    mixed (Ξ := fun v => (Fin ν → Zi v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => orientedPower₂ ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold slotLetter
  split_ifs <;> rfl

end AbcFoundations.Tiling.ClosedArrays
