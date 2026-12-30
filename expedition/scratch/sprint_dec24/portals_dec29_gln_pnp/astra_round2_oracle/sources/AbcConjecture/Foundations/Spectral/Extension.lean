module

public import AbcConjecture.Foundations.Spectral.CrossingIdentity
import AbcConjecture.Foundations.Spectral.Extension.Duality
import AbcConjecture.Foundations.Spectral.Extension.RandomPoints

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem Res.of_points [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.val (at' S id) ≤ F.val (at' T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      Res (pw n S) (kr (unitOn (A := Fin J) univ) (pw n T)) :=
  Extend.cov_of_points h0 h hη

namespace PFun
variable {P : Type} (F : PFun P)

theorem ext_random {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : PFun (P ⊕ Z), G.comap Sum.inl = F ∧
      ∀ x : Placed (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [Extend.ext_empty F σ hw1, Extend.ext_nonempty F σ hw hw1]

theorem div (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (at' T m) ≤ (1 - r) * F.val (at' T y) + r * F.val (at' T y') := by
  obtain ⟨G, hG, hle⟩ := F.ext_random (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have hold : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, comap_d]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (at' (unitOn (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.comap_d, ← F.comap_d]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.d_self] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.d_self] using hd (.inr v) (.inl (y' v))
    have tri := G.d_triangle (.inl (y v)) (.inr v) (.inl (y' v))
    rw [hold] at tri
    have cn := G.cn (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [hold]; linarith)
      (by rw [hold]; linarith) (.inl (m v))
    rw [hold, hold, hold, (h v).1, F.d_comm (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hmove := G.move_all T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have hval := hle (at' T Sum.inr)
  rw [Fintype.sum_bool] at hval
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at hmove
  calc F.val (at' T m) = G.val (at' T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (at' T Sum.inr) := hmove
    _ ≤ r * F.val (at' T y') + (1 - r) * F.val (at' T y) := hval
    _ = _ := add_comm ..

end PFun

end AbcFoundations
