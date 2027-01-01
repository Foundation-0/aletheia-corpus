import Erdos1183.TreeCoupling
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic

/-! Finite monotone paths with uniform marginals for all intervals of ideals.
The construction is by a finite succession of component interchanges. -/

namespace Erdos1183.Tree

open Finset
open scoped Classical BigOperators

universe u v
variable {α : Type u} [PartialOrder α] [Fintype α] {C U C' U' : Finset α}

theorem couple_preserves (hc : C ⊆ C') (hu : U ⊆ U')
    (f : Finset α × Finset α → ℝ) :
    (𝔼 p ∈ box C U ×ˢ box C' U', f (couple U C' p)) =
    (𝔼 p ∈ box C U ×ˢ box C' U', f p) := by
  have hmaps : ∀ p ∈ box C U ×ˢ box C' U', couple U C' p ∈ box C U ×ˢ box C' U' := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hX,hY⟩ := mem_product.mp h
    obtain ⟨ha,hb,_⟩ := couple_spec hc hu hX hY
    exact mem_product.mpr ⟨ha,hb⟩
  exact expect_nbij' (couple U C') (couple U C') hmaps hmaps
    (fun p _ => couple_involutive U C' p) (fun p _ => couple_involutive U C' p)
    (fun _ _ => rfl)

theorem couple_second (hc : C ⊆ C') (hu : U ⊆ U') (h : (box C U).Nonempty)
    (f : Finset α → ℝ) :
    (𝔼 x ∈ box C U, 𝔼 y ∈ box C' U', f (couple U C' (x,y)).2) =
      𝔼 y ∈ box C' U', f y := by
  have hflip := couple_preserves hc hu (fun p => f p.2)
  rw [expect_product, expect_product] at hflip
  exact hflip.trans (expect_const h (𝔼 y ∈ box C' U', f y))

/-- Finite sample index and values of the paths are arbitrary. Only their
pointwise inclusion, interval membership and uniform marginals matter. -/
structure PathLaw (C U : ℕ → Finset α) (T : ℕ) {Ω : Type v} (s : Finset Ω)
    (p : Ω → ℕ → Finset α) : Prop where
  nonempty : s.Nonempty
  increasing : ∀ w ∈ s, Monotone (p w)
  inside : ∀ w ∈ s, ∀ t, t ≤ T → p w t ∈ box (C t) (U t)
  uniform : ∀ t, t ≤ T → ∀ f : Finset α → ℝ,
    (𝔼 w ∈ s, f (p w t)) = (𝔼 x ∈ box (C t) (U t), f x)



theorem pathLaw_exists (C U : ℕ → Finset α) (inc : Monotone C) (inu : Monotone U) (T : ℕ)
    (hne : ∀ t, t ≤ T → (box (C t) (U t)).Nonempty) :
    ∃ (Ω : Type u) (s : Finset Ω) (p : Ω → ℕ → Finset α), PathLaw C U T s p := by
  induction T with
  | zero =>
    refine ⟨_, box (C 0) (U 0), fun X _ => X, hne _ le_rfl,
            fun _ _ => monotone_const, ?_, ?_⟩
    · intro w hw t ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      exact hw
    · intro t ht f
      obtain rfl := Nat.eq_zero_of_le_zero ht
      rfl
  | succ t ih =>
    obtain ⟨Ω,s,p,hp⟩ := ih fun j hj => hne j (Nat.le_succ_of_le hj)
    let b := box (C (t+1)) (U (t+1))
    let step (X Y : Finset α) := (couple (U t) (C (t+1)) (X,Y)).2
    let p' (w : Ω × Finset α) (j : ℕ) :=
      if j ≤ t then p w.1 j else step (p w.1 t) w.2
    have hc := inc (Nat.le_succ t)
    have hu := inu (Nat.le_succ t)
    have hb : b.Nonempty := hne (t+1) le_rfl
    refine ⟨_, s ×ˢ b, p', hp.nonempty.product hb, ?_, ?_, ?_⟩
    · rintro ⟨w,Y⟩ h a c hac
      obtain ⟨hw,hY⟩ := mem_product.mp h
      have hX := hp.inside w hw t le_rfl
      have inc' := hp.increasing w hw
      dsimp [p']
      by_cases hc' : c ≤ t
      · rw [ite_eq_left (hac.trans hc'), ite_eq_left hc']
        exact inc' hac
      · rw [ite_eq_right hc']
        by_cases ha : a ≤ t
        · rw [ite_eq_left ha]
          exact (inc' ha).trans (couple_spec hc hu hX hY).2.2.2
        · rw [ite_eq_right ha]
    · rintro ⟨w,Y⟩ h j hj
      obtain ⟨hw,hY⟩ := mem_product.mp h
      by_cases hl : j ≤ t
      · simpa [p',hl] using hp.inside w hw j hl
      · obtain rfl : j = t+1 := by omega
        simpa [p', step] using (couple_spec hc hu (hp.inside w hw t le_rfl) hY).2.1
    · intro j hj f
      rw [expect_product]
      by_cases hl : j ≤ t
      · simpa only [p',ite_eq_left hl,expect_const hb] using hp.uniform j hl f
      · obtain rfl : j = t+1 := by omega
        simp only [p', Nat.not_succ_le_self]
        exact (hp.uniform t le_rfl (fun x => 𝔼 y ∈ b, f (step x y))).trans
          (couple_second hc hu (hne t (Nat.le_succ t)) f)

end Erdos1183.Tree


