import Erdos1183.Universal
import Mathlib.Data.Fintype.EquivFin

/-!
Checks of related formulations. None of the proofs in Erdos1183 imports
this file. In particular these statements do not enter the proof of (i).
-/
namespace FurtherChecks

open Finset Erdos1183

/-- The eventual positive-integer formulation of the linear bound.
Only nonempty sublattices are requested here. We may take n₀ = 1. -/
theorem eventual :
    ∃ C n₀ : ℕ, 0 < C ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ χ : Finset (Fin n) → Bool, ∀ L : Finset (Finset (Fin n)),
          L.Nonempty →
          (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L) →
          (∃ c : Bool, ∀ A ∈ L, χ A = c) →
          L.card ≤ C * n := by
  obtain ⟨C,w,h⟩ := one_rank_colouring
  refine ⟨C * 2 + 1,1,by omega,by decide,?_⟩
  intro n hn
  refine ⟨fun A => w A.card,?_⟩
  intro L _ hc hm
  obtain ⟨c,hm⟩ := hm
  refine (h n L c hm hc).trans ?_
  calc
    C * (n+1) ≤ C * (2*n) := Nat.mul_le_mul_left C (by omega)
    _ = C * 2 * n := (Nat.mul_assoc _ _ _).symm
    _ ≤ (C * 2 + 1) * n := Nat.mul_le_mul_right _ (by omega)

/-- The two colours can be maximized separately. This gives a finite
uniform bound on the normalized paired rank score, with no condition
relating the two sublattices. -/
theorem paired :
    ∃ (K : ℕ) (w : ℕ → Bool), ∀ n : ℕ,
      ∀ R B : Finset (Finset (Fin n)),
        Explicit.closed R → Explicit.closed B →
        (∀ A ∈ R, w A.card = true) → (∀ A ∈ B, w A.card = false) →
        R.card + B.card ≤ K * (n+1) := by
  obtain ⟨C,w,h⟩ := one_rank_colouring
  refine ⟨C+C,w,?_⟩
  intro n R B hR hB hred hblue
  rw [Nat.add_mul]
  exact Nat.add_le_add (h n R true hred hR) (h n B false hblue hB)

universe u

/-- One word works on an arbitrary ground type. The bound depends only
on the number of distinct coordinates that occur in the family. -/
theorem support :
    ∃ (C : ℕ) (w : ℕ → Bool), ∀ (α : Type u) [DecidableEq α]
      (L : Finset (Finset α)) (b : Bool),
      (∀ A ∈ L, w A.card = b) →
      (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L) →
      L.card ≤ C * ((L.biUnion id).card + 1) := by
  obtain ⟨C,w,h⟩ := one_rank_colouring
  refine ⟨C,w,?_⟩
  intro α inst L b hm hc
  let U := L.biUnion id
  let e : Fin U.card ↪ α :=
    ⟨fun i => (U.equivFin.symm i).val,
      fun _ _ hij => U.equivFin.symm.injective (Subtype.ext hij)⟩
  let g : Finset α → Finset (Fin U.card) := fun A => univ.filter fun i => e i ∈ A
  have back (A : Finset α) (ha : A ∈ L) : (g A).map e = A := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hx
      have hu : x ∈ U := mem_biUnion.mpr ⟨A,ha,hx⟩
      let i := U.equivFin ⟨x,hu⟩
      have he : e i = x :=
        congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨x,hu⟩)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩,he⟩
  have hg : Set.InjOn g (L : Set (Finset α)) := by
    intro A ha B hb heq
    exact (back A ha).symm.trans ((congrArg (Finset.map e) heq).trans (back B hb))
  have hs : (L.image g).card = L.card := card_image_of_injOn hg
  change L.card ≤ C * (U.card + 1)
  rw [← hs]
  apply h U.card (L.image g) b
  · intro I hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    have heq : (g A).card = A.card := by rw [← card_map (f := e), back A ha]
    rw [heq]
    exact hm A ha
  · intro I hi J hj
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,ht⟩ := hc A ha B hb
    exact ⟨mem_image.mpr ⟨A ∪ B,hu,by ext i; simp [g]⟩,
      mem_image.mpr ⟨A ∩ B,ht,by ext i; simp [g]⟩⟩


/-- The interval estimate used in the guide. This version exposes every
quantifier without referring to networks, flows, or type classes for
the random construction. -/
theorem intervals :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ (w : ℕ → Bool) (g : ℕ → ℝ),
      (∀ z, 0 ≤ g z) ∧ (∑ z ∈ range (N+1), g z) ≤ 64 * (N+1 : ℕ) ∧
      ∀ (α : Type) [PartialOrder α] [Fintype α] (wt : α → ℕ) (a : ℕ) (b : Bool),
      (∀ x, 0 < wt x) → a + weight wt univ ≤ N →
      (∀ I : Finset α, IsIdeal I → w (a + weight wt I) = b) →
      ((ideals α).card : ℝ) ≤ (4 + 5*K) * (weight wt univ + 1 : ℕ) +
        2*K*(∑ z ∈ range (weight wt univ + 1), g (a+z)) := by
  classical
  obtain ⟨F⟩ := Tree.Dyadic.profile_exists 64
  obtain ⟨A,C,h⟩ := World.calibrate F le_rfl (D := 4*F.c+20) le_rfl
  obtain ⟨L,hL⟩ :=
    World.certified_words_of_price h.legal (World.uniform_mixed (World.ready_for_trials h))
  refine ⟨(2:ℝ)^L+1,by positivity,?_⟩
  intro N
  obtain ⟨w,g,hg,ht,hc⟩ := hL N
  refine ⟨w,g,hg,ht,?_⟩
  intro α po fin wt a b hwt hfit hmono
  obtain ⟨P⟩ := hc α wt a b hwt (Tree.Node.root_feasible hfit hmono)
  simpa only [show (2:ℝ)*2 = 4 by norm_num, Tree.intervalCost] using
    P.estimate hwt hg (by positivity)

#print axioms intervals

#print axioms eventual
#print axioms paired
#print axioms support
end FurtherChecks

