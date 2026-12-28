import DiscreteHodgeExpanders.AlonBoppana
import DiscreteHodgeExpanders.Equilibrium

/-!
# Tools for explicit graphs

Eigenspace dimensions, annihilating products and girth.
-/

namespace DiscreteHodgeExpanders

open Graph

variable {n : Nat}

/-- The kernel of `A - c I` is the eigenspace of `c`. -/
theorem eigenspace_dim {S : Mat n n} {c : Rat} {k : Nat}
    (h : HasDim (fun x => mv (shift S c) x = 0) k) : HasDim (fun x => mv S x = c * x) k := by
  have e : ∀ x : Vec n, mv (shift S c) x = 0 ↔ mv S x = c * x := by
    intro x; rw [mv_shift]
    constructor
    · exact vec_eq_of_sub
    · intro h; rw [h]; funext i; simp only [vsub_apply, vzero_apply]; grind
  obtain ⟨b, h1, h2, h3⟩ := h
  exact ⟨b, fun i => (e _).mp (h1 i), h2, fun x hx => h3 x ((e x).mpr hx)⟩

/-- Product of the matrices `S - r I` over a list of candidate eigenvalues. -/
def annih (S : Mat n n) : List Rat → Mat n n
  | [] => delta
  | r :: l => mm (annih S l) (shift S r)

/-- Product of the numbers `μ - r`. -/
def rootProd (μ : Rat) : List Rat → Rat
  | [] => 1
  | r :: l => rootProd μ l * (μ - r)

theorem annih_eigen {S : Mat n n} {μ : Rat} {x : Vec n} (h : mv S x = μ * x) :
    ∀ l, mv (annih S l) x = rootProd μ l * x
  | [] => by unfold annih rootProd; rw [mv_delta]; funext i; simp only [smul_apply]; grind
  | r :: l => by
    unfold annih rootProd
    have e : mv (shift S r) x = (μ - r) * x := by
      rw [mv_shift, h]; funext i; simp only [vsub_apply, smul_apply]; grind
    rw [mv_mm, e, mv_smul, annih_eigen h l]; funext i; simp only [smul_apply]; grind

/-- If the product over a list vanishes then every eigenvalue lies in the list. -/
theorem eigenvalue_in_roots {S : Mat n n} {l : List Rat} (hz : ∀ i j, annih S l i j = 0)
    {μ : Rat} {x : Vec n} (hx : x ≠ 0) (h : mv S x = μ * x) : rootProd μ l = 0 := by
  have h1 := annih_eigen h l
  have h2 : mv (annih S l) x = 0 := by
    funext i; show fsum _ = 0
    rw [fsum_congr (g := fun _ => 0), fsum_zero]; intro j; rw [hz i j]; grind
  by_cases e : rootProd μ l = 0
  · exact e
  · exfalso; apply hx; funext i
    have h3 := congrFun (h1.symm.trans h2) i
    simp only [smul_apply, vzero_apply] at h3
    rcases Rat.mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 e
    · exact h4

/-! ## Cycles and girth -/

/-- Consecutive adjacency from `a` through the list `l` and on to `z`. -/
def Graph.chain (G : Graph n) (a : Fin n) : List (Fin n) → Fin n → Bool
  | [], z => G.adj a z
  | b :: l, z => G.adj a b && G.chain b l z

/-- A cycle: at least three distinct vertices, consecutive ones adjacent, closing up. -/
def Graph.IsCycle (G : Graph n) : List (Fin n) → Prop
  | [] => False
  | a :: l => 2 ≤ l.length ∧ (a :: l).Nodup ∧ G.chain a l a = true

/-- The shortest cycle has length `g`. -/
def Graph.HasGirth (G : Graph n) (g : Nat) : Prop :=
  (∃ l, G.IsCycle l ∧ l.length = g) ∧ ∀ l, G.IsCycle l → g ≤ l.length

theorem girth_ge_five (G : Graph n)
    (h3 : ∀ a b, G.adj a b = true → ∀ c, G.adj b c = true → G.adj c a = false)
    (h4 : ∀ a b, G.adj a b = true → ∀ c, G.adj b c = true → ∀ d, G.adj c d = true →
      G.adj d a = true → a = c ∨ b = d) : ∀ l, G.IsCycle l → 5 ≤ l.length
  | [], h => h.elim
  | [_], h => absurd h.1 (by simp)
  | [_, _], h => absurd h.1 (by simp)
  | [a, b, c], h => by
    obtain ⟨_, _, h⟩ := h
    simp only [Graph.chain, Bool.and_eq_true] at h
    have := h3 a b h.1 c h.2.1
    rw [h.2.2] at this; cases this
  | [a, b, c, d], h => by
    obtain ⟨_, hn, h⟩ := h
    simp only [Graph.chain, Bool.and_eq_true] at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    rcases h4 a b h.1 c h.2.1 d h.2.2.1 h.2.2.2 with e | e
    · exact absurd e hn.1.2.1
    · exact absurd e hn.2.1.2.1
  | _ :: _ :: _ :: _ :: _ :: _, _ => by simp only [List.length_cons]; omega

end DiscreteHodgeExpanders
