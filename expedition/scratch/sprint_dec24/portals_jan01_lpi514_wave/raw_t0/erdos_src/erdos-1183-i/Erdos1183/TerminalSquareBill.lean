import Erdos1183.TerminalSquareExtract

/-! A direct fair-letter quote pays the square guard uniformly
on any event with the indicated single-row deficit bound. -/

namespace Erdos1183.Terminal.Run.Square
open Finset Law
open scoped Classical
noncomputable section

variable {β Ω : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {G : ℤ → β} {X : Ω → Finset ℕ}
variable {k M g : ℕ} {v : RunRow} {S A : Finset ℕ} {p : Name k} {b : ℝ}

def rowIndex (k : ℕ) := (Fintype.equivFinOfCardEq (α := Fin k × Fin k)
  (by simp : Fintype.card (Fin k × Fin k) = k*k)).symm

def points (v : RunRow) (p : Name k) :=
  univ.biUnion fun i : Fin (k*k) => v.sites (start p (rowIndex k i))

theorem Seen.inside (h : Seen G S M v p) : points v p ⊆ S := by
  exact biUnion_subset.mpr fun i _ =>
    (mem_success.mp (h.1 (rowIndex k i))).2 v (by simp)

theorem Seen.request (h : Seen G S M v p) (ha : S ⊆ A)
    (hg : ∀ j ∈ success S M [v], g ≤ keyCount G (v.sites j)) :
    ReadSize G G A (k*k*(v.gaps+1)) (k*k*g) (k*k*g) (points v p) := by
  let J (i : Fin (k*k)) := start p (rowIndex k i)
  have hd : Pairwise fun i j => Disjoint (offsetKeys G (offsets v) (J i))
      (offsetKeys G (offsets v) (J j)) :=
    fun _ _ hne => h.2 ((rowIndex k).injective.ne hne)
  refine ReadSize.join (fun _ _ h => h) hd
    (Y := fun i => v.sites (J i)) (fun i => covered_row _ _) ?_
  intro i
  have hi : J i ∈ success S M [v] := h.1 _
  exact ⟨((mem_success.mp hi).2 v (by simp)).trans ha,sites_le _ _,hg _ hi,hg _ hi⟩

theorem price (hk : 0 < k) (hb : 0 ≤ b)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ success (X ω) M [v], g ≤ keyCount G (v.sites j))
    (hq : Quote μ B X G G A (k*k*(v.gaps+1)) (k*k*g) (k*k*g) b) :
    μ.P {ω | ω ∈ B ∧ ¬ SquareLaw G (verticalPositions (X ω) M v) k v.gaps v.step} ≤
      ((M+1:ℕ):ℝ)^(2*k+1)*b := by
  let E (p : Name k) := {ω | ω ∈ B ∧ Seen G (X ω) M v p}
  have hm (p : Name k) : μ.P (E p) ≤ b := by
    by_cases h : (E p).Nonempty
    · obtain ⟨ω,hω⟩ := h
      refine (μ.P_mono ?_).trans (hq _ (hω.2.request (ha ω hω.1) (hg ω hω.1)))
      exact fun _ hx => ⟨hx.1,hx.2.inside⟩
    unfold Law.P
    exact (μ.E_mono (g := fun _ => 0)
      (fun x => (ind_of_notMem (show x ∉ E p from fun h' => h ⟨_,h'⟩)).le)).trans
        ((μ.E_const 0).le.trans hb)
  refine (μ.union_bound (names k M) E ?_).trans ?_
  · intro ω hω
    obtain ⟨p,hp,hs⟩ := extract hk hω.2
    exact ⟨p,hp,hω.1,hs⟩
  refine (sum_le_sum fun p _ => hm p).trans ?_
  rw [sum_const,nsmul_eq_mul,names_card,Nat.cast_pow]

end
end Erdos1183.Terminal.Run.Square
