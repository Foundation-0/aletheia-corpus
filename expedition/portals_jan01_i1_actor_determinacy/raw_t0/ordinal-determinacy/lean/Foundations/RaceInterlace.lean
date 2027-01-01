import Foundations.RaceSupports

/-! Interlace the even and odd cuts, turning separate descent
conditions for them into the full descent test. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}

def mix (f g : ℕ → Z) (i : ℕ) := if i % 2 = 0 then f (i / 2) else g (i / 2)

theorem even (f g : ℕ → Z) (n : ℕ) : mix f g (2*n) = f n := by
  rw [mix,ite_eq_left (by omega),show 2*n/2 = n by omega]

theorem odd (f g : ℕ → Z) (n : ℕ) : mix f g (2*n+1) = g n := by
  rw [mix,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

theorem cases_nat {p : ℕ → Prop} (a : ∀ n, p (2*n)) (b : ∀ n, p (2*n+1)) : ∀ n, p n := by
  intro n
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · exact e.symm ▸ a (n/2)
  exact e.symm ▸ b (n/2)

theorem rises {W L : ℕ → Z} (h : ∀ n, Lift.Rich (W n) (L n))
    (g : ∀ n, L n ∈ L (n+1)) : ∀ i n, i < n → L i ∈ L n := by
  intro i n l
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|k
    · exact g _
    exact (h _).level.trans _ (g n) (ih k)

structure Interlace (C : Z) (W V L J A B : ℕ → Z) : Prop where
  evenMark : ∀ n, Mark C (W n) (A n)
  oddMark : ∀ n, Mark C (V n) (B n)
  left : ∀ n, L n ∈ C ∧ L n ∈ A n ∧ L n ∈ B n ∧ Lift.Rich (W n) (L n)
  right : ∀ n, J n ∈ C ∧ J n ∈ B n ∧ J n ∈ A (n+1) ∧ Lift.Rich (V n) (J n)
  order : ∀ n, L n ∈ J n ∧ J n ∈ L (n+1)
  first : ∀ n, (V n = W n ∧ B n ∈ A n) ∨
    ∃ l < n, ∃ I ∈ C, I ∈ B l ∧ I ∈ J l ∧ ∃ j, graphOn (V l) j ∈ C ∧
      Copy.Shift (V l) (W n) (V n) I (L n) j ∧ B n ∈ j (B l)
  second : ∀ n, ∃ I ∈ C, I ∈ A n ∧ I ∈ L n ∧ ∃ j, graphOn (W n) j ∈ C ∧
    Copy.Shift (W n) (V n) (W (n+1)) I (J n) j ∧ A (n+1) ∈ j (A n)

theorem Interlace.descent {W V L J A B : ℕ → Z} (h : Interlace C W V L J A B) :
    Descent C (mix W V) (mix L J) (mix A B) := by
  have r : ∀ n, Lift.Rich (mix W V n) (mix L J n) := by
    apply cases_nat <;> intro n
    · rw [even,even]; exact (h.left n).2.2.2
    rw [odd,odd]; exact (h.right n).2.2.2
  refine ⟨?_,?_,?_,?_,r,rises r ?_,?_⟩
  · apply cases_nat <;> intro n
    · rw [even,even]; exact h.evenMark n
    rw [odd,odd]; exact h.oddMark n
  · apply cases_nat <;> intro n
    · rw [even]; exact (h.left n).1
    rw [odd]; exact (h.right n).1
  · apply cases_nat <;> intro n
    · rw [even,even]; exact (h.left n).2.1
    rw [odd,odd]; exact (h.right n).2.1
  · apply cases_nat <;> intro n
    · rw [even,odd]; exact (h.left n).2.2.1
    rw [odd,show 2*n+1+1 = 2*(n+1) by omega,even]; exact (h.right n).2.2.1
  · apply cases_nat <;> intro n
    · rw [even,odd]; exact (h.order n).1
    rw [odd,show 2*n+1+1 = 2*(n+1) by omega,even]; exact (h.order n).2
  apply cases_nat <;> intro n
  · simp only [even,odd]
    rcases h.first n with g|⟨l,e,I,a,b,c,j,q,t,z⟩
    · exact .inl g
    refine .inr ⟨2*l+1,by omega,I,a,?_⟩
    simp only [odd]
    exact ⟨b,fun _ => c,j,q,t,z⟩
  obtain ⟨I,a,b,c,j,q,t,z⟩ := h.second n
  refine .inr ⟨2*n,by omega,I,a,?_⟩
  simp only [show 2*n+1+1 = 2*(n+1) by omega,even,odd]
  exact ⟨b,fun _ => c,j,q,t,z⟩

end
end UniversalDet.Foundations.Race
