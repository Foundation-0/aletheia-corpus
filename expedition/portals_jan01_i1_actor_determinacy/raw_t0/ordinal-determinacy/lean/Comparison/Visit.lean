import Comparison.Append

/-! Later visits admit queries about any fixed finite set of
coordinates. Every surviving tuple extends an opening tuple. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

variable {x₀ : Play (Letter C)}

theorem wide (sub : C ⊆ moves D I Y U) (sh : Shrinks x₀)
    (g : Grows I (Positions D Y) x₀) (d : Arena D I Y U) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ Arity I Y (Positions D Y) (natZ n) (x₀ (2*k+1)).val := by
  induction k with
  | zero =>
    obtain ⟨i,hi,h⟩ := arity (sub (x₀ (2*0+1)).property)
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨_,Nat.zero_le _,h⟩
  | succ k ih =>
    obtain ⟨n,le,h⟩ := ih
    have r := sub (x₀ (2*k+2)).property
    obtain ⟨i,hi,b⟩ := arity r
    obtain ⟨j,rfl⟩ := omegaZ_cases hi
    obtain ⟨a,ha,t,ht,e⟩ := entries d r
    have odd : turn (2*k+1) ≠ .first := by rw [show turn (2*k+1) = .second from player_turn .second k]; decide
    obtain ⟨_,_,s,p⟩ := g _ odd a ha t ht e
    have lt := length_lt (h.fn s) (b.fn e) p
    have same : 2*(k+1) = 2*k+2 := by omega
    rw [same]
    exact ⟨_,by omega,fun _ u => b _ (sh _ ((next_turn _).mpr odd) u)⟩

structure Witness (D I Y U H A b f : Z) : Prop where
  index : b ∈ I
  play : f ∈ sequences D Y
  start : Fits (Positions D Y) b f A
  visits : ∀ T ∈ H, T ⊆ links D I Y U → ∀ k : ℕ,
    ∃ n : ℕ, k ≤ n ∧ ∃ R ∈ H, R ∈ moves D I Y U ∧
      Arity I Y (Positions D Y) (natZ n) R ∧
      (∀ i ∈ I, ∀ t ∈ Positions D Y, pair i t ∈ R → Fits (Positions D Y) i t A) ∧
      ∃ S ∈ H, S ∈ moves D I Y U ∧ Fits (Positions D Y) b f S ∧
        ((∃ Z', pair R Z' ∈ T) → pair R S ∈ T)

def tasks (D I Y U H : Z) := H ∩ powers D (links D I Y U)

theorem local_reply (tr : M.IsTransitive) (sub : H ⊆ M) (c : Closed M H)
    (h : T ∈ H) (s : T ⊆ links D I Y U) (a : R ∈ H) (e : pair R S ∈ T) :
    ∃ z ∈ H ∩ moves D I Y U, pair R z ∈ T := by
  obtain ⟨z,hz,k⟩ := c.request tr sub h a e
  exact ⟨_,mem_inter.mpr ⟨hz,(links_iff.mp (s k)).1.2⟩,k⟩

theorem visit (d : Arena D I Y U) (hm : M ∈ D) (tr : M.IsTransitive) (sub : H ⊆ M)
    (c : Closed M H) (fair : Fair (tasks D I Y U H) F)
    {x : Play (Letter (H ∩ moves D I Y U))}
    (dir : Directed (H ∩ moves D I Y U) A (links D I Y U) (tasks D I Y U H) F x)
    (g : Grows I (Positions D Y) x) (sh : Shrinks x) (hit : Realized D I Y x) :
    ∃ b f, Witness D I Y U H A b f := by
  obtain ⟨b,hb,f,hf,ok⟩ := hit
  refine ⟨b,f,hb,hf,dir.1 ▸ ok 0,?_⟩
  intro T ht t k
  have job : T ∈ tasks D I Y U H := mem_inter.mpr
    ⟨ht,mem_powers.mpr ⟨d.zf.trans _ hm (sub ht),t⟩⟩
  obtain ⟨r,le,j⟩ := fair.2 _ job k
  have odd : turn (2*r+1) ≠ .first := by rw [show turn (2*r+1) = .second from player_turn .second r]; decide
  have action := dir.2 _ odd T job (by rw [show (2*r+1)/2 = r by omega]; exact j)
  obtain ⟨n,lt,ar⟩ := wide (fun _ h => (mem_inter.mp h).2) sh g d r
  obtain ⟨rh,rs⟩ := mem_inter.mp (x (2*r+1)).property
  obtain ⟨sh',ss⟩ := mem_inter.mp (x (2*r+2)).property
  refine ⟨_,le.trans lt,_,rh,rs,ar,?_,_,sh',ss,ok _,?_⟩
  · intro i hi a ha e
    rw [← dir.1]
    exact fits_earlier hi sh g (Nat.zero_le (2*r+1)) ⟨_,ha,e,fun _ l => l⟩
  · rintro ⟨_,e⟩
    exact action.2 (local_reply tr sub c ht t rh e)

theorem directed_grows (fair : Fair J F) {x : Play (Letter C)}
    (dir : Directed C A (links D I Y U) J F x) : Grows I (Positions D Y) x := by
  intro n odd
  obtain ⟨T,ht,k⟩ := (isFunc_iff.mp fair.1).2.2 _ (natZ_in_omega (n/2))
  exact (links_iff.mp (dir.2 _ odd T ht k).1).2

end Tuples

end
end UniversalDet.TA
