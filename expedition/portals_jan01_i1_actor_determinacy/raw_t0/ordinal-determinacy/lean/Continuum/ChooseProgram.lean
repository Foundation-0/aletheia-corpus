import Continuum.Joined
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y
local notation "Σ₀" => states seat M X A Y
open CanonicalContinuum.Matrix
local notation "H₀" => scripts seat M X A Y
local notation "Req" => Weak.request Σ₀ X H₀
variable {z₀ : ℕ → Z} {n₀ : ℕ}

structure Legal (seat : Seat) (M X A Y : Z) (x : Play (Letter X)) (z : ℕ → Z) : Prop where
  start : z 0 = o₀
  response : ∀ n, turn n = seat → pair (z (n+1)) (x n).val ∈
    Weak.request (states seat M X A Y) X (scripts seat M X A Y) (posZ (prefixAt x n)) (z n)
  skip : ∀ n, turn n ≠ seat → z (n+1) = z n

theorem first_turn (b : Seat) : ∃ k : ℕ, turn k = b ∧ ∀ j < k, turn j ≠ b := by
  cases b with
  | first => exact ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | second =>
    refine ⟨1,rfl,?_⟩
    intro j h
    obtain rfl : j = 0 := by omega
    decide

theorem select_program (m : ModelsZF M) (l : Y ∈ M) (a : Legal seat M X A Y x₁ z₀) :
    ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, Good B h H ∧
      (∀ n, ∃ r ∈ B, Link B h H (z₀ n) r) ∧
      ∀ n, turn n = seat → ∃ r ∈ B, ∃ s ∈ B,
        Link B h H (z₀ n) r ∧ Link B h H (z₀ (n+1)) s ∧
        Message M H (posZ (prefixAt x₁ n)) r s (x₁ n).val := by
  obtain ⟨k,w,e⟩ := first_turn seat
  have start (n : ℕ) (v : n ≤ k) : z₀ n = o₀ := by
    induction n with
    | zero => exact a.start
    | succ n ih =>
      rw [a.skip _ (e n v)]
      exact ih (by omega)
  obtain ⟨B,b,h,y,H,t,u,r,c,s,d,j,g,f⟩ := exit_rule m l (a.response _ w)
  have tagged (n : ℕ) (v : k < n) : ∃ s ∈ B, z₀ n = tag B h H s := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with rfl | i
      · exact ⟨s,d,g⟩
      obtain ⟨q,p,r₀⟩ := ih i
      by_cases a₀ : turn n = seat
      · obtain ⟨C,_,j,_,L,_,_,_,_,x,l₁,lk,m₁,_⟩ := exit_rule m l (a.response _ a₀)
        rw [r₀] at lk
        rcases lk with ⟨q₀,_⟩|q₀
        · exact (tag_ne q₀).elim
        obtain ⟨rfl,rfl,rfl,_⟩ := tag_eq.mp q₀
        exact ⟨x,l₁,m₁⟩
      exact ⟨q,p,(a.skip _ a₀).trans r₀⟩
  refine ⟨B,b,h,y,H,t,u,?_,?_⟩
  · intro n
    rcases le_or_gt n k with i|i
    · exact ⟨h,y,.inl ⟨start _ i,rfl⟩⟩
    obtain ⟨x,p,q⟩ := tagged n i
    exact ⟨x,p,.inr q⟩
  intro n i
  rcases lt_trichotomy n k with v|rfl|v
  · exact (e n v i).elim
  · exact ⟨r,c,s,d,j,.inr g,f⟩
  obtain ⟨q,p,r₀⟩ := tagged n v
  obtain ⟨C,_,j,_,L,_,_,r',l₂,x,l₁,lk,m₁,p₁⟩ := exit_rule m l (a.response _ i)
  rw [r₀] at lk
  rcases lk with ⟨q₀,_⟩|q₀
  · exact (tag_ne q₀).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := tag_eq.mp q₀
  exact ⟨q,p,x,l₁,.inr r₀,.inr m₁,p₁⟩

end
end CanonicalContinuum.Referee
