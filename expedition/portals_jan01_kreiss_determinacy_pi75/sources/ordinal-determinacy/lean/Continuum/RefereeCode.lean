import Continuum.RefereeTranscript
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}


theorem coded (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (o : K.IsOrdinal) (l : Limit.NoLast K) (u : Weak.Can M K (OwnMoves.payoff M K X) .first)
    (h : A ∈ M) (a : A ⊆ omegaZ) :
    ∃ F ∈ X, ∃ G ∈ X, comparison F G = A := by
  obtain ⟨w,u⟩ := u
  obtain ⟨f,g,j,d,i,t,s⟩ := play_both w m dc k o l h
  choose p _ q _ r _ y _ b c e using fun n => (s n).2.2
  obtain ⟨x,inc,z,v⟩ := on_target m k u j i b
  obtain ⟨x',inc',z',v'⟩ := on_target m k u d t c
  refine ⟨_,z,_,z',?_⟩
  ext n
  by_cases i : n ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases i
    rw [comparison_iff]
    change (x (2*(n+1))).val ∈ (x' (2*(n+1))).val ↔ _
    rw [Nat.mul_succ,(v n).2,(v' n).2]
    have j : p n ∈ q n := by rw [← (v n).1,← (v n).2]; exact inc _ _ (by omega)
    have d : r n ∈ y n := by rw [← (v' n).1,← (v' n).2]; exact inc' _ _ (by omega)
    rcases e n with ⟨i,u⟩|⟨i,u⟩
    · exact iff_of_true ((o.mem (by rw [← (v' n).2]; exact (x' _).property)).mem_trans u d) i
    exact iff_of_false (mem_asymm ((o.mem (by rw [← (v n).2]; exact (x _).property)).mem_trans u j)) i
  exact iff_of_false (fun t => i (mem_sep.mp t).1) (fun t => i (a t))

theorem no_first (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (o : K.IsOrdinal) (l : Limit.NoLast K) (d : ModelsZF D) (p : X ⊆ D)
    (h : A ∈ M) (a : A ⊆ omegaZ) (r : A ∉ D) :
    ¬ Weak.Can M K (OwnMoves.payoff M K X) .first := by
  intro w
  obtain ⟨_,j,_,v,e⟩ := coded m dc k o l w h a
  exact r (e ▸ comparison_in d (p j) (p v))

end
end CanonicalContinuum.RefereePlay
