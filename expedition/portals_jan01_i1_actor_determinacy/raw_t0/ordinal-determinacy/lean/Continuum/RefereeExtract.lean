import Continuum.RefereeBoth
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

variable {h₀ : ℕ → Z}
def recordAt (x : Play (Letter K)) (r : Play (Letter B)) (n : ℕ) :=
  pair (posZ (prefixAt x (2*n+1))) (posZ (prefixAt r (2*n+2)))

theorem NextRow.increases (e : NextRow w n (pair X Y) (pair U T) a b) :
    X ⊆ U ∧ Y ⊆ T := by
  obtain ⟨_,_,_,_,i,_,_,_,_,_,_,_,j,_,_,c,d,_,_,_,_,_,_,_,v,z,_⟩ := e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  exact ⟨fun _ t => d.2.1 _ (c.2.1 _ t),fun _ t => z.2.1 _ (v.2.1 _ t)⟩

theorem extract (m : ModelsZF M) (k : K ∈ M) (s : seqZ f ∈ M)
    (e : ∀ n, NextRow w n (f n) (f (n+1)) (g n) (h₀ n)) :
    ∃ (x : Play (Letter K)) (r : Play (Letter b₀)), playZ x ∈ M ∧ playZ r ∈ M ∧
      ∀ n, f n = recordAt x r n := by
  choose X i Y j d a b using fun n => (e n).source
  have l (n) : X n ⊆ X (n+1) ∧ Y n ⊆ Y (n+1) := by
    have y := e n
    rw [d n,d (n+1)] at y
    exact y.increases
  rw [show f = fun n => pair (X n) (Y n) from funext d] at s
  obtain ⟨u,v⟩ := split_seq m (positions_in m k) (positions_in m w.states) i j s
  obtain ⟨x,p,c⟩ := merge m k u (fun n => 2*n+1) (by intro; omega) a (fun n => (l n).1)
  obtain ⟨r,q,t⟩ := merge m w.states v (fun n => 2*n+2) (by intro; omega) b (fun n => (l n).2)
  exact ⟨x,r,p,q,fun n => by rw [d n,c n,t n]; rfl⟩

theorem read_prefix (h : pair (natZ n) a ∈ posZ (prefixAt x₁ l)) : (x₁ n).val = a := by
  obtain ⟨_,_,t⟩ := (Match.history_mem _ _ _).mp h
  obtain ⟨i,j⟩ := pair_inj.mp t
  obtain rfl := natZ_inj.mp i
  exact j.symm

theorem extend_history (x : Play (Letter K)) (n : ℕ) :
    posZ (prefixAt x (n+1)) = insert (pair (natZ n) (x n).val) (posZ (prefixAt x n)) := by
  rw [join_prefix,extend_pos,show (prefixAt x n).length = n by simp [prefixAt]]

end
end CanonicalContinuum.RefereePlay
