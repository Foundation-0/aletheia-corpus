import Continuum.BranchNodeAt
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

def Route (M w o a H R A n z : Z) :=
  (n ∈ R ∧ NodeAt M w o a H A n z true) ∨ (n ∉ R ∧ NodeAt M w o a H A n z false)

theorem route_code (w o a H R A n z : ι) :
    Expressible (fun M v =>
      Route M (v w) (v o) (v a) (v H) (v R) (v A) (v n) (v z)) := by
  exact ((Expressible.member n R).conj (node_code w o a H A n z true)).disj
    ((Expressible.member n R).neg.conj (node_code w o a H A n z false))

theorem route_iff (m : ModelsZF M) :
    Route M w₀ o₀ o₁ (Positions M w₀) R A (natZ n) z ↔ natZ (path R A n) = z := by
  unfold Route path
  by_cases u : natZ n ∈ R <;> simp [node_at m,u]

theorem path_in (m : ModelsZF M) (k : K ∈ M) (v : playZ c ∈ M)
    (r : R ∈ M) (a : A ∈ M) : playZ (c ∘ path R A) ∈ M := by
  let g := fun l : Fin 6 => some (some l)
  apply reindex m k v (route_code (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (some none) none)
    (u := ![omegaZ,natZ 0,natZ 1,Positions M omegaZ,R,A])
  · intro i; fin_cases i
    · exact m.omega_mem
    · exact natZ_mem m 0
    · exact natZ_mem m 1
    · exact positions_in m m.omega_mem
    · exact r
    exact a
  exact fun _ _ => route_iff m

def branch (σ : Strategy (Letter K)) (c : Play (Letter K)) (R A : Z) :=
  own (followsInput σ c (path R A))

theorem place_branch (m : ModelsZF M) (k : K ∈ M) (v : playZ c ∈ M)
    (w : WinsWith M K X .first σ) (b : Bounds M K {strategyZ σ} .first c)
    (r : R ∈ M) (a : A ∈ M) :
    Placed M K X c (path R A) (branch σ c R A) :=
  place m k w b (mem_singleton.mpr rfl) (strict R A) (path_in m k v r a)

theorem approaches (o : K.IsOrdinal) (u : D.IsOrdinal) (p : Placed M K X c f x₁) (g : StrictMono f)
    (h : Approaches D c) : Approaches D x₁ := by
  refine ⟨p.grows,?_,?_⟩
  · rintro (_|n)
    · exact u.isTransitive _ (h.2.1 0) p.start
    exact u.isTransitive _ (h.2.1 _) (p.below n)
  intro x i
  obtain ⟨n,t⟩ := h.2.2 _ i
  refine ⟨n+1,?_⟩
  have e := o.mem (x₁ (n+1)).property
  rcases (g.id_le n).eq_or_lt with d|d
  · exact e.mem_trans t (by simpa only [← d,id_eq] using p.above n)
  exact e.mem_trans t (e.mem_trans (h.1 _ _ d) (p.above n))

end
end CanonicalContinuum.Branches
