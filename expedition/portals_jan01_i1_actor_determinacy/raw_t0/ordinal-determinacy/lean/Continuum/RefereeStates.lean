import Continuum.RefereeMerge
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

def cell (M K B : Z) := prod (Positions M K) (Positions M B)

def FitsRow (K B H V i j p : Z) :=
  ∃ X ∈ H, ∃ Y ∈ V, p = pair X Y ∧ IsFunc i K X ∧ IsFunc j B Y

def states (M K B : Z) := (prod (cell M K B) (cell M K B)).sep fun t =>
  ∃ n ∈ omegaZ, ∃ i ∈ omegaZ, pair n i ∈ rounds .second ∧ ∃ j ∈ omegaZ, Succ i j ∧
    ∃ p ∈ cell M K B, ∃ q ∈ cell M K B, t = pair p q ∧
      FitsRow K B (Positions M K) (Positions M B) i j p ∧
      FitsRow K B (Positions M K) (Positions M B) i j q

theorem cell_in (m : ModelsZF M) (k : K ∈ M) (b : B ∈ M) : cell M K B ∈ M :=
  m.product (positions_in m k) (positions_in m b)

theorem states_in (m : ModelsZF M) (k : K ∈ M) (b : B ∈ M) : states M K B ∈ M := by
  let f := fun i : Fin 7 => some i
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ n ∈ v (f 0), ∃ i ∈ v (f 0), pair n i ∈ v (f 1) ∧ ∃ j ∈ v (f 0), Succ i j ∧
      ∃ p ∈ v (f 2), ∃ q ∈ v (f 2), v none = pair p q ∧
        FitsRow (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) i j p ∧
        FitsRow (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) i j q) := by
    unfold FitsRow Succ; firstOrder
  have c := cell_in m k b
  exact e.sep m (m.product c c)
    ![omegaZ,rounds .second,cell M K B,K,B,H₀,V₀] (by
      intro i; fin_cases i
      · exact m.omega_mem
      · exact rounds_mem m _
      · exact c
      · exact k
      · exact b
      · exact positions_in m k
      exact positions_in m b)

def Row (M K B : Z) (n : ℕ) (p : Z) :=
  FitsRow K B (Positions M K) (Positions M B) (natZ (2*n+1)) (natZ (2*n+2)) p

theorem Row.mem (p₀ : Row M K B n p) : p ∈ cell M K B := by
  obtain ⟨_,i,_,j,rfl,_⟩ := p₀
  exact pair_mem_prod.mpr ⟨i,j⟩

theorem states_iff :
    t ∈ states M K B ↔ ∃ n p q, t = pair p q ∧ Row M K B n p ∧ Row M K B n q := by
  constructor
  · intro h
    obtain ⟨_,_,i,_,_,a,_,_,t,_,_,_,_,rfl,b,c⟩ := mem_sep.mp h
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    obtain rfl := (rounds_at _ _ _).mp a
    obtain rfl := (succ_iff _ _).mp t
    exact ⟨n,_,_,rfl,b,c⟩
  rintro ⟨n,_,_,rfl,u,v⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u.mem,v.mem⟩,_,natZ_in_omega n,_,natZ_in_omega _,
    (rounds_at _ _ _).mpr rfl,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,_,u.mem,_,v.mem,rfl,u,v⟩

theorem Row.index (h : Row M K B n p) (g : Row M K B l p) : n = l := by
  obtain ⟨_,_,_,_,rfl,i,_⟩ := h
  obtain ⟨_,_,_,_,e,j,_⟩ := g
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have t := natZ_inj.mp (equal_length i j)
  omega

end
end CanonicalContinuum.RefereePlay
