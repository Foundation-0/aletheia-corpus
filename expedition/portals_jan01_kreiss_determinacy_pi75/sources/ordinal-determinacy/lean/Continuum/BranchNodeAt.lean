import Continuum.BranchNode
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

def Child (M w o A i p q : Z) (d : Bool) :=
  (¬ (i ∈ A ↔ d = true) ∧ Doubling M w o p q) ∨
  ((i ∈ A ↔ d = true) ∧ ∃ y ∈ w, Doubling M w o p y ∧ Succ y q)

def NodeAt (M w o a H A n z : Z) (d : Bool) :=
  ∃ F ∈ H, pair o a ∈ F ∧ pair n z ∈ F ∧
    ∀ i ∈ n, ∃ j ∈ w, Succ i j ∧ ∃ p ∈ w, ∃ q ∈ w,
      pair i p ∈ F ∧ pair j q ∈ F ∧ Child M w o A i p q d

theorem child_iff (m : ModelsZF M) (d : Bool) :
    Child M w₀ o₀ A (natZ n) (natZ (node A d n)) q d ↔ natZ (node A d (n+1)) = q := by
  rw [node,Child]
  split
  · rename_i h
    simp only [h,not_true_eq_false,false_and,true_and,false_or]
    constructor
    · rintro ⟨_,_,u,t⟩
      obtain rfl := (doubling_iff m _ _).mp u
      exact (succ_iff _ _).mp t
    exact fun e => ⟨_,natZ_in_omega _,(doubling_iff m _ _).mpr rfl,(succ_iff _ _).mpr e⟩
  rename_i h
  simp only [h,not_false_eq_true,false_and,true_and,or_false,Nat.add_zero]
  exact doubling_iff m _ _

theorem node_code (w o a u A n z : ι) (d : Bool) :
    Expressible (fun M v => NodeAt M (v w) (v o) (v a) (v u) (v A) (v n) (v z) d) := by
  unfold NodeAt Child Doubling Succ
  cases d <;> simp <;> firstOrder

theorem node_at (m : ModelsZF M) (d : Bool) :
    NodeAt M w₀ o₀ o₁ (Positions M w₀) A (natZ n) z d ↔ natZ (node A d n) = z := by
  constructor
  · rintro ⟨F,h,a,p,s⟩
    obtain ⟨_,_,g⟩ := (mem_sep.mp h).2
    have v (t) (i : t ≤ n) : pair (natZ t) (natZ (node A d t)) ∈ F := by
      induction t with
      | zero => exact a
      | succ t ih =>
        obtain ⟨_,_,u,_,_,_,_,b,c,e⟩ := s _ (natZ_lt.mpr i)
        obtain rfl := (succ_iff _ _).mp u
        obtain rfl := isFunc_unique g (ih (by omega)) b
        obtain rfl := (child_iff m d).mp e
        exact c
    exact isFunc_unique g (v n le_rfl) p
  rintro rfl
  let x : Play (Letter omegaZ) := fun i => ⟨_,natZ_in_omega (node A d i)⟩
  let b := prefixAt x (n+1)
  have v (t) (i : t ≤ n) : pair (natZ t) (natZ (node A d t)) ∈ posZ b := by
    apply (posZ_iff _ _ _).mpr
    refine ⟨by simp [b,prefixAt]; omega,?_⟩
    unfold b prefixAt; rw [List.getElem_ofFn]
  refine ⟨_,position m m.omega_mem b,v 0 (Nat.zero_le _),v n le_rfl,?_⟩
  intro i h
  obtain ⟨t,l,rfl⟩ := natZ_cases h
  exact ⟨_,natZ_in_omega _,(succ_iff t _).mpr rfl,_,natZ_in_omega _,_,natZ_in_omega _,
    v t l.le,v (t+1) l,(child_iff m d).mpr rfl⟩

end
end CanonicalContinuum.Branches
