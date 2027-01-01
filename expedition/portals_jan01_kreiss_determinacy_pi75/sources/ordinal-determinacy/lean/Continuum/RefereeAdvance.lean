import Continuum.RefereeWrites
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


def NextRow (w : Weak.Program M K) (n : ℕ) (p q a b : Z) :=
  Advance K w.state (Positions M K) (Positions M w.state) w.rule (natZ (2*n+1))
    (natZ (2*n+2)) (natZ (2*n+3)) p q a b

theorem append (m : ModelsZF M) (k : K ∈ M) (g : IsFunc (natZ n) K X) (a : x ∈ K) :
    ∃ Y ∈ H₀, IsFunc (natZ (n+1)) K Y ∧ AddAt (natZ n) x X Y := by
  obtain ⟨l,r,rfl⟩ := posZ_onto g
  let y : Letter K := ⟨_,a⟩
  refine ⟨_,position m k (l ++ [y]),?_,add_iff.mpr (by rw [extend_pos,r])⟩
  simpa only [List.length_append,List.length_cons,List.length_nil,r] using posZ_isFunc (l ++ [y])

theorem reply (w : Weak.Program M K) (p : X ∈ H₀) (b : u ∈ w.state) :
    ∃ v ∈ w.state, ∃ y ∈ K, pair (pair X u) (pair v y) ∈ w.rule := by
  obtain ⟨l,rfl⟩ := as_list p
  obtain ⟨_,h⟩ := w.total l ⟨_,b⟩
  obtain ⟨j,i⟩ := mem_sep.mp h
  obtain ⟨_,c,_,d,rfl⟩ := mem_prod.mp j
  exact ⟨_,c,_,d,i⟩

theorem raise (o : K.IsOrdinal) (l : Limit.NoLast K) (g : IsFunc (natZ n) K X) (p : z ∈ K) :
    ∃ a ∈ K, z ∈ a ∧ ∀ t ∈ natZ n, ∀ x ∈ K, pair t x ∈ X → x ∈ a := by
  choose f i q using fun j : Fin n => (isFunc_iff.mp g).2.2 _ (natZ_lt.mpr j.isLt)
  obtain ⟨y,h,b⟩ := finite_top o l i
  obtain ⟨a,v,r⟩ := finite_top o l (f := ![z,y]) (by intro j; fin_cases j; exact p; exact h)
  refine ⟨_,v,r 0,?_⟩
  intro t e x _ j
  obtain ⟨k,d,rfl⟩ := natZ_cases e
  obtain rfl := isFunc_unique g (q ⟨k,d⟩) j
  exact (o.mem v).mem_trans (b ⟨k,d⟩) (r 1)

theorem advance (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (l : Limit.NoLast K)
    (h : Row M K w.state n p) (i : z ∈ K) :
    ∃ q, Row M K w.state (n+1) q ∧ ∃ a ∈ K, ∃ b ∈ K, z ∈ a ∧ NextRow w n p q a b := by
  obtain ⟨X,g,Y,t,rfl,d,e⟩ := h
  obtain ⟨_,a,v,r⟩ := raise o l d i
  obtain ⟨_,s,j,c⟩ := append m k d a
  obtain ⟨_,b,u⟩ := (isFunc_iff.mp e).2.2 _ (natZ_lt.mpr (by omega : 2*n+1 < 2*n+2))
  obtain ⟨_,p,_,q,f⟩ := reply w s b
  obtain ⟨_,x,y,h⟩ := append m k j q
  obtain ⟨_,t₀,e₀,r₀'⟩ := append m w.states e b
  obtain ⟨_,t₁,e₁,r₁'⟩ := append m w.states e₀ p
  refine ⟨_,⟨_,x,_,t₁,rfl,?_,?_⟩,_,a,_,q,v,_,g,_,t,rfl,d,e,r,_,x,_,t₁,rfl,
    _,s,c,h,_,b,u,_,p,_,t₀,r₀',r₁',f⟩
  · rw [show 2*(n+1)+1 = 2*n+2+1 by omega]; exact y
  rw [show 2*(n+1)+2 = 2*n+2+1+1 by omega]; exact e₁

end
end CanonicalContinuum.RefereePlay
