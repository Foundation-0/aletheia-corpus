import Continuum.Bridge
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

def Short (M : Z) (κ : UniversalDet.Ord) (X : Z) :=
  ∃ α < κ, ∃ F ∈ M, Approx.Surjects α.toZFSet X F

def Tests (P S X T F i p : Z) :=
  ∃ x ∈ X, pair i x ∈ F ∧
    (pair x p ∈ T ∨ ∀ r ∈ P, relates S r p → pair x r ∉ T)

def Resolved (_P S T x p : Z) :=
  pair x p ∈ T ∨ ∀ r, relates S r p → pair x r ∉ T

theorem Resolved.mono {P S : Z} (b : Base M P S)
    (v : ∀ r q, relates S r q → pair x q ∈ T → pair x r ∈ T)
    (a : Resolved P S T x p) (l : relates S q p) : Resolved P S T x q :=
  a.imp (v q p l) (fun k r w => k r (b.chain w l))

namespace Arena
variable (d : Arena M I R κ)
include d

theorem simultaneous (g : Generic M P₀ S₀ G) (a : X ∈ M) (w : Short M κ X)
    (h : T ∈ M) (v : Down X S₀ T) : ∃ p ∈ G, ∀ x ∈ X, Resolved P₀ S₀ T x p := by
  obtain ⟨α,k,F,f,t⟩ := w
  let Y := α.toZFSet
  let D := (prod Y P₀).sep fun z => ∃ i ∈ Y, ∃ p ∈ P₀, z = pair i p ∧ Tests P₀ S₀ X T F i p
  have e : Expressible (fun _ (u : Option (Fin 6) → Z) =>
      ∃ i ∈ u (some 0), ∃ p ∈ u (some 1), u none = pair i p ∧
        Tests (u (some 1)) (u (some 2)) (u (some 3)) (u (some 4)) (u (some 5)) i p) := by
    unfold Tests relates
    firstOrder
  have m := d.base.model
  have b := d.forcing d.toBoard.all.1
  have y := d.small_level k
  have dd : D ∈ M := e.sep m (m.product y b.order.conditions) ![Y,P₀,S₀,X,T,F] (by
    intro i; fin_cases i
    · exact y
    · exact b.order.conditions
    · exact b.order.order
    · exact a
    · exact h
    · exact f)
  have dense : DenseAt Y P₀ S₀ D := by
    intro i hi p hp
    obtain ⟨x,hx,u⟩ := (isFunc_iff.mp t.1).2.2 i hi
    obtain ⟨q,l,z⟩ := dense_bit b hp x T
    have r := b.left l
    exact ⟨q,r,l,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,r⟩,i,hi,q,r,rfl,x,hx,u,
      z.imp_right (fun n r hr k j => n ⟨r,hr,k,j⟩)⟩⟩
  obtain ⟨p,hp,u⟩ := meet_ordinal b y (history d.zfc y) (d.ordinal_closed k) g dd dense
  refine ⟨p,hp,?_⟩
  intro x hx
  obtain ⟨i,hi,z⟩ := t.2 x hx
  obtain ⟨q,_,l,s⟩ := u i hi
  obtain ⟨_,_,_,_,_,eq,x',_,r,o⟩ := mem_sep.mp s
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have eq' : x' = x := isFunc_unique t.1 r z
  subst x'
  exact o.imp (v hx l) (fun f r k => f _ (b.left k) (b.chain k l))

theorem short_absolute (g : Generic M P₀ S₀ G) (a : X ∈ M) (w : Short M κ X)
    (y : B ∈ extension M G) (s : B ⊆ X) : B ∈ M := by
  obtain ⟨α,k,F,f,t⟩ := w
  exact d.old_subsets k a g f t y s

end Arena

end
end CanonicalContinuum.Coding
