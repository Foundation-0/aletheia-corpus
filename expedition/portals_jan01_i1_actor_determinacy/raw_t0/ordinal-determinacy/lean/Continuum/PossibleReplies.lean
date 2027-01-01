import Continuum.ApproxGround
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G

/-- Discard ambiguous entries of the table at each individual condition.
This loses no actual reply if the evaluation is single-valued. -/
def Decides (B T i p y : Z) := pair (pair i y) p ∈ T ∧
  ∀ z ∈ B, pair (pair i z) p ∈ T → z = y

def replies (P A B T : Z) := (prod A B).sep fun z =>
  ∃ i ∈ A, ∃ y ∈ B, z = pair i y ∧ ∃ p ∈ P, Decides B T i p y

def decisions (P B T i : Z) := (prod P B).sep fun z =>
  ∃ p ∈ P, ∃ y ∈ B, z = pair p y ∧ Decides B T i p y

theorem reply_iff : pair i y ∈ replies P A B T ↔
    i ∈ A ∧ y ∈ B ∧ ∃ p ∈ P, Decides B T i p y := by
  constructor
  · intro h
    obtain ⟨_,j,l,x,k',e,b'⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨l,k',b'⟩
  rintro ⟨l,k',b'⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,k'⟩,_,l,_,k',rfl,b'⟩

theorem decision_iff : pair p y ∈ decisions P B T i ↔
    p ∈ P ∧ y ∈ B ∧ Decides B T i p y := by
  constructor
  · intro h
    obtain ⟨_,j,l,x,k',e,b'⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨l,k',b'⟩
  rintro ⟨l,k',b'⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,k'⟩,_,l,_,k',rfl,b'⟩

theorem replies_mem (m : ModelsZF M) (a' : A ∈ M) (b' : B ∈ M) (p' : P ∈ M) (l : T ∈ M) :
    replies P A B T ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ i ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair i y ∧
      ∃ p ∈ v (some 2), Decides (v (some 1)) (v (some 3)) i p y) := by
    unfold Decides; firstOrder <;> apply Limit.pair_link
  exact e.sep m (m.product a' b') ![A,B,P,T] (by
    intro i; fin_cases i; exact a'; exact b'; exact p'; exact l)

theorem decisions_mem (m : ModelsZF M) (p' : P ∈ M) (b' : B ∈ M) (k' : i ∈ M) (l : T ∈ M) :
    decisions P B T i ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair p y ∧
      Decides (v (some 1)) (v (some 3)) (v (some 2)) p y) := by
    unfold Decides; firstOrder <;> apply Limit.pair_link
  exact e.sep m (m.product p' b') ![P,B,i,T] (by
    intro n; fin_cases n; exact p'; exact b'; exact k'; exact l)

theorem includes (g : Generic M P R G) (s' : F ⊆ prod A B)
    (u : ∀ ⦃i x y⦄, pair i x ∈ F → pair i y ∈ F → x = y)
    (e : F = readBits (prod A B) G T) : F ⊆ replies P A B T := by
  intro z v
  obtain ⟨i,a',y,b',rfl⟩ := mem_prod.mp (s' v)
  obtain ⟨_,p,k',l⟩ := mem_sep.mp (show pair i y ∈ readBits (prod A B) G T from e ▸ v)
  refine reply_iff.mpr ⟨a',b',p,g.cond _ k',l,?_⟩
  intro x h t'
  exact u (e.symm ▸ (show pair i x ∈ readBits (prod A B) G T from
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a',h⟩,p,k',t'⟩)) v

theorem unique_reply (h : pair p x ∈ decisions P B T i) (k' : pair p y ∈ decisions P B T i) :
    x = y :=
  (decision_iff.mp k').2.2.2 x (decision_iff.mp h).2.1 (decision_iff.mp h).2.2.1
end
end CanonicalContinuum.Gap
