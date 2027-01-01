import Continuum.InternalPoints
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}
variable {D E L F U H J : Z} {κ : UniversalDet.Ord}
local notation "K₁" => κ.toZFSet
local notation "V₁" => extension M G
local notation "P₁" => poset M I R K₁ I
local notation "S₁" => inclusion P₁
variable {U₀ : Z → Prop} {le : Z → Z → Prop} {r : Z}

open CanonicalContinuum.Tag

set_option maxHeartbeats 1400000 in
theorem decode_formula :
    Expressible (fun N (v : Env (Option (Fin 3))) =>
      (∀ i ∈ v none, i ∈ v (some 0)) ∧ ∃ a ∈ v (some 1), Tag.Row (v (some 1)) (v (some 2)) a ∧
        ∀ i ∈ v (some 0), i ∈ v none ↔ Bit N (v (some 1)) (v (some 2)) a i) := by
  unfold Bit Tag.Row IndexAt LastMark Marker Match Tag.lt relates
  firstOrder

theorem decode_iff (m : ModelsZF V) (a : Def V T A) (b : Def V T X) (c : Def V T R)
    (r : ∀ y ∈ V, Decoded V A X R y ↔ y ∈ Y) (s : Y ⊆ space V A) : Def V T Y := by
  apply Def.subsets m (a.power m) s decode_formula ![A,X,R] (by
    intro i; fin_cases i; exact a; exact b; exact c)
  intro y h
  refine Iff.trans ?_ (r _ h)
  exact and_congr ⟨fun w _ i => w _ i,fun w _ i => w i⟩ Iff.rfl

theorem oldPower (d : Setting M I R κ) (g : Generic M P₁ S₁ G) (f : Class V₁ T M)
    (k : Def V₁ T K₁) (a : Def V₁ T A) (u : B ⊆ V₁)
    (r : ∀ y, Tag.Reads M V₁ K₁ A y ↔ y ⊆ A ∧ y ∈ B) : Def V₁ T (space B A) := by
  obtain ⟨X,h,c,j⟩ := points d g f k
  have m := (d.forcing d.toBoard.all.1).zf g
  apply decode_iff m a h c
  · intro y _
    rw [in_space,← r]
    constructor
    · exact fun l => ⟨X,h.1,j,c.1,l⟩
    rintro ⟨Z',_,l,_,b⟩
    have w : Z' = X := ZFSet.ext fun p => (l p).trans (j p).symm
    exact w ▸ b
  intro y t
  obtain ⟨l,n⟩ := in_space.mp t
  exact in_space.mpr ⟨l,u n⟩
end
end CanonicalContinuum.Definition
