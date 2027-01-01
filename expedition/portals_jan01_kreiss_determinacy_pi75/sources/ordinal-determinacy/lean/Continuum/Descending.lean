import Continuum.TagDefinition
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}

open CanonicalContinuum.Tag
variable {β₀ κ : UniversalDet.Ord}
variable {F H : Z}
local notation "M₁" => extension B F
local notation "V₁" => extension M₁ G
local notation "I₁" => vertices B β₀
local notation "R₁" => relation B β₀
local notation "K₁" => κ.toZFSet
local notation "P₁" => poset M₁ I₁ R₁ K₁ I₁
local notation "S₁" => inclusion P₁


theorem coding_descent (a : Arena M I R κ)
    (g : Generic M (poset M I R κ.toZFSet I) (inclusion (poset M I R κ.toZFSet I)) G)
    (i : Def M U I) (r : Def M U R) (k : Def M U κ.toZFSet)
    (w : ∀ x ∈ extension M G, T x → Def M U x) :
    Descent M (extension M G) T U := by
  have m := a.base.model
  have p := recipe a.toBoard i r k
  exact descent (a.forcing i.1) g (decides a g) p (p.incl m) ((i.product k m).power m) w

structure First (B P R t F : Z) : Prop where
  ground : ModelsZFC B
  count : (B : Set Z).Countable
  order : GroundOrder B P R
  greatest : IsTop P R t
  closed : LiteralClosed B P R
  hom : RelativeHomogeneous B P R {t}
  generic : Generic B P R F
  conditions : OD B P
  relation : OD B R
  top : OD B t

theorem Def.enlarge (d : Def M T x) (s : ∀ y, T y → U y) : Def M U x :=
  d.compose fun _ a b => parameter a (s _ b)

theorem Def.of_old (h : B ⊆ M) (d : Def B T x) : Def M (Def B T) x :=
  parameter (h d.1) d

namespace First
variable (u : First B P R t F)
include u

theorem base : Base B P R := ⟨u.ground.1,u.order⟩
theorem shared : Shared B M₁ := step u.ground u.count u.order u.greatest u.closed u.generic

theorem first_descent (s : ∀ y : Z, y.IsOrdinal → T y) :
    Descent B M₁ (Def B T) T :=
  descent u.base u.generic (decides_of_homogeneous u.base u.greatest u.hom u.generic)
    ((od_iff.mp u.conditions).enlarge s) ((od_iff.mp u.relation).enlarge s)
    ((od_iff.mp u.top).enlarge s) (fun _ _ h => h)

theorem descend (s : ∀ y : Z, y.IsOrdinal → T y)
    (a : Arena M₁ I₁ R₁ κ) (h : β₀ + Ordinal.omega0 < κ)
    (g : Generic M₁ P₁ S₁ G) (w : ∀ x ∈ V₁, T x → x ∈ B) : Descent B V₁ T T := by
  have k := (u.shared.ordinals _).mp a.levels
  have l : Tag.length β₀ ∈ B := u.ground.1.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  have b : β₀.toZFSet ∈ B := u.ground.1.trans _ l (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (lt_add_of_pos_right β₀ Ordinal.omega0_pos))
  have d := tagged u.ground.1 (parameter b (s _ (isOrdinal_toZFSet _))) l
  have j := u.shared.ground
  exact (u.first_descent s).trans (coding_descent a g (d.1.of_old j) (d.2.of_old j)
    ((parameter k (s _ (isOrdinal_toZFSet _))).of_old j)
    (fun x v r => (parameter (w x v r) r).of_old j))

end First
end
end CanonicalContinuum.Definition
