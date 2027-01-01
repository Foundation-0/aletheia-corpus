import Continuum.PointTest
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

theorem point_graph (m : ModelsZF V) (c : Def V T C) (e : Def V T E)
    (b : Presents (Compact V (Degree M V K) (RevOrder M V)) (RevOrder M V) C E)
    (a : ∀ p, p ∈ X ↔ Position M V K p) :
    Def V T X ∧ Def V T (copyOrder M V X) := by
  have sub (p) (i : p ∈ X) := (b.points p).mpr (((a p).mp i).1)
  have h : Def V T X := by
    have l : Expressible (fun _ (v : Env (Option (Fin 2))) =>
        PointTest (v (some 0)) (v (some 1)) (v none)) := by
      unfold PointTest relates
      firstOrder
    apply Def.subsets m c (fun _ i => sub _ i) l ![C,E] (by
      intro i; fin_cases i; exact c; exact e)
    exact fun _ _ => (point_iff b).trans (a _).symm
  refine ⟨h,?_⟩
  have l : Expressible (fun _ (v : Env (Option (Fin 2))) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧ pair q p ∈ v (some 1)) :=
    by firstOrder
  have s : copyOrder M V X ⊆ prod X X := by unfold copyOrder filterPairs; exact sep_subset
  apply Def.subsets m (h.product h m) s l ![X,E] (by
    intro i; fin_cases i; exact h; exact e)
  intro z _
  apply pairs s
  intro p i q j
  rw [copyOrder,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]
  exact (b.order _ (sub _ j) _ (sub _ i)).symm

theorem points (d : Setting M I R κ) (g : Generic M P₁ S₁ G) (f : Class V₁ T M)
    (k : Def V₁ T K₁) : ∃ X, Def V₁ T X ∧ Def V₁ T (copyOrder M V₁ X) ∧
      ∀ p, p ∈ X ↔ Position M V₁ K₁ p := by
  obtain ⟨D,E,l,r,a⟩ := order_presentation d g f k
  have m := (d.forcing d.toBoard.all.1).zf g
  obtain ⟨C,c,b⟩ := a.compacts m l r
  obtain ⟨X,_,s⟩ := Data.positions_mem d g
  have v := point_graph m c r b s
  exact ⟨X,v.1,v.2,s⟩
end
end CanonicalContinuum.Definition
