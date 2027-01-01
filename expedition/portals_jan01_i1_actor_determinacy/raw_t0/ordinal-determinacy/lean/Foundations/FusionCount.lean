import Foundations.SubtowerHeight
import UniversalDet.SeedNames

/-! Small forcing inside a tower extension. Names in the small
rank cut have countable domains in the outer world. -/
namespace UniversalDet.Foundations.Fusion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}

theorem count_local (w : Founded M κ g) (hq : Q ∈ rankIn M κ)
    (hr : R ∈ rankIn M κ) (b : Base M Q R) (gen : Generic M Q R G)
    (hG : G ∈ extension M g) (hy : Y ∈ rankIn (extension M G) κ) :
    Lists (extension M g) omegaZ Y := by
  have k := Magidor.cut w.model.1 w.card
  rw [← ext_cut b gen k hq hr] at hy
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hy
  have v := w.forcing.zf w.gen
  have d := coords_mem k ht
  have l := w.forcing.ground w.gen (Preserve.low d)
  have z := val_mem v hG (w.forcing.ground w.gen (Preserve.low ht))
  apply (Subtower.count_below w d).chain _ v v.omega_mem l z
  refine ⟨_,Seed.val_graph v l hG,?_,?_⟩
  · intro i x y hx hy
    exact (pair_graphOn.mp hx).2.trans (pair_graphOn.mp hy).2.symm
  intro x hx
  obtain ⟨u,p,_,hp,rfl⟩ := mem_val.mp hx
  have j := (components hp).1
  exact ⟨_,j,pair_graphOn.mpr ⟨j,rfl⟩⟩

end
end UniversalDet.Foundations.Fusion
