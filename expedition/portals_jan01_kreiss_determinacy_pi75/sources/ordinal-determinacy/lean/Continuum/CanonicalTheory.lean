import Continuum.TheoryTower
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

theorem reflect (m : ModelsZFC M) (c : (M : Set Z).Countable) (l : UnboundedExtendibles M)
    (b : Base M P R) (g : Forcing.Generic M P R G)
    (φ : Form (Fin 0)) (a : Says V₁ φ) : Says M φ := by
  have z (H : Z) : val H ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Z) :=
    funext fun i => Fin.elim0 i
  have t := b.truth g (Berkeley.language.restrict φ) Fin.elim0 (fun i => Fin.elim0 i)
  rw [z] at t
  obtain ⟨p,y,f⟩ := t.mp ((says_iff (b.zf g) φ).mp a)
  obtain ⟨κ,_,h,k,d⟩ := High.above_order b l m.1.omega_mem
  obtain ⟨V,v,w⟩ := via_tower m c l d
  obtain ⟨H,_,u,r,j⟩ := bridge m c b d h v (g.cond _ y)
  have e := b.sound u r (Berkeley.language.restrict φ) Fin.elim0 (fun i => Fin.elim0 i) f
  rw [z] at e
  exact (w φ).mpr ((any_collapse (b.zfc u m.2) (extension_countable c H)
    (High.unbounded b u l) (High.preserved b u l d h k) j φ).mp
      ((says_iff (b.zf u) φ).mpr e))

/-- Elementary equivalence in the expanded canonical language, including the club predicate. -/
theorem theory (m : ModelsZFC M) (c : (M : Set Z).Countable) (l : UnboundedExtendibles M)
    (b : Base M P R) (g : Forcing.Generic M P R G) (φ : Form (Fin 0)) :
    Says M φ ↔ Says V₁ φ :=
  ⟨fun h => Classical.byContradiction fun u => (reflect m c l b g (.neg φ) u) h,
    reflect m c l b g φ⟩

end
end CanonicalContinuum.Invariance
