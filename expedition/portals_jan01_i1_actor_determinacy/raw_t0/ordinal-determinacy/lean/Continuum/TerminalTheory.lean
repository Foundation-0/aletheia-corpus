import Continuum.CanonicalTheory
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

open CanonicalContinuum.Referee UniversalDet.Companion

def AllGames (D : Z) :=
  ∃ w ∈ D, Seed.Omega w ∧ ∃ o ∈ w, (∀ y ∈ o, ¬ y = y) ∧
    ∀ X ∈ D, (∃ x ∈ X, x = x) → ∀ A ∈ D, (∀ f ∈ A, IsFunc w X f) → Solution D w o X A

theorem all_games_code : Expressible (fun D (_ : Env (Fin 0)) => AllGames D) := by
  unfold AllGames
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.univ
  exact Expressible.impl (by firstOrder) (solution_code _ _ _ _)

theorem all_games (m : ModelsZF D) : AllGames D ↔ Weak.Universal D := by
  constructor
  · rintro ⟨w,_,e,o,_,a,t⟩
    obtain rfl := Seed.omega_iff.mp e
    obtain rfl := Obstruction.zero_test.mp a
    rintro X k ⟨x,l⟩ A p
    exact (solution_iff m k).mp (t _ k ⟨x,l,rfl⟩ _ p.1 (fun f h => isFunc_iff_play.mpr (p.2 f h)))
  intro h
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,Obstruction.zero_test.mpr rfl,?_⟩
  rintro X k ⟨x,l,_⟩ A p t
  exact (solution_iff m k).mpr (h X k ⟨x,l⟩ A ⟨p,fun f r => isFunc_iff_play.mp (t f r)⟩)

theorem ta (m : ModelsZFC M) (c : (M : Set Z).Countable) (l : UnboundedExtendibles M)
    (b : Base M P R) (g : Forcing.Generic M P R G) :
    Weak.Universal (Berkeley.N M).carrier ↔ Weak.Universal (Berkeley.N V₁).carrier := by
  obtain ⟨φ,e⟩ := all_games_code
  have h (U) (z : ModelsZFC U) (k : (U : Set Z).Countable) (r : UnboundedExtendibles U) :
      Says U φ ↔ Weak.Universal (Berkeley.N U).carrier := by
    have u := (Berkeley.search z k r Concrete.tower_theorem).canonical.zf
    exact (e _ u.trans _ Fin.elim0 (fun i => Fin.elim0 i)).trans (all_games u)
  exact (h _ m c l).symm.trans ((theory m c l b g φ).trans
    (h _ (b.zfc g m.2) (extension_countable c G) (High.unbounded b g l)))

variable {Ω : Cardinal.{0}}

theorem terminal (w : Integration.Joint Ω D K M) (b : Base M P R)
    (g : Forcing.Generic M P R G) :
    ModelsZFC V₁ ∧ (V₁ : Set Z).Countable ∧ UnboundedExtendibles V₁ ∧
    DC (Berkeley.N V₁).carrier ∧ Weak.Universal (Berkeley.N V₁).carrier := by
  have v := b.zfc g w.zfc.2
  have c := extension_countable w.countable G
  have l := High.unbounded b g w.exteriorLarge
  have t := (ta w.zfc w.countable w.exteriorLarge b g).mp (w.identity ▸ w.ta)
  have a := (Berkeley.search v c l Concrete.tower_theorem).canonical.toInner
  refine ⟨v,c,l,?_,t⟩
  intro X x A j h i
  obtain ⟨F,k,e,u⟩ := dc_zfc v _ (a.describes.sub x) _ (a.describes.sub j) h i
  exact ⟨F,a.closed (fun n => (F n).val) k (fun n => a.zf.trans _ x (F n).property),e,u⟩

end
end CanonicalContinuum.Invariance
