import Foundations.TowerValues

/-! Well-foundedness for every generic, and hence the actual ordinary
tower. Neither assertion has a tower hypothesis. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

theorem precipitous (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    Precipitous M κ := by
  intro g gen
  have u : Run M κ g := ⟨m,sk,gen⟩
  by_contra h
  obtain ⟨B,hb,n,hn,p,hp,e⟩ := u.failure h
  exact no_fall m cnt sk unb hn hb hp e

def build (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) : OrdinaryTower M κ :=
  ordinary m cnt sk (precipitous m cnt unb sk)

theorem exists_ordinary (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    ∃ s : OrdinaryTower M κ, s.P = space M κ ∧ s.R = order M κ ∧ s.t = unitCondition :=
  ⟨build m cnt unb sk,rfl,rfl,rfl⟩

end
end UniversalDet.Foundations.Tower
