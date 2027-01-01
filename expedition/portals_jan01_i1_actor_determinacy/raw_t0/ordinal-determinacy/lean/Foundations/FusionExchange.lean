import Foundations.FusionColumn
import Foundations.ChangeOrder

/-! Exchange the small atomless quotient with an interval of
collapse coordinates after adding the later columns. -/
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

theorem trade (v : ModelsZF V) (cnt : (V : Set Z).Countable)
    (hd : D ∈ V) (hb : band β γ ∈ V) (ha : band α β ∈ V)
    (atom : Atomless D) (big : Ordinal.omega0 < α) (lt : α < β)
    (d : RevGen V D J) (k : RevGen (extension V J) (band β γ) K)
    (l : Lists (extension V K) omegaZ D) (r : Lists (extension V K) omegaZ (band α β)) :
    ∃ L, RevGen V (band α β) L ∧ RevGen (extension V L) (band β γ) K ∧
      extension (extension V J) K = extension (extension V L) K := by
  have a := revBase v ha
  have b := revBase v hb
  have c := revBase v hd
  have t := Successor.generic_restrict (c.ground d) k
  have i := Successor.swap c b (band_top _ _) cnt d k
  obtain ⟨L,u,e⟩ := change_order (b.zf t) (b.ground t hd) (b.ground t ha) l r atom
    (band_atomless big lt) ⟨_,(band_top _ _).1⟩ i
  have x := Successor.generic_restrict (b.ground t) u
  have y := Successor.swap b a (band_top _ _) cnt t u
  exact ⟨_,x,y,(exchange v hd hb d t k i).trans (e.trans (exchange v hb ha t x u y))⟩

theorem glue (m : ModelsZF M) (hc : γ.toZFSet ∈ M) (l : α < β) (r : β < γ)
    (a : LevyGeneric M α H) (b : RevGen (extension M H) (band α β) L)
    (c : RevGen (extension (extension M H) L) (band β γ) K) :
    ∃ G, LevyGeneric M γ G ∧ G ∩ levy α = H ∧
      extension M G = extension (extension (extension M H) L) K := by
  have hb := Limit.Packing.low m hc r
  have ha := Limit.Packing.low m hb l
  have u := band_split l.le
  have v := band_split r.le
  have t := u.combine m (levy_in m ha) (band_mem m hb ha) a b
  have e := u.merge_world m (levy_in m hb) (levy_in m ha) (band_mem m hb ha) a b
  rw [← e] at c
  have z := v.combine m (levy_in m hb) (band_mem m hc hb) t c
  refine ⟨_,z,?_,?_⟩
  · refine Eq.trans ?_ ((congrArg (fun x => x ∩ levy α) (v.recover t c)).trans (u.recover a b))
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨⟨h.1,levy_mono l.le h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [v.merge_world m (levy_in m hc) (levy_in m hb) (band_mem m hc hb) t c,e]

end
end UniversalDet.Foundations.Fusion
