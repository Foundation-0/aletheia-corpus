import Continuum.LotteryGeneric
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L

theorem Core.level (c : Core M N) (a : Class M IsOrdinal N) (i : Δ ∈ N) :
    OD M (rankIn N η) := by
  have d := Obstruction.rank_def c.ambient (c.inside i)
  apply od_iff.mpr
  apply Class.define c.ambient _ (c.inside (c.inner.rank_mem i))
  apply (a.conj d.members).change
  intro v _
  rw [rankIn_iff,rankIn_iff]
  exact ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,c.inside s,h⟩⟩

theorem Core.room (c : Core M N) (a : Class M IsOrdinal N) (b : Base N P R)
    (h : t ∈ N) (k : u ∈ N) : ∃ L ∈ N, OD M L ∧ L.IsTransitive ∧
      ∃ s ∈ L, Site L s P R t u := by
  have n := c.inner
  have i : label P R t u ∈ N := n.ordered (n.ordered b.order.conditions b.order.order)
    (n.ordered h k)
  have f := n.rankOrdinal (n.adjoin i n.empty)
  have z₀ := rankIn_trans n.trans (insert (label P R t u) (∅ : Z)).rank
  have l := rankIn_iff.mpr (And.intro i (rank_lt_of_mem (mem_insert _ (∅ : Z))))
  have v := fst_in z₀ l
  have w := snd_in z₀ l
  exact ⟨_,n.rank_mem f,c.level a f,z₀,_,l,fst_in z₀ v,snd_in z₀ v,fst_in z₀ w,snd_in z₀ w,
    (ordered_iff b.order.conditions b.order.order).mpr b.order,_,v,_,w,rfl,rfl,rfl⟩

theorem Site.conclude (c : Core M N) (l : L ∈ N) (a : OD M L) (z₀ : L.IsTransitive)
    (i : s ∈ L) (d : Site L s P R t u) (g : Generic N P R G)
    (v : ModelsZFC (extension N G)) (e : Reads M (extension N G) R₁ (prod {s} G)) :
    Geology.Ground (HOD M) (extension N G) := by
  have b := d.base c.inner l
  have k := b.ground g
  apply c.ground (lot_base c z₀ l a) (d.generic z₀ i c.inner l g) v k _
    (fun _ h => c.inside (Successor.old_ordinal b h)) (lot_od c.ambient a) (prior_od c.ambient a) e
  exact v.1.product (v.1.adjoin (k (c.inner.trans _ l i)) v.1.empty) (b.generic_mem g)

end
end CanonicalContinuum.Parameters
