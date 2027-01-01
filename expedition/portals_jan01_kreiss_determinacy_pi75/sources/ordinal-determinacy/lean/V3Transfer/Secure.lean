import V3Transfer.Transport
import V3Transfer.SubsetSizes
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}

local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

def OldSizes (M V : Z) (κ : UniversalDet.Ord) :=
  ∀ X ∈ M, X ⊆ powers M (powers M κ.toZFSet) → X.Nonempty →
    ∀ δ ≥ κ, Size M X δ → Size V X δ

structure Secure (M V : Z) (κ : UniversalDet.Ord) : Prop where
  corr : Transport M V κ.toZFSet
  ground : Omega.Big M κ
  target : Omega.Big V κ
  power : ∀ δ, Size M (powers M κ.toZFSet) δ → Size V (powers V κ.toZFSet) δ
  same : OldSizes M V κ

theorem secure_small (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) (b : Omega.Big M κ) : Secure M (extension M G) κ := by
  refine ⟨small_transport m o g l b,b,big_up o g l b,fun _ => size_power m o g l b,?_⟩
  intro X x _ n δ e d
  have v := o.zf g
  have s := o.ground g
  have q := Lists.idle v (s x)
  exact same_size m v s x n (s x) d (short_back o g (longer l e) d.mem (b.uncountable.trans_le e) x) q q

namespace Secure
variable (c₀ : Secure M V κ)
include c₀

theorem trans (d : Secure V W κ) : Secure M W κ := by
  refine ⟨c₀.corr.trans d.corr,c₀.ground,d.target,fun _ i => d.power _ (c₀.power _ i),?_⟩
  intro X x y n δ e t
  refine d.same _ (c₀.corr.sub x) ?_ n _ e (c₀.same _ x y n _ e t)
  intro U u
  obtain ⟨k,l⟩ := mem_powers.mp (y u)
  exact mem_powers.mpr ⟨c₀.corr.sub k,fun _ p => upwards c₀.corr.sub (l p)⟩

theorem measurable : Cutoffs.Measurable M κ ↔ Cutoffs.Measurable V κ := by
  rw [Expanded.Normalize.measurable_iff c₀.corr.src,Expanded.Normalize.measurable_iff c₀.corr.tgt]
  exact ⟨fun ⟨_,_,_,p⟩ => ⟨c₀.target.uncountable,c₀.target.card,_,c₀.corr.up p⟩,
    fun ⟨_,_,_,p⟩ => ⟨c₀.ground.uncountable,c₀.ground.card,_,(c₀.corr.down p).1⟩⟩

theorem code : Lists V (powers M κ.toZFSet) (powers V κ.toZFSet) := by
  have m := c₀.corr.src
  have v := c₀.corr.tgt.1
  have s := c₀.corr.sub
  have h := c₀.ground.card.1
  have x := m.1.power _ h
  have n : (powers M κ.toZFSet).Nonempty := ⟨_,empty_space m.1 _⟩
  obtain ⟨δ,d⟩ := size_exists m x n
  obtain ⟨F,f,⟨q,_⟩,u⟩ := d.bijection m x n
  exact (over s (reverse_list m.1 d.mem x f q u)).chain (c₀.power _ d).cover v
    (s x) (s d.mem) (v.power _ (s h))

end Secure

def Preserves (M V : Z) :=
  ∀ κ, Cutoffs.Measurable M κ ∨ Cutoffs.Measurable V κ → Secure M V κ

theorem small_preserves (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (size : ∀ κ, Omega.Big M κ → PowerBound M κ → Short M κ P) :
    Preserves M (extension M G) := by
  intro κ h
  rcases h with h | h
  · obtain ⟨b,r⟩ := measurable_large m h
    exact secure_small m o g (size _ b r) b
  obtain ⟨c,d⟩ := measurable_large (o.zfc g m.2) h
  have k : κ.toZFSet ∈ M := Successor.old_ordinal o c.card.1
  have b := big_down (o.ground g) k c
  exact secure_small m o g (size _ b (power_down m (o.zf g) (o.ground g) k c d)) b

theorem preserves_trans (p₁ : Preserves M V) (p₂ : Preserves V W) : Preserves M W := by
  intro κ h
  rcases h with h | h
  · have t := p₁ _ (.inl h)
    exact t.trans (p₂ _ (.inl (t.measurable.mp h)))
  have q := p₂ _ (.inr h)
  exact (p₁ _ (.inr (q.measurable.mpr h))).trans q

end
end V3Transfer
