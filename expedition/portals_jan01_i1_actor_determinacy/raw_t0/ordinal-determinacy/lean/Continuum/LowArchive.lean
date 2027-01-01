import Continuum.LowShelves
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}
variable {ℓ ℓ₀ ℓ₁ : Language} {ξ θ : Form (Fin 2)}
local notation "RD" => rankIn M ε
local notation "RJ" => rankIn J ε
def Archive (ℓ : Language) (ξ : Form (Fin 2)) (H I d x : Z) :=
  ∃ X ∈ H, Shelf ℓ ξ H d X ∧ ∃ Y ∈ H, Long.ListsTest H I X Y ∧
    ∃ T ∈ H, Long.BaseTest H X Y T ∧ Built (.pred 0) H T T x

def ReadK (ℓ : Language) (ξ : Form (Fin 2)) (φ : Form (Fin 1)) (H x : Z) :=
  ∃ I ∈ H, Holds H φ (fun _ => I) ∧ ∃ d ∈ H, Listing.OrdinalTest d ∧ Archive ℓ ξ H I d x

theorem archive_code (ℓ : Language) (ξ : Form (Fin 2)) (i d x : ι) :
    Expressible (fun H v => Archive ℓ ξ H (v i) (v d) (v x)) := by
  unfold Archive
  apply Expressible.bound
  apply Expressible.conj (shelf_code _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (Long.lists_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (Long.base_code _ _ _)
  apply built_code

theorem readK_code (ℓ : Language) (ξ : Form (Fin 2)) (φ : Form (Fin 1)) (x : ι) :
    Expressible (fun H v => ReadK ℓ ξ φ H (v x)) := by
  unfold ReadK
  apply Expressible.bound
  apply Expressible.conj (pure_expr _ (fun _ => none))
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  apply archive_code

theorem plain (v : Window H M V α τ ε) (t : T ∈ RD) :
    Built (.pred 0) H T T x ↔ x ∈ sectionL RD T ∅ := by
  have d := v.old.base
  have q : Interprets RD H T ∅ (.pred 0) := fun _ _ => by
    change False ↔ _ ∈ (∅ : Z)
    simp
  rw [built_iff v.sound v.ordinals q t d.empty]
  exact (and_iff_right_of_imp (in_rel d t d.empty)).symm.trans mem_sep.symm

namespace Library
variable (v₀ : Library H M V J α τ ε ℓ₀ ℓ)
include v₀

theorem archive (e : NamesRank ξ) (k : τ < ε) (l : η < ε) :
    Archive ℓ ξ H τ.toZFSet Δ x ↔ x ∈ Long.part RD RJ τ.toZFSet η := by
  have v := v₀.win
  have b := v.sides
  have m := b.inner
  have a := v₀.has_rank l
  have t := Long.lists_mem m (v.ordinal k) a
  have z := Long.base_mem m a t
  rw [Long.part,Long.seed,same_rank l,← plain v z]
  constructor
  · rintro ⟨_,u,q,_,y,s,_,h,p,r⟩
    obtain rfl := (v₀.shelf e l u).mp q
    obtain rfl := (v₀.lists k a y).mp s
    obtain rfl := (lists_base b a t h).mp p
    exact r
  exact fun r => ⟨_,b.up a,(v₀.shelf e l (b.up a)).mpr rfl,
    _,b.up t,(v₀.lists k a (b.up t)).mpr rfl,
    _,b.up z,(lists_base b a t (b.up z)).mpr rfl,r⟩

theorem readK {φ : Form (Fin 1)} (e : NamesRank ξ) (k : τ < ε)
    (o : Long.Specifies φ H τ.toZFSet) :
    ReadK ℓ ξ φ H x ↔ x ∈ Long.world RD RJ τ.toZFSet := by
  rw [Long.in_world]
  constructor
  · rintro ⟨_,i,s,d,j,q,t⟩
    obtain rfl := (o.2 _ i).mp s
    rw [← (Listing.ordinal_iff.mp q).toZFSet_rank_eq] at j t
    exact ⟨_,v₀.win.ordinals j,(v₀.archive e k ((v₀.win.ord _).mp j)).mp t⟩
  rintro ⟨η,i,p⟩
  exact ⟨_,o.1,(o.2 _ o.1).mpr rfl,_,v₀.win.sides.up i,
    Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),(v₀.archive e k (cut_ord i)).mpr p⟩
end Library

end
end CanonicalContinuum.Low
