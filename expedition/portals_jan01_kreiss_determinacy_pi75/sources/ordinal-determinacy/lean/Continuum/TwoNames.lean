import Continuum.SmallHull
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

def Refines (H R : Z) :=
  ∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, relates R r p ∧ relates R r q

def HitAll (I H D : Z) := ∀ i ∈ I, ∃ p ∈ H, pair i p ∈ D

def DirectedWitness (M I P R p D A B H : Z) :=
  H ⊆ P ∧ p ∈ H ∧ Refines H R ∧ HitAll I H D ∧
  Meets M I (readBits I H A) ∧ Meets M I (readBits I H B)

def DenseRows (I P R D : Z) :=
  ∀ i ∈ I, ∀ p ∈ P, ∃ q ∈ P, relates R q p ∧ pair i q ∈ D

/-- A two-name fragment of MM⁺⁺. The quantification over
generics is used in a countable transitive presentation. Every table
is evaluated by a positive pair in the witnessing directed family. -/
def TwoNames (M : Z) (α : UniversalDet.Ord) :=
  ∀ P R t, Base M P R → IsTop P R t → LiteralClosed M P R →
    ∀ p ∈ P, ∀ D ∈ M, D ⊆ prod α.toZFSet P → DenseRows α.toZFSet P R D →
    ∀ A ∈ M, A ⊆ prod α.toZFSet P → ∀ B ∈ M, B ⊆ prod α.toZFSet P →
    (∀ G, Forcing.Generic M P R G → p ∈ G →
      Meets (extension M G) α.toZFSet (readBits α.toZFSet G A) ∧
      Meets (extension M G) α.toZFSet (readBits α.toZFSet G B)) →
    ∃ H ∈ M, DirectedWitness M α.toZFSet P R p D A B H

def Retains (I H T W : Z) := readBits I H T ⊆ readBits I (W ∩ H) T

theorem retain (m : ModelsZFC M) (w : W ∈ M) (h : H ∈ M) (s : H ⊆ W) (t : T ∈ M) :
    Hull.Require M W (fun L => I ⊆ L → Retains I H T L) := by
  let U : Rule3 (Fin 2) := fun _ v x _ z => z ∈ v 0 ∧ pair x z ∈ v 1
  have c : Described3 U := by intro β f x y z; unfold U; firstOrder
  have i : InModel M ![H,T] := by intro k; fin_cases k; exact h; exact t
  apply (Hull.Require.witnesses m w c i).mono
  intro L _ a sub x e
  obtain ⟨p,y,v,b⟩ := mem_sep.mp e
  obtain ⟨z,k,d,g⟩ := a _ (sub p) _ (sub p) ⟨_,s v,v,b⟩
  exact mem_sep.mpr ⟨p,_,mem_inter.mpr ⟨k,d⟩,g⟩

theorem refine_sample (m : ModelsZFC M) (w : W ∈ M) (h : H ∈ M) (s : H ⊆ W)
    (r : R ∈ M) (k : Refines H R) : Hull.Require M W (fun L => Refines (L ∩ H) R) := by
  let U : Rule3 (Fin 2) := fun _ v x y z => z ∈ v 0 ∧ relates (v 1) z x ∧ relates (v 1) z y
  have c : Described3 U := by intro β f x y z; unfold U relates; firstOrder
  have i : InModel M ![H,R] := by intro j; fin_cases j; exact h; exact r
  apply (Hull.Require.witnesses m w c i).mono
  intro L _ a x u y v
  obtain ⟨j,j'⟩ := mem_inter.mp u
  obtain ⟨l,l'⟩ := mem_inter.mp v
  obtain ⟨z,w,g⟩ := k _ j' _ l'
  obtain ⟨r,b,d,t⟩ := a _ j _ l ⟨_,s w,w,g⟩
  exact ⟨_,mem_inter.mpr ⟨b,d⟩,t⟩

theorem hold (m : ModelsZFC M) (w : W ∈ M) (h : p ∈ W) :
    Hull.Require M W (fun L => L.Nonempty → p ∈ L) := by
  let U : Rule3 (Fin 1) := fun _ v _ _ z => z = v 0
  have c : Described3 U := by intro β f x y z; unfold U; firstOrder
  have i : InModel M ![p] := by intro j; fin_cases j; exact m.1.trans _ w h
  apply (Hull.Require.witnesses m w c i).mono
  rintro L _ a ⟨x,b⟩
  obtain ⟨z,w,t⟩ := a _ b _ b ⟨p,h,rfl⟩
  exact (show z = p from t) ▸ w

end
end CanonicalContinuum.Reflection
