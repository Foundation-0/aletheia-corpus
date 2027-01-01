import Continuum.OpenExtension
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
def label (P R t u : Z) := pair (pair P R) (pair t u)

def Site (L s P R t u : Z) :=
  P ∈ L ∧ R ∈ L ∧ t ∈ L ∧ u ∈ L ∧ Ordered P R ∧ ∃ a ∈ L, ∃ b ∈ L,
    a = pair P R ∧ b = pair t u ∧ s = pair a b

def lot (L : Z) := filterPairs (prod L L) fun s p =>
  ∃ P ∈ L, ∃ R ∈ L, ∃ t ∈ L, ∃ u ∈ L, Site L s P R t u ∧ p ∈ P

def Earlier (L x y : Z) :=
  ∃ s ∈ L, ∃ p ∈ L, ∃ q ∈ L, x = pair s p ∧ y = pair s q ∧
    ∃ P ∈ L, ∃ R ∈ L, ∃ t ∈ L, ∃ u ∈ L, Site L s P R t u ∧ pair p q ∈ R

def prior (L : Z) := filterPairs (prod (lot L) (lot L)) (Earlier L)

theorem Site.eq (d : Site L s P R t u) : s = label P R t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,f⟩ := d
  exact f

theorem Site.unique {u' t' P' R' : Z} (d : Site L s P R t u) (e : Site L s P' R' t' u') :
    P = P' ∧ R = R' ∧ t = t' ∧ u = u' := by
  have j := pair_inj.mp (d.eq.symm.trans e.eq)
  exact ⟨(pair_inj.mp j.1).1,(pair_inj.mp j.1).2,pair_inj.mp j.2⟩

theorem Site.base (d : Site L s P R t u) (n : ModelsZF N) (l : L ∈ N) :
    Base N P R :=
  ⟨n,(ordered_iff (n.trans _ l d.1) (n.trans _ l d.2.1)).mp d.2.2.2.2.1⟩

theorem site_code (l s p r t u : ι) :
    Expressible (fun _ v => Site (v l) (v s) (v p) (v r) (v t) (v u)) := by
  unfold Site Ordered
  firstOrder

theorem lot_od (m : ModelsZF M) (a : OD M L) : OD M (lot L) := by
  have e : Expressible (fun _ (v : Option (Option (Fin 1)) → Z) =>
      ∃ P ∈ v (some (some 0)), ∃ R ∈ v (some (some 0)), ∃ t ∈ v (some (some 0)),
      ∃ u ∈ v (some (some 0)), Site (v (some (some 0))) (v (some none)) P R t u ∧
        v none ∈ P) := by
    iterate 4 apply Expressible.bounded
    apply Expressible.conj (site_code _ _ _ _ _ _)
    firstOrder
  have h := od_iff.mp a
  exact od_iff.mpr (pairs m h h (substitute (Pred.of_code m e) (v := fun _ => L) (fun _ => h)))

theorem prior_od (m : ModelsZF M) (a : OD M L) : OD M (prior L) := by
  have e : Expressible (fun _ (v : Option (Option (Fin 1)) → Z) =>
      Earlier (v (some (some 0))) (v (some none)) (v none)) := by
    unfold Earlier
    iterate 3 apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Expressible.conj
    · firstOrder
    iterate 4 apply Expressible.bounded
    apply Expressible.conj (site_code _ _ _ _ _ _)
    firstOrder
  have h := od_iff.mp (lot_od m a)
  exact od_iff.mpr (pairs m h h (substitute (Pred.of_code m e) (v := fun _ => L)
    (fun _ => od_iff.mp a)))

end
end CanonicalContinuum.Parameters
