import Continuum.SolidColumn
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

def turn (I K F : Z) := filterPairs (prod (prod I K) K) fun p y =>
  ∃ i ∈ I, ∃ a ∈ K, p = pair i a ∧ pair (pair a i) y ∈ F

theorem turn_mem (m : ModelsZF M) (l : I ∈ M) (k : K ∈ M) (h : F ∈ M) :
    turn I K F ∈ M := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 3))) → Z) =>
    ∃ i ∈ r (w 0), ∃ a ∈ r (w 1), r (some none) = pair i a ∧
      pair (pair a i) (r none) ∈ r (w 2)) := by firstOrder; apply Limit.pair_link
  have v : InModel M ![I,K,F] := by intro i; fin_cases i; exact l; exact k; exact h
  have t' := m.product (m.product l k) k
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

theorem turned (h : pair (pair i a) y ∈ turn I K F) : pair (pair a i) y ∈ F := by
  obtain ⟨_,_,_,_,_,e,q⟩ := pair_filterPairs.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact q

theorem ulam (m : ModelsZFC M) (l : Omega.Big M κ) (a' : α < κ)
    (next : Next M α κ) :
    ∃ R ∈ M, R ⊆ prod Λ Λ ∧ UniqueValues R ∧ Omega.Unbounded Λ (colors M Λ R) := by
  have k := l.card.1
  have a := l.low m.1 a'
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  have h : precedes Λ ∈ Thin M A₀ Λ Λ := by
    refine (thin_iff m.1 a k k n).mpr
      ⟨⟨by unfold precedes filterPairs; exact sep_subset,precedes_mem m.1 k⟩,?_⟩
    intro i p
    obtain ⟨β,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp p
    exact (next.small _ j).adjust (fun _ i => i) (fun _ i => (pair_filterPairs.mp (mem_sep.mp i).2).2)
  obtain ⟨F,v,_,q,w⟩ := lay m k a k h
  have g := turn_mem m.1 a k v
  have spread (t) (j : t ∈ Λ) : ∃ y ∈ Λ, t ∈ y ∧ Spread M Λ A₀ (turn A₀ Λ F) y := by
    obtain ⟨y,r,p,_⟩ := (Omega.unbounded_iff.mpr (l.top m.1).unbounded) _ j
    refine ⟨y,r,p,?_⟩
    intro C c z
    obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp r
    obtain ⟨γ,l',b',count,d⟩ := ((Omega.closed_iff c).mp z).trace.unbounded m l b
    have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr l'
    obtain ⟨i,o,f⟩ := w γ.toZFSet β.toZFSet (pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨u,r⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr b'⟩)
    exact ⟨i,o,_,u,d,Omega.count_iff.mpr count,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨o,u⟩,r⟩,i,o,_,u,rfl,f⟩⟩
  obtain ⟨i,j,t⟩ := unbounded_column m l a' g spread
  refine ⟨_,slice_mem m.1 k k g (m.1.trans _ a j),
    by unfold Width.slice filterPairs; exact sep_subset,?_,t⟩
  exact fun {_ _ _} p r => q (turned (pair_filterPairs.mp p).2) (turned (pair_filterPairs.mp r).2)
end
end CanonicalContinuum.Stationary
