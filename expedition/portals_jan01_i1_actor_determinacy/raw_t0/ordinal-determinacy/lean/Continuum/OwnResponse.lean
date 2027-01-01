import Continuum.OwnGuards
namespace CanonicalContinuum.OwnMoves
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
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def Step (w K C H G x y : Z) :=
  x ∈ y ∧ (∃ a ∈ y, x ∈ a ∧ a ∈ C) ∧ ∀ p ∈ H, Fits w K C x p → ∃ z ∈ y, pair p z ∈ G

def steps (M K C Y : Z) (seat : Seat) := filterPairs (prod K K)
  (Step omegaZ K C (Positions M K) (guards M K Y seat))

namespace Family
variable (d : Family M K Y)
include d

theorem steps_in (c : C ∈ M) (seat : Seat) : steps M K C Y seat ∈ M := by
  let f := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      Step (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4))
        (v (some none)) (v none)) := by unfold Step Fits; firstOrder
  have m := d.model.1
  have k := d.alphabet
  apply Long.filter_in m (m.product k k) e (i := ![omegaZ,K,C,H₀,guards M K Y seat])
  · intro i; fin_cases i
    · exact m.omega_mem
    · exact k
    · exact c
    · exact positions_in m k
    exact d.guards_in seat
  exact fun _ _ _ => Iff.rfl

theorem total (c : C ∈ M) (sub : C ⊆ K) (cof : Omega.Unbounded K C)
    (s : SmallAt M K omegaZ) (a : x ∈ K) (h : SmallAt M K (C ∩ x)) (seat : Seat) :
    ∃ y ∈ K, pair x y ∈ steps M K C Y seat := by
  have m := d.model.1
  have k := d.alphabet
  have i := m.intersection c (m.trans _ k a)
  have p := h.positions m k d.ordinal d.limit i s
  have t (q) (j : q ∈ Positions M (C ∩ x)) : ∃ z ∈ K, pair q z ∈ guards M K Y seat := by
    obtain ⟨b,rfl⟩ := as_list j
    have u : C ∩ x ⊆ K := fun _ a => sub (mem_inter.mp a).1
    let l := b.map (incl u)
    obtain ⟨_,v,w⟩ := d.extend seat l
    rw [← same_pos u b]
    exact ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m k l,v⟩,d.gate_iff.mpr w⟩⟩
  obtain ⟨z,v,w⟩ := p.select m k d.ordinal (positions_in m i) (d.guards_in seat) t
  obtain ⟨u,l,b,r⟩ := cof _ a
  obtain ⟨_,q,e⟩ := finite_top d.ordinal d.limit (f := ![z,u])
    (by intro j; fin_cases j; exact v; exact l)
  refine ⟨_,q,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,q⟩,
    (d.ordinal.mem q).mem_trans b (e 1),⟨_,e 1,b,r⟩,?_⟩⟩
  intro j g y
  obtain ⟨_,o,f⟩ := w _ (fits_pos g y)
  exact ⟨_,(d.ordinal.mem q).mem_trans o (e 0),f⟩

end Family

end
end CanonicalContinuum.OwnMoves
