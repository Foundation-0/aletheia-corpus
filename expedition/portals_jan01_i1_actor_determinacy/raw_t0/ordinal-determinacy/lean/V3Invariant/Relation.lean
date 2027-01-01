import V3Invariant.Chain
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

private theorem I.restrict (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ)
    (r : R ∈ Hod M A) (s : R ⊆ X) (m : X ∈ Hod M A)
    (u : ∀ ⦃V B κ j⦄, Step M V A B Δ κ j → δ < κ →
      X ∈ Hod V B ∧ X.rank < κ ∧ ∀ x ∈ X, j x = x) :
    R ∈ I M A := by
  obtain ⟨κ,o,k⟩ := d.u _ l.old
  obtain ⟨V,B,j,p⟩ := d.step w a l k
  obtain ⟨Y,h,_⟩ := d.stage w a k
  obtain ⟨b,q,t⟩ := u p o
  have eq : R = j R ∩ X := by
    ext x
    rw [mem_inter]
    have e (y : x ∈ X) : x ∈ R ↔ x ∈ j R := by
      have z := p.jH.mem ((d.hod a.1).1.trans _ m y) r
      rwa [t _ y] at z
    exact ⟨fun v=>⟨(e (s v)).mp v,s v⟩,fun v=>(e v.2).mpr v.1⟩
  apply I.member d w a k h
  rw [p.stage_unique h]
  apply rankIn_iff.mpr
  exact ⟨eq.symm ▸ ((p.v.hod p.b).1.intersection (p.jH.maps r) b),
    (rank_mono s).trans_lt q⟩

theorem I.subset (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ)
    (r : R ∈ Hod M A) (s : R ⊆ Δ) : R ∈ I M A := by
  apply restrict d w a l r s (d.ord l.old l.ord)
  intro V B κ j p o
  exact ⟨p.v.ord (p.f.1 l.old) l.ord,(Ordinal.rank_toZFSet δ).trans_lt o,p.fix⟩

theorem I.relation (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ)
    (r : R ∈ Hod M A) (s : R ⊆ prod Δ Δ) : R ∈ I M A := by
  have m := (d.hod a.1).1
  have b := d.ord (A:=A) l.old l.ord
  apply restrict d w a l r s (m.product b b)
  intro V B κ j p o
  have n := (p.v.hod p.b).1
  have z := p.v.ord (A:=B) (p.f.1 l.old) l.ord
  have e := (Ordinal.rank_toZFSet δ).trans_lt o
  refine ⟨n.product z z,rank_prod_lt (p.k.2.1.limit d.m.1 p.k.1.le) e e,?_⟩
  intro x hx
  obtain ⟨y,g,t,u,rfl⟩ := mem_prod.mp hx
  have y' := m.trans _ b g
  have t' := m.trans _ b u
  rw [p.jH.ordered m.trans n.trans y' t' (m.ordered y' t'),p.fix _ g,p.fix _ u]

end
end V3Invariant
