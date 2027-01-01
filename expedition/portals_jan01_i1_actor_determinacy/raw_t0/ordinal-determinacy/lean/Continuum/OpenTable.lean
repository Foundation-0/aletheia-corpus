import Continuum.OpenSignals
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

def row (P A x : Z) := P.sep fun p => pair x p ∈ A

def look (M P R K I A : Z) := filterPairs (prod K I) fun x i =>
  ∃ X ∈ opens M P R, Numbered M X i ∧ ∀ p ∈ P, p ∈ X ↔ pair x p ∈ A

theorem row_od (m : ModelsZF M) (o : OD M P) (a : OD M A) (b : OD M x) :
    OD M (row P A x) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  apply od_iff.mpr
  apply Class.capture m _ o.1 (by unfold row; exact sep_subset)
  have d := ((Pred.of_code (T := IsOrdinal) m e).constants (f := ![x,A]) (by
    intro i; fin_cases i; exact od_iff.mp b; exact od_iff.mp a))
  exact (Pred.conj (od_iff.mp o).members d).change (fun _ _ => by rw [row,mem_sep]; rfl)

namespace Basis
local notation "O" => opens M P R
local notation "R₀" => order M O I
local notation "F₀" => traceFilter M P R I G
variable (d₀ : Basis M N P R I)
include d₀

theorem table (k : K ∈ HOD M) (a : OD M A) : look M P R K I A ∈ HOD M := by
  have m := d₀.ambient
  have e : Expressible (fun M (v : Option (Option (Fin 3)) → Z) =>
      ∃ X ∈ v (some (some 0)), Numbered M X (v none) ∧ ∀ p ∈ v (some (some 1)),
        p ∈ X ↔ pair (v (some none)) p ∈ v (some (some 2))) := by
    apply Expressible.bounded
    apply Expressible.conj (numbered_code _ _)
    firstOrder
  have z := hod_zf m
  have s : look M P R K I A ⊆ prod K I := by unfold look filterPairs; exact sep_subset
  have i := d₀.index.set
  apply join_hod m _ (fun _ h => z.trans _ (z.product k i) (s h))
  apply od_iff.mpr
  apply pairs m (od_iff.mp (HOD.od k)) (od_iff.mp (HOD.od i))
  apply substitute (Pred.of_code m e) (v := ![O,P,A])
  intro l
  fin_cases l
  · exact od_iff.mp (opens_od m d₀.points d₀.relation)
  · exact od_iff.mp d₀.points
  exact od_iff.mp a

theorem same_bits (g : Generic N P R G) (k : K ∈ HOD M) (a : OD M A) (d : Down K R A) :
    readBits K G A = readBits K F₀ (look M P R K I A) := by
  have m := d₀.ambient
  ext x
  rw [readBits,readBits,mem_sep,mem_sep]
  apply and_congr_right
  intro u
  constructor
  · rintro ⟨p,h,l⟩
    have o : row P A x ∈ O := by
      apply (open_iff m).mpr
      refine ⟨⟨_,mem_sep.mpr ⟨g.cond _ h,l⟩⟩,⟨fun _ v => (mem_sep.mp v).1,?_⟩,
        row_od m d₀.points a (HOD.od ((hod_zf m).trans _ k u))⟩
      exact fun _ v _ w r => mem_sep.mpr ⟨w,d u r (mem_sep.mp v).2⟩
    obtain ⟨i,b,n⟩ := d₀.indexed o
    exact ⟨i,(d₀.hit o n).mpr ⟨p,h,mem_sep.mpr ⟨g.cond _ h,l⟩⟩,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,b⟩,_,o,n,
        fun _ w => mem_sep.trans (and_iff_right w)⟩⟩
  rintro ⟨i,h,l⟩
  obtain ⟨_,X,o,n,e⟩ := pair_filterPairs.mp l
  obtain ⟨p,j,w⟩ := (d₀.hit o n).mp h
  exact ⟨_,j,(e p (g.cond _ j)).mp w⟩

end Basis

end
end CanonicalContinuum.Parameters
