import Continuum.CutConditions
namespace CanonicalContinuum.Seeds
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
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ

theorem first_club (m : ModelsZFC M) (a : Next M Ordinal.omega0 α) :
    ClosedUnbounded M Λ Λ := by
  have z := Collapse.first_big m a
  have e := a.above m.1 m.1.omega_mem
  have o := isOrdinal_toZFSet α
  have l := z.card.limit m.1 e.le
  have r := a.regular m.1 m.1.omega_mem le_rfl (Coding.history m m.1.omega_mem)
  refine ⟨a.mem,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact count_of_lists m.1 (m.1.trans _ a.mem hx) (o.isTransitive _ hx) (a.small b hb)
  · intro x hx
    have h := (countable_parts hx).2
    rcases countTest hx with k|⟨f,hf,u,c⟩
    · exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr e,fun t w => (k ⟨t,w,rfl⟩).elim⟩
    have y : IsFunc omegaZ Λ f := by
      refine ⟨?_,u.2⟩
      intro p hp
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp (u.1 hp)
      exact pair_mem_prod.mpr ⟨hi,h hj⟩
    obtain ⟨b,hb,v⟩ := r _ e f hf y
    obtain ⟨d,hd,bd⟩ := ((Limit.noLast_iff _).mpr l).2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    refine ⟨d,hd,?_⟩
    intro t ht
    obtain ⟨i,hi,j⟩ := c t ht
    rcases (((o.mem (h ht)).subset_iff_eq_or_mem (isOrdinal_toZFSet b)).mp (v i hi _ j)) with eq|k
    · exact eq.symm ▸ bd
    exact (o.mem hd).mem_trans k bd
  intro w hw k _
  have y : IsFunc omegaZ Λ (seqZ w) :=
    play_isFunc (X := Λ) (fun i => ⟨w i,k i⟩)
  obtain ⟨b,hb,v⟩ := r _ e _ hw y
  have sub : ⋃₀ (ZFSet.range w) ⊆ b.toZFSet := by
    intro x hx
    obtain ⟨t,ht,p⟩ := mem_sUnion.mp hx
    obtain ⟨i,rfl⟩ := mem_range.mp ht
    exact v _ (natZ_in_omega i) _ ((seqZ_apply _ _ _).mpr rfl) p
  have ord : (⋃₀ (ZFSet.range w)).IsOrdinal := by
    refine ⟨IsTransitive.sUnion' ?_,?_⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := mem_range.mp ht
      exact (o.mem (k i)).isTransitive
    exact fun x y z => ((isOrdinal_toZFSet b).mem (sub z)).mem_trans x y
  have t : b.toZFSet ∈ Λ := Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
  rcases (ord.subset_iff_eq_or_mem (isOrdinal_toZFSet b)).mp sub with eq|j
  · rw [eq]; exact t
  exact o.mem_trans j t

end
end CanonicalContinuum.Seeds
