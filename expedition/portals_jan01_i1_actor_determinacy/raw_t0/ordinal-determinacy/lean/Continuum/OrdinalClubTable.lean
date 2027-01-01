import Continuum.PassedPositions
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y a b L : Z}
local notation "Λ" => α.toZFSet
local notation "F₀" => Long.lists M I Y

def trace (M I : Z) := (club M I).sep fun S => ∀ i ∈ S, i ∈ I

theorem trace_iff : S ∈ trace M I ↔ S ∈ club M I ∧ S ⊆ I := by
  rw [trace,mem_sep]
  exact and_congr_right fun _ => ⟨fun k _ => k _,fun k _ h => k h⟩

theorem trace_mem (m : ModelsZF M) (k : I ∈ M) : trace M I ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
    ∀ i ∈ v none, i ∈ v (some 0)) := by firstOrder
  exact e.sep m (club_mem m k) ![I] (by intro i; fin_cases i; exact k)

def TraceCode (M I C : Z) :=
  ∃ B ∈ M, Codes M I B ∧ ∀ S ∈ M, S ∈ C ↔ S ∈ B ∧ (∀ i ∈ S, i ∈ I)

theorem code_trace (i c : ι) : Expressible (fun M v => TraceCode M (v i) (v c)) := by
  unfold TraceCode
  apply Expressible.bound
  apply Expressible.conj (codes _ _)
  firstOrder

theorem trace_unique (m : ModelsZF M) (k : I ∈ M) (a : C ∈ M) :
    TraceCode M I C ↔ C = trace M I := by
  have v := club_mem m k
  constructor
  · rintro ⟨B,b,c,h⟩
    obtain rfl := (codes_iff m k b).mp c
    ext S
    rw [trace,mem_sep]
    exact ⟨fun i => (h _ (m.trans _ a i)).mp i,fun i => (h _ (m.trans _ v i.1)).mpr i⟩
  rintro rfl
  exact ⟨_,v,(codes_iff m k v).mpr rfl,fun _ _ => mem_sep⟩

namespace Shared
variable (l : ListsFrom D V ρ) (k : I ∈ D) (z : I ⊆ ρ.toZFSet)
include l k z

theorem subset (a : S ∈ V) (s : S ⊆ I) : S ∈ D :=
  l.sets a (fun _ i => l.ground.trans _ k (s i))
    ((Lists.idle l.outer.1 (l.sub l.width)).adjust (fun _ h => h) (fun _ i => z (s i)))

theorem on_club (s : S ⊆ I) : OnClub V I S ↔ OnClub D I S := by
  constructor
  · rintro ⟨C,c,b⟩
    have j := subset l k z c.member (fun _ i => s (b i))
    exact ⟨C,same_club l.ground l.sub (fun _ h => h) l.plays (fun _ _ _ h => h) k c j,b⟩
  exact Persist.club_up l.ground l.sub l.plays k

theorem trace_eq : trace V I = trace D I := by
  ext S
  rw [trace_iff,trace_iff,club_iff,club_iff,same_countable l.ground l.sub l.plays k]
  exact ⟨fun ⟨⟨⟨t,a⟩,o⟩,s⟩ => ⟨⟨⟨t,subset l k z a s⟩,(on_club l k z s).mp o⟩,s⟩,
    fun ⟨⟨⟨t,a⟩,o⟩,s⟩ => ⟨⟨⟨t,l.sub a⟩,(on_club l k z s).mpr o⟩,s⟩⟩

theorem functions (h : Y ∈ D) : Long.lists V I Y = Long.lists D I Y := by
  ext f
  rw [Long.lists_iff,Long.lists_iff]
  have j := (Lists.idle l.outer.1 (l.sub l.width)).adjust (fun _ h => h) z
  exact ⟨fun a => ⟨l.graphs h k a.1 a.2 j,a.2⟩,fun a => ⟨l.sub a.1,a.2⟩⟩

end Shared
end
end CanonicalContinuum.Positions
