import Continuum.ReadClub
namespace CanonicalContinuum.Algebras
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Search.Code.Listing UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Successor UniversalDet.Companion UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Foundations.Construct
open CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {V M B D K X C F S A x z J W I Y : Z} {η α β ρ : UniversalDet.Ord}
variable {ι : Type} {φ : Form (Fin 2)} {w : Form (Fin 1)}
local notation "L" => Expanded.carrier (N V)
local notation "E" => η.toZFSet
local notation "H" => sets V η.toZFSet

structure Same (V B : Z) : Prop where
  ambient : ModelsZF V
  model : ModelsZF B
  inner : ModelsZF (N V).carrier
  sub : (N V).carrier ⊆ B
  ords : ∀ η : UniversalDet.Ord, η.toZFSet ∈ V ↔ η.toZFSet ∈ B
  old : OldPlays (N V).carrier V
  plays : OldPlays (N V).carrier B
  tests : ClubGame.Agree (N V).carrier V B

namespace Same
variable (a : Same V B)
include a

theorem alphabet (h : E ∈ V) : H ∈ L := by
  have zero : (0 : UniversalDet.Ord).toZFSet ∈ V := by
    rw [Ordinal.toZFSet_zero]
    exact a.ambient.empty
  refine (Berkeley.mem_iff a.ambient).mpr ⟨η,h,0,zero,?_⟩
  change Berkeley.sets V E ∈ Construct.stage (Berkeley.base (Berkeley.sets V E)) (Berkeley.filter V E) 0
  rw [Construct.initial]
  exact mem_base.mpr (.inl rfl)

theorem traces (h : E ∈ V) :
    Berkeley.filter V E ∩ L = club B H ∩ L := by
  have c := a.alphabet h
  ext A
  rw [mem_inter,mem_inter,mem_filter,club_iff,
    same_countable a.inner (Berkeley.sub V) a.old c,
    same_countable a.inner a.sub a.plays c]
  exact ⟨fun ⟨⟨⟨k,_⟩,v⟩,t⟩ => ⟨⟨⟨k,a.sub t⟩,(a.tests _ c _ t).mp v⟩,t⟩,
    fun ⟨⟨⟨k,_⟩,v⟩,t⟩ => ⟨⟨⟨k,Berkeley.sub V t⟩,(a.tests _ c _ t).mpr v⟩,t⟩⟩

theorem stage (h : E ∈ V) (k : α.toZFSet ∈ V) :
    Berkeley.level V E α = Construct.stage (Berkeley.base H) (club B H) α := by
  unfold Berkeley.level
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    ext x
    rw [mem_stage,mem_stage]
    refine or_congr_right (exists_congr fun β => and_congr_right fun lt => ?_)
    have e := a.ambient.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    rw [← ih β lt e]
    have l : Berkeley.level V E β ⊆ L := fun _ y =>
      (Berkeley.mem_iff a.ambient).mpr ⟨_,h,_,e,y⟩
    exact (def_restrict (F := Berkeley.filter V E) l).trans
      (by rw [a.traces h]; exact (def_restrict l).symm)

theorem rebuild (r : Recognizes V B φ) : Rebuild φ B x ↔ x ∈ L := by
  rw [Berkeley.mem_iff a.ambient]
  constructor
  · rintro ⟨d,hd,o,C,hc,c,X,hx,b,F,hf,f,t⟩
    obtain ⟨η,rfl⟩ : ∃ η : UniversalDet.Ord, d = η.toZFSet :=
      ⟨d.rank,(ordinal_iff.mp o).toZFSet_rank_eq.symm⟩
    obtain rfl := (r _ hd C hc).mp c
    obtain rfl := (base_iff a.model hc hx).mp b
    obtain rfl := (codes_iff a.model hc hf).mp f
    obtain ⟨α,k,l⟩ := (rel_iff a.model hx hf).mp t
    have g := (a.ords _).mpr hd
    have z := (a.ords _).mpr k
    exact ⟨η,g,α,z,by rwa [a.stage g z]⟩
  rintro ⟨η,hd,α,k,l⟩
  have u := (a.ords _).mp hd
  have hc := a.sub (a.alphabet hd)
  have hx := base_in a.model hc
  have hf := club_mem a.model hc
  exact ⟨_,u,ordinal_iff.mpr (isOrdinal_toZFSet _),_,hc,(r _ u _ hc).mpr rfl,
    _,hx,(base_iff a.model hc hx).mpr rfl,_,hf,(codes_iff a.model hc hf).mpr rfl,
    (rel_iff a.model hx hf).mpr ⟨α,(a.ords _).mp k,by rwa [← a.stage hd k]⟩⟩

end Same

theorem uniform (φ : Form (Fin 2)) :
    ∃ l : Language, ∀ V B, Same V B → Recognizes V B φ →
      Search.Code.Describes l B (Long.bare (N V).carrier) := by
  obtain ⟨q,t⟩ := rebuild_code (φ := φ) (0 : Fin 1)
  refine ⟨⟨q,.pred 0⟩,?_⟩
  intro V B a r
  refine ⟨a.sub,?_,fun _ _ => Iff.rfl⟩
  intro x h
  exact (t B a.model.trans (fun _ => False) (fun _ => x) (fun _ => h)).trans (a.rebuild r)

end
end CanonicalContinuum.Algebras
