import ExteriorHigh.FlowStart
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

def guarded (M K X U a : Z) :=
  (legal M K X U).sep fun t => ∃ v ∈ K, ∃ p ∈ M, t = pair p v ∧ Guard omegaZ K a v

theorem guarded_mem (m : ModelsZF M) (d : ModelsZF K) (h : K ∈ M) (hx : X ∈ M)
    (l : U ∈ M) (ha : a ∈ M) : guarded M K X U a ∈ M := by
  have t : Expressible (fun M (r : Option (Fin 3) → Z) =>
      ∃ v ∈ r (some 0), ∃ p ∈ M, r none = pair p v ∧ Guard (r (some 1)) (r (some 0)) (r (some 2)) v) := by
    unfold Guard Auxiliary.Tag
    firstOrder
  exact t.sep m (legal_mem m d h hx l) ![K,omegaZ,a]
    (by intro n;fin_cases n;exact h;exact m.omega_mem;exact ha)

theorem guarded_iff (m : ModelsZF M) (h : K ∈ M) : pair p v ∈ guarded M K X U a ↔
    pair p v ∈ legal M K X U ∧ Guard omegaZ K a v := by
  rw [guarded,mem_sep]
  constructor
  · rintro ⟨l,_,_,_,_,e,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨l,g⟩
  rintro ⟨l,g⟩
  obtain ⟨j,k,_⟩ := legal_iff.mp l
  exact ⟨l,_,k,_,m.trans _ (positions_in m h) j,rfl,g⟩

theorem guard_of {n k : ℕ} (h : a ∈ I) : Guard omegaZ K a (proposal n k I A) := by
  rintro i _ l _ J _ B _ _ _ rfl ⟨_,_,_,r⟩
  obtain ⟨rfl,_⟩ := pair_inj.mp (pair_inj.mp r).2
  exact h

theorem guarded_total (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (x : X ∈ rankIn M δ) (u : U ∈ M) (s : U ⊆ rankIn M δ) (ha : a ∈ rankIn M δ)
    (h : p ∈ Positions M (rankIn M δ)) :
    ∃ v ∈ rankIn M δ, pair p v ∈ guarded M (rankIn M δ) X U a := by
  have d := Magidor.cut m sc
  have y := position_small d h
  have k := sc.2.1.limit m sc.1.le
  obtain ⟨I,i,b,A,a',c⟩ := many m unb sc u s
    (k.succ_lt (max_lt (max_lt (rankIn_iff.mp x).2 (rankIn_iff.mp y).2) (rankIn_iff.mp ha).2))
  have j := proposal_mem d 0 0 i a'
  refine ⟨_,j,(guarded_iff m (m.rank_mem sc.2.1.1)).mpr ⟨legal_iff.mpr
    ⟨h,j,_,natZ_in_omega 0,_,natZ_in_omega 0,_,i,_,a',_,d.ordered i a',rfl,
      (tag_iff d).mpr rfl,?_,?_,?_,?_,.inl ⟨rfl,rfl,c⟩⟩,
    guard_of (b (rankIn_iff.mpr ⟨Preserve.low ha,(le_max_right _ _).trans_lt (lt_succ _)⟩))⟩⟩
  all_goals
    obtain ⟨_,_,_,_,eq,t,f⟩ := c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  · exact t
  · exact b (rankIn_iff.mpr ⟨Preserve.low x,((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_succ _)⟩)
  · exact f.2.1
  have v := b (rankIn_iff.mpr ⟨Preserve.low y,((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_succ _)⟩)
  exact fun _ z => t.trans _ v z

end
end UniversalDet.ExteriorHigh.Flow
