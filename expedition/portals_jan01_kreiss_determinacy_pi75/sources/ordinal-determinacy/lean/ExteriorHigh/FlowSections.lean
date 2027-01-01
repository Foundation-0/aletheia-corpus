import ExteriorHigh.FlowReadout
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


def Sections : Forcing.Binary (Fin 4) := fun _ v n a =>
  ∀ y ∈ v 0, y ∈ a ↔ IsFunc n (v 1) y ∧ Matches (v 2) (v 1) n (v 3) y

theorem sections_code : Forcing.Definable Sections := by
  intro β v i y
  unfold Sections Matches Entry Auxiliary.Record
  firstOrder

def tests (K B : Z) (x : Play (Letter X)) (n : ℕ) :=
  slice X K B (natZ n) (playZ x)

theorem tests_eq (K B : Z) (x : Play (Letter X)) (n : ℕ) :
    tests K B x n = slice X K B (natZ n) (posZ (prefixAt x n)) := by
  ext z
  simp only [tests,slice,mem_sep]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro a i hi
    obtain ⟨j,l,rfl⟩ := natZ_cases hi
    obtain ⟨b,h,e,r⟩ := a _ (natZ_lt.mpr l)
    exact ⟨b,h,(Match.history_mem _ _ _).mpr ⟨j,l,by rw [(at_nat x _).mp e]⟩,r⟩
  intro a i hi
  obtain ⟨b,h,e,r⟩ := a i hi
  exact ⟨b,h,history_sub x n e,r⟩

theorem tests_mem (m : ModelsZF M) (b : B ∈ M) (k : K ∈ M) (hx : X ∈ M)
    {x : Play (Letter X)} (a : playZ x ∈ M) : seqZ (tests K B x) ∈ M := by
  let v := ![B,K,X,playZ x]
  have eq : seqZ (tests K B x) = Tower.relation Sections M v omegaZ (ambient M B) := by
    unfold tests slice
    ext z
    constructor
    · intro e
      obtain ⟨n,rfl⟩ := mem_range.mp e
      refine relation_iff.mpr ⟨natZ_in_omega _,small_mem (slice_mem m hx k b (natZ_mem m _) a)
        sep_subset,?_⟩
      intro y hy
      exact ⟨fun h => ⟨(mem_sep.mp h).2.1,(mem_sep.mp h).2.2⟩,
        fun h => mem_sep.mpr ⟨hy,h.1,h.2⟩⟩
    intro e
    obtain ⟨i,hi,y,j,rfl,c⟩ := (mem_sep.mp e).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    apply (seqZ_apply _ _ _).mpr
    ext t
    constructor
    · intro h
      obtain ⟨g,f,o⟩ := mem_sep.mp h
      exact (c _ g).mpr ⟨f,o⟩
    intro h
    have u := mem_powerset.mp (mem_inter.mp j).1 h
    have l := (c _ u).mp h
    exact mem_sep.mpr ⟨u,l.1,l.2⟩
  rw [eq]
  exact relation_mem m sections_code (by
    intro i;fin_cases i; exact b;exact k;exact hx;exact a) m.omega_mem (m.power _ b)

def Correct (M K X A B : Z) :=
  ∀ x : Play (Letter X), playZ x ∈ M → ∀ y : Play (Letter K), playZ y ∈ M →
    (∀ n, posZ (prefixAt y n) ∈ tests K B x n) → playZ x ∈ A

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable (e : Envelope M X A s G)
include e r
theorem sections (x : Play (Letter X)) (n : ℕ) :
    tests s.d.K s.B x n ∈ r.label (prefixAt x n) := by
  have t := r.slice_large e (prefixAt x n)
  rw [Search.prefix_length] at t
  rwa [tests_eq]

theorem represents (u : UnboundedSupercompacts M) (b : Correct M s.d.K X A s.B)
    (x : Play (Letter X)) (i : playZ x ∈ M) :
    WellFoundedTower M s.d.K (fun n => r.label (prefixAt x n)) ↔ playZ x ∈ A := by
  have sub : s.d.Q ⊆ M := fun _ h => r.base.outer.1.trans _ e.outer h
  constructor
  · intro a
    obtain ⟨y,h,g⟩ := a _ (tests_mem r.base.outer.1 (sub r.initial.board)
      (e.mem r.base.outer.1) (sub r.initial.visible) i) (r.sections e x)
    exact b x i y h g
  intro a g h p
  exact r.realize u e i a h (fun n => (TA.mem_powers.mp (r.internal_sub _ (p n))).2)
    (fun n => (r.label_iff.mp (p n)).2.2)
end Walk

end
end UniversalDet.ExteriorHigh.Flow
