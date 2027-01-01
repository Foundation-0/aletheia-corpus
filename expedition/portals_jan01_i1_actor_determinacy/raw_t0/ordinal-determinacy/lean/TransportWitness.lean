import SieveInventory
import TransportReferee

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

variable {Ω : Cardinal.{0}} {D K : Z}

theorem oldOrdinal (j : Integration.Joint Ω D K W) {x : Z}
    (h : Sieve.ordinal (Sieve.inside W) x) : x ∈ D := by
  obtain ⟨hx,o⟩ := ord_iff.mp h
  have e := o.toZFSet_rank_eq
  exact e ▸ j.inner.ordinals _ (e.symm ▸ hx)

theorem inner (j : Integration.Joint Ω D K W) :
    Sieve.inner (Sieve.inside W) (Sieve.inside D) :=
  ⟨fun _ hx => j.inner.sub hx,fun _ =>
    ⟨fun h => ord_iff.mpr ⟨oldOrdinal j h,(ord_iff.mp h).2⟩,
     fun h => ord_iff.mpr ⟨j.inner.sub h.1,(ord_iff.mp h).2⟩⟩,tr_iff.mpr j.zf.trans⟩

theorem parameters (j : Integration.Joint Ω D K W) (hx : X ∈ D)
    (g : Sieve.game (Sieve.inside W) X A)
    (p : Sieve.definable (Sieve.inside W) (Sieve.inside D) A) :
    A ∈ D ∧ Sieve.determined (Sieve.inside W) X A := by
  obtain ⟨x,ne,k⟩ := (game_iff j.zfc.1).mp g
  obtain ⟨a,d,_,_,p,e⟩ := p
  obtain ⟨u,v⟩ := Unified.parameterGames j X hx ne A k _ (translate p (up (List.finRange a.length)))
    a.get ((enum_params a _).mp d) (fun x h => (out1 p a x).trans (e x h))
  exact ⟨u,ordinaryWinner j.zfc.1 x v⟩

theorem sequenceGames (j : Integration.Joint Ω D K W) :
    Sieve.payoffClosure (Sieve.inside W) (Sieve.inside D) (Sieve.ODseq (Sieve.inside W)) ∧
    Sieve.ordinalGames (Sieve.inside W) (Sieve.ODseq (Sieve.inside W)) := by
  have both (l A : Z) (o : Sieve.ordinal (Sieve.inside W) l)
      (g : Sieve.game (Sieve.inside W) l A)
      (h : Sieve.ODseq (Sieve.inside W) A) :
      A ∈ D ∧ Sieve.determined (Sieve.inside W) l A := by
    obtain ⟨s,a,⟨n,hn,k,u⟩,r,p⟩ := h
    have sd := lists j s ⟨n,hn,k,fun _ _ e => oldOrdinal j (u _ _ e)⟩
    refine parameters j (oldOrdinal j o) g ⟨s::a,?_,p⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ha
    · exact sd
    · exact oldOrdinal j (r y ha)
  exact ⟨fun _ _ h g p => (both _ _ h g p).1,fun _ _ h g p => (both _ _ h g p).2⟩

theorem odGames (j : Integration.Joint Ω D K W) :
    Sieve.payoffClosure (Sieve.inside W) (Sieve.inside D) (Sieve.OD (Sieve.inside W)) ∧
    Sieve.ordinalGames (Sieve.inside W) (Sieve.OD (Sieve.inside W)) := by
  have both (l A : Z) (o : Sieve.ordinal (Sieve.inside W) l)
      (g : Sieve.game (Sieve.inside W) l A)
      (h : Sieve.OD (Sieve.inside W) A) :
      A ∈ D ∧ Sieve.determined (Sieve.inside W) l A := by
    obtain ⟨a,r,p⟩ := h
    exact parameters j (oldOrdinal j o) g ⟨a,fun y ha => oldOrdinal j (r y ha),p⟩
  exact ⟨fun _ _ h g p => (both _ _ h g p).1,fun _ _ h g p => (both _ _ h g p).2⟩

theorem winners (j : Integration.Joint Ω D K W) :
    Sieve.allWinners (Sieve.inside W) (Sieve.inside D) := by
  intro X A g s w
  obtain ⟨hx,ne,p⟩ := (game_iff j.zf).mp g
  obtain ⟨t,rfl⟩ := side_cases s
  exact ordinary_of j.zfc.1 (j.inner.sub hx) t ((Unified.sequenceGames j).2.1
    X hx ne A p t ((referee_iff j.zf hx ne t).mp w))

theorem commonWin (j : Integration.Joint Ω D K W) :
    Sieve.jointWin (Sieve.inside W) (Sieve.inside D) := by
  intro X A g
  obtain ⟨s,h⟩ := (ta_iff j.zf).mpr j.ta X A g
  exact ⟨s,h,winners j X A g s h⟩

def ambient : Sieve.Region Z := fun _ => True

theorem ctExternal (h : (W : Set Z).Countable) : Sieve.countable ambient W := by
  obtain ⟨f,hf⟩ := h
  let F := ZFSet.range fun x : Letter W => pair x.val (natZ (f x))
  have ev (x y : Z) : pair x y ∈ F ↔ ∃ hx : x ∈ W, natZ (f ⟨x,hx⟩) = y := by
    simp [F,ZFSet.mem_range,pair_inj]
  refine ⟨trivial,omegaZ,omega_iff.mpr ⟨trivial,rfl⟩,F,maps_iff.mpr ⟨trivial,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨a,rfl⟩ := mem_range.mp hp
    exact pair_mem_prod.mpr ⟨a.property,natZ_in_omega _⟩
  · intro x hx
    exact ⟨_,(ev _ _).mpr ⟨hx,rfl⟩,fun y k => ((ev _ _).mp k).choose_spec.symm⟩
  · intro i j y u v
    obtain ⟨hi,rfl⟩ := (ev _ _).mp (at_iff.mp u)
    obtain ⟨hj,e⟩ := (ev _ _).mp (at_iff.mp v)
    exact (congrArg Subtype.val (hf (natZ_inj.mp e))).symm

theorem model (j : Integration.Joint Ω D K W) : Sieve.ctm ambient W :=
  ⟨ctExternal j.countable,fun _ h _ k => j.zfc.1.trans _ h k,zfc_iff.mpr j.zfc⟩

end
end SieveTransport
