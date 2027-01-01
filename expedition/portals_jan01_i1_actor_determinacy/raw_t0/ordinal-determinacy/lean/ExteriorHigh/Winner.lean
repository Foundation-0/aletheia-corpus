import ExteriorHigh.Follow
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Companion

def Win (M O z X A : Z) :=
  ∃ P ∈ M, (∀ p ∈ M, p ∈ P ↔ ∃ i ∈ O, IsFunc i X p) ∧
    ∃ b ∈ M, ∃ s ∈ M, IsFunc P X s ∧
      ∀ x ∈ M, IsFunc O X x → Obeys M O z b X s x → (x ∈ A ↔ b = z)

set_option maxHeartbeats 1600000 in
theorem win_code :
    Expressible (fun M (v : Fin 4 → Z) => Win M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Win Obeys Match.alt
  firstOrder

theorem positions_spec (m : ModelsZF M) (hx : X ∈ M) (p : Z) :
    p ∈ Positions M X ↔ ∃ i ∈ omegaZ, IsFunc i X p := by
  refine ⟨fun h => (mem_sep.mp h).2,?_⟩
  rintro ⟨i,hi,k⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨l,_,rfl⟩ := posZ_onto k
  exact position m hx l

theorem win_iff (m : ModelsZF M) (hx : X ∈ M) :
    Win M omegaZ (natZ 0) X A ↔ WinnerIn M X A := by
  have z := natZ_mem m 0
  have nz : natZ 1 ≠ natZ 0 := fun h => by cases natZ_inj.mp h
  constructor
  · rintro ⟨p,hp,all,b,_,s,hs,funct,h⟩
    have eq : p = Positions M X := by
      ext y
      rw [positions_spec m hx]
      exact ⟨fun k => (all y (m.trans _ hp k)).mp k,fun k =>
        (all y (m.trans _ (positions_in m hx) ((positions_spec m hx y).mpr k))).mpr k⟩
    subst p
    obtain ⟨t,rfl⟩ := (strategy_iff m hx).mp funct
    by_cases e : b = natZ 0
    · exact Or.inl ⟨t,hs,fun x a f => (h _ a (play_isFunc x)
        ((obeys_iff m hx t x (i := .first) (iff_of_true e rfl)).mpr f)).mpr e⟩
    exact Or.inr ⟨t,hs,fun x a f y => e ((h _ a (play_isFunc x)
      ((obeys_iff m hx t x (i := .second) (iff_of_false e (by decide))).mpr f)).mp y)⟩
  refine fun h => ⟨_,positions_in m hx,fun p _ => positions_spec m hx p,?_⟩
  rcases h with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · refine ⟨_,z,_,hs,(strategy_iff m hx).mpr ⟨s,rfl⟩,?_⟩
    intro x a f o
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
    exact iff_of_true (w x a ((obeys_iff m hx s x (i := .first) (b := natZ 0)
      (iff_of_true rfl rfl)).mp o)) rfl
  refine ⟨_,natZ_mem m 1,_,hs,(strategy_iff m hx).mpr ⟨s,rfl⟩,?_⟩
  intro x a f o
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  exact iff_of_false (w x a ((obeys_iff m hx s x (i := .second)
    (iff_of_false nz (by decide))).mp o)) nz

theorem games (m : ModelsZFC M) (u : UnboundedSupercompacts M) :
    AllGroundGames (Berkeley.N M).carrier M := by
  intro X hx ne A ha
  obtain ⟨W,π,e,w,t,x,hx',ne',rfl,a,ha',rfl,_⟩ := hull m u hx ne ha m.1.empty
  have xw := Berkeley.sub W hx'
  have win := (Closed.games w e.count t).2.1 _ hx' ne' _ ha'
  have tr := win_code.transfer e.elem e.left e.right ![omegaZ,natZ 0,x,a] (by
    intro i; fin_cases i
    · exact e.omega
    · exact natZ_mem w.1 0
    · exact xw
    · exact Berkeley.sub W ha'.1)
  change Win W omegaZ (natZ 0) x a ↔ Win M (π omegaZ) (π (natZ 0)) (π x) (π a) at tr
  rw [e.fix,Copy.number e.elem w.1 e.right] at tr
  exact (win_iff m.1 (e.elem.maps xw)).mp (tr.mp ((win_iff w.1 xw).mpr win))

end
end UniversalDet.ExteriorHigh
