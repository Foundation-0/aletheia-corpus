import Literature.Limit
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

open Weak.Device

def replies (D : Z) (b : Seat) (s : Strat) :=
  (sequences D omegaZ).sep fun x =>
    ∀ i ∈ rounds b D, pair (graphOn i (ev x)) (ev x i) ∈ strategyZ s

variable {r : Seat} {σ : Strat}

theorem replies_old (m : ModelsZF D) (hs : strategyZ σ ∈ D) (r : Seat) :
    replies D r σ ∈ D := by
  have w := Weak.Device.rounds_mem m r
  apply Rel.sep m (sequences_in m m.omega_mem)
  model

theorem seq (a : x ∈ replies D r σ) : x ∈ sequences D omegaZ := (mem_sep.mp a).1

theorem at_play (q : PlayNat) (i : ℕ) : ev (playZ q) (natZ i) = (q i).val :=
  ev_eq (isFunc_iff.mp (play_isFunc q)).2.1 ((seqZ_apply _ _ _).mpr rfl)

theorem history (q : PlayNat) (n : ℕ) :
    graphOn (natZ n) (ev (playZ q)) = posZ (prefixAt q n) := by
  ext z
  rw [Match.history_mem,graphOn,mem_range]
  constructor
  · rintro ⟨⟨i,h⟩,rfl⟩
    obtain ⟨k,l,rfl⟩ := natZ_cases h
    exact ⟨_,l,by dsimp; rw [at_play]⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨_,natZ_lt.mpr h⟩,by dsimp; rw [at_play]⟩

theorem follows (m : ModelsZF D) {q : PlayNat} (h : playZ q ∈ D) :
    playZ q ∈ replies D r σ ↔ Follows r σ q := by
  rw [replies,mem_sep,and_iff_right (play_mem h (play_isFunc _))]
  constructor
  · intro a n t
    have b := a _ ((round_iff m n).mpr t)
    rw [history,at_play,strategyZ_at] at b
    exact Subtype.ext b.symm
  intro a i e
  obtain ⟨n,rfl⟩ := omegaZ_cases (mem_sep.mp e).1
  rw [history,at_play,strategyZ_at,a n ((round_iff m n).mp e)]

theorem follow_play (m : ModelsZF D) (e : x ∈ replies D r σ) :
    ∃ q : PlayNat, playZ q ∈ D ∧ Follows r σ q ∧ playZ q = x := by
  obtain ⟨q,rfl⟩ := isFunc_iff_play.mp (play_fn (seq e))
  have o := play_old (seq e)
  exact ⟨_,o,(follows m o).mp e,rfl⟩

theorem replies_complete (m : ModelsZF D) (r : Seat) (σ : Strat) :
    Complete D (replies D r σ) := by
  obtain ⟨M,T,⟨b,c,w⟩,l⟩ := complete m
  refine ⟨M,T,⟨b,c,fun f a x e => w f a x (seq e)⟩,?_⟩
  intro p h st
  obtain ⟨y,e,ap⟩ := l p (Shr h fun _ a => seq a) st
  refine ⟨_,mem_sep.mpr ⟨e,?_⟩,ap⟩
  intro i t
  obtain ⟨n,rfl⟩ := omegaZ_cases (mem_sep.mp t).1
  obtain ⟨x,v,g⟩ := (finite (P := fun n x => ev x (natZ n) = ev y (natZ n))
    h (n+1) fun i _ => ap _ (natZ_in_omega i)).get h
  have e' : graphOn (natZ n) (ev x) = graphOn (natZ n) (ev y) := by
    ext z
    rw [graphOn,graphOn,mem_range,mem_range]
    constructor <;> rintro ⟨⟨j,k⟩,rfl⟩ <;> obtain ⟨i,hi,rfl⟩ := natZ_cases k <;>
      exact ⟨⟨_,k⟩,by dsimp; rw [g i (by omega)]⟩
  rw [← e',← g n (by omega)]
  exact (mem_sep.mp v).2 _ t

end Game

end
end UniversalDet.Literature
