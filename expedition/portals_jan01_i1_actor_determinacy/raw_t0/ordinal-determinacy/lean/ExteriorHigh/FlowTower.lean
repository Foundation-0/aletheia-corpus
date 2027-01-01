import ExteriorHigh.FlowFall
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

structure Envelope (M X A : Z) (s : Frame) (G : Z) : Prop where
  initial : s.p = posZ ([] : List (Letter s.d.K))
  board : s.B ⊆ Positions M s.d.K
  outer : s.d.Q ∈ M
  inner : G ∈ s.d.Q
  support : s.d.K ∈ G
  deep : Deep M G
  buffer : ∀ x : Play (Letter X), playZ x ∈ M → playZ x ∈ A → ∀ F ∈ G, Buffer x s F

namespace Envelope
variable {s : Frame} (e : Envelope M X A s G)
include e
theorem sub (m : ModelsZF M) : G ⊆ M := fun _ h => m.trans _ (m.trans _ e.outer e.inner) h

theorem mem (m : ModelsZF M) : s.d.K ∈ M := e.sub m e.support

theorem positions (m : ModelsZF M) : Positions M s.d.K ∈ G := by
  rw [positions_eq m e.deep.model.1 e.support (e.mem m)]
  exact positions_in e.deep.model.1 e.support

theorem closed (m : ModelsZF M) {b : Z} (h : b ∈ M)
    (sub : b ⊆ Positions M s.d.K) : b ∈ G :=
  e.deep.rich.subsets _ (e.positions m) _ h sub
end Envelope

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable {g : ℕ → Z} {x : Play (Letter X)}

theorem realize (u : UnboundedSupercompacts M) (e : Envelope M X A s G)
    (i : playZ x ∈ M) (a : playZ x ∈ A)
    (seq : seqZ g ∈ M) (sub : ∀ n, g n ⊆ Positions M s.d.K)
    (hit : ∀ n, r.seed (prefixAt x n) ∈ r.push (prefixAt x n) (g n)) :
    ∃ v : Play (Letter s.d.K), playZ v ∈ M ∧ ∀ n, posZ (prefixAt v n) ∈ g n := by
  have m := r.base.outer
  have q := r.initial.model
  have h : seqZ g ∈ G := e.deep.rich.closed g seq fun n =>
    e.closed m.1 (snd_in m.1.trans (m.1.trans _ seq ((seqZ_apply g n _).mpr rfl))) (sub n)
  have z := hit 0
  have b : posZ ([] : List (Letter s.d.K)) ∈ g 0 := by
    simpa [prefixAt,seed,r.start,init,e.initial,r.empty] using z
  by_contra no
  have fail : Fails G s.d.K g := fun ⟨v,w,g⟩ => no ⟨v,e.sub m.1 w,g⟩
  obtain ⟨F,f,c⟩ := certificate e.deep.model e.support h b fail
  have h' := q.trans _ e.inner h
  have f' := q.trans _ e.inner f
  have rank : Ranking s.d.Q omegaZ s.d.K s.B (seqZ g) F := by
    have sub := e.board
    rw [positions_eq m.1 e.deep.model.1 e.support (e.mem m.1)] at sub
    intro p hp b _ l
    have v := snd_in e.deep.model.1.trans (e.deep.model.1.trans _ f l)
    obtain ⟨o,d⟩ := c.2 _ (sub hp) _ v l
    refine ⟨o,?_⟩
    rintro y hy ⟨i,w,j,k,g',z',z'',s',D,_,t,r'⟩
    exact d _ (sub hy) (relation_iff.mpr ⟨sub hp,sub hy,i,w,j,k,g',z',z'',s',D,
      snd_in e.deep.model.1.trans (e.deep.model.1.trans _ h t),t,r'⟩)
  obtain ⟨y,hy⟩ := r.exec i
  have descend := r.descends h' f' rank (by
    rw [e.initial]
    obtain ⟨b,_,v⟩ := c.1
    exact ⟨b,v⟩) hit
  have bf := e.buffer x i a F f
  exact hy.exclude m u i e.outer descend (by simpa [prefixAt,r.empty,init] using bf)
end Walk

end
end UniversalDet.ExteriorHigh.Flow
