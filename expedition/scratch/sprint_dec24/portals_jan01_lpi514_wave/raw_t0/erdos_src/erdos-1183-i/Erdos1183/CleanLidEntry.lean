import Erdos1183.CleanLidWrite

/-!
Entrance into the ordinary schedule for every raw new row follows
from entrance of its representative. All equalities concern the
physical words and masks on the entire row.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {r : Record} {Ω G σ : Type*}
    {z q : P.Item S L}

def entry (J : ℕ) (z : P.Item S L) (r : Record) :=
  quota J z.val.1.i z.val.1.n (budget z.val.1.i) 0 ≤ ((panel z id).gate r).card ∨
  excess (budget z.val.1.i) z.val.1.i <
    (errors ((panel z id).start r) (panel z id).target \ (panel z id).gate r).card

theorem transfer (h : P.Batch J S L) (hw : r.Legal P S)
    (ha : J ≤ z.val.1.i) (hs : same J z q) : entry J q r → entry J z r := by
  obtain ⟨hi,hn,hc,he⟩ := hs
  have h₁ := z.good
  have h₂ := q.good
  have hb := h.birth_eq z.member ha
  rcases z with ⟨⟨⟨i,a,d,m⟩,c⟩,hz⟩
  rcases q with ⟨⟨⟨i',a',d',m'⟩,c'⟩,hq⟩
  change i = i' at hi
  change m = m' at hn
  change c = c' at hc
  subst i' m' c'
  let z : P.Item S L := ⟨(⟨i,a,d,m⟩,c),hz⟩
  let q : P.Item S L := ⟨(⟨i,a',d',m⟩,c),hq⟩
  change ∀ j < m, P.Sight (exacted J) (group i) (z.val.1.point j) (q.val.1.point j) at he
  have hs : (panel z id).start r = (panel q id).start r := by
    funext j
    have hr := hw.incoming h₁.active le_rfl
    rw [hb] at hr
    exact hr _ (h₁.covers j) _ (h₂.covers j) (he _ j.isLt)
  have hg : (panel z id).gate r = (panel q id).gate r := by
    ext j
    have he' := (he _ j.isLt).ordinary (t := i) (le_of_eq (congrArg exacted hb)) (Nat.zero_le _)
    have hr := hw.cover (h₁.covers j) (h₂.covers j) he'
    simp only [panel,screen,mem_filter,mem_univ,true_and]
    exact iff_of_eq (congrArg (· = true) hr)
  change entry J q r → entry J z r
  unfold entry
  rw [hs,hg]
  exact id

theorem enter (h : P.Batch J S L) (R : Ω → Record) (a : Ω) (ha : J ≤ z.val.1.i)
    (he : entry J z (R a)) :
    ((P.task J S L R).row z).carried J (fun i => budget i) a := by
  have hb := h.birth_eq z.member ha
  have hn : ¬((P.task J S L R).row z).height < J := not_lt.mpr ha
  have hx : ((P.task J S L R).row z).birth = J := hb
  rw [Track.carried,ite_eq_right hn,hx]
  simp only [Epoch.admitted,Track.earlier,Track.admission,ite_eq_right hn]
  exact he

namespace Setup
variable [Fintype G] [DecidableEq G] (v : Setup P S L J n G) (R : Ω → Record)

theorem at_sample (x : Ω) (y : v.Draws) (s : Sample P S L J)
    (hs : (v.path R s).gate.bound ≤ ((v.path R s).mask y).card ∨
      (v.path R s).gate.loss <
        (errors ((v.path R s).word x) ((v.path R s).target x) \ (v.path R s).mask y).card) :
    entry J s.row (v.write (R x) y) := by
  have hw : (panel s.row id).start (v.write (R x) y) = (v.path R s).word x := by
    funext j
    exact v.incoming _ _ (v.batch.birth_eq s.row.member s.fresh).le _
  have hg : (panel s.row id).gate (v.write (R x) y) = (v.path R s).mask y :=
    v.screen _ _ s R
  rw [entry,hw,hg]
  exact hs

theorem freshFrom (a : Ω × v.Draws) (hw : (R a.1).Legal P S)
    (he : ∀ s, (v.path R s).gate.bound ≤ ((v.path R s).mask a.2).card ∨
      (v.path R s).gate.loss <
        (errors ((v.path R s).word a.1) ((v.path R s).target a.1) \ (v.path R s).mask a.2).card)
    (z : P.Item S L) (hz : J ≤ z.val.1.i) :
    ((P.task J S L (v.next R)).row z).carried J (fun i => budget i) a := by
  obtain ⟨s,hs⟩ := represents hz
  have hh : (v.write (R a.1) a.2).Legal P S := v.legal (R a.1) a.2 hw
  have hd := v.at_sample R a.1 a.2 s (he s)
  have hg := transfer v.batch hh hz hs hd
  exact enter v.batch (v.next R) a hz hg

/-- Use the same sum and sigma decisions as the abstract product.
Synthesizing equality directly at the concrete subtype can select
classical equality and break definitional agreement of the laws. -/
scoped instance drawIndexEq {W : Type} {G : Type*} {Λ : G → Type*}
    [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)] :
    DecidableEq (Remote.Index W Λ) :=
  @instDecidableEqSum W (Sigma Λ) _ (@Sigma.instDecidableEqSigma G Λ _ _)

variable [Fintype Ω] {R} {k : v.First Ω} {μ : Law Ω}
    {early : σ → Remote.Restriction (P.KeysAt S J 0)}
    

set_option maxHeartbeats 60000 in
theorem fresh {ρ : Law (Ω × v.Draws)} (h : k.Success (v.path R) names μ early ρ)
    (hw : ∀ x, 0 < μ.mass x → (R x).Legal P S)
    (a : Ω × v.Draws) (ha : 0 < ρ.mass a) (z : P.Item S L) (hz : J ≤ z.val.1.i) :
    ((P.task J S L (v.next R)).row z).carried J (fun i => budget i) a := by
  have he := Remote.Plane.Kernel.Success.support h (x := a.1) (y := a.2) ha
  exact v.freshFrom R a (hw _ he.1) he.2.2.1 z hz

end Setup
end
end Erdos1183.World.Lid
