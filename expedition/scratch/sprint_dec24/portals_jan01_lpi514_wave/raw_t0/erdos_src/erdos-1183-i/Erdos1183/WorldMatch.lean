import Erdos1183.WorldPanel

/-! Equality of physical gate tests. Match only the trial levels
through the chosen prefix, even at a late erasure test. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}

namespace Batch
variable (v : P.Batch J S L)
include v

theorem unpack (hg : g ∈ (P.task J S L R).slots) :
    J ≤ g.1 ∧ g.1 < nextEpoch J ∧ g.2 ≤ group g.1 := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_program.mp hg
  exact ⟨h₁,h₂.trans_eq (finish_at J),h₃⟩

theorem same_bad {x : (P.task J S L R).Space} (hg : g ∈ (P.task J S L R).slots)
    (hw : (R x.1).Legal P S) (hi : z.val.1.i = q.val.1.i)
    (hn : z.val.1.n = q.val.1.n) (hc : z.val.2 = q.val.2) (ha : z.val.1.i ≤ g.1)
    (hb : z.val.1.i < g.1 → group z.val.1.i ≤ g.2)
    (hs : ∀ j < z.val.1.n, P.Sight (exacted J) (group z.val.1.i ⊔ g.2)
      (z.val.1.point j) (q.val.1.point j)) :
    ((P.task J S L R).raw.test g z x).bad = ((P.task J S L R).raw.test g q x).bad := by
  obtain ⟨hj,ht,hl⟩ := v.unpack hg
  have he := v.at_epoch hj ht
  have hex : P.phase.exacted g.1 = exacted J := congrArg exacted he
  have h₁ := z.good
  have h₂ := q.good
  have hu := z.scale
  rcases z with ⟨⟨⟨i,a,d,n⟩,c⟩,hz⟩
  rcases q with ⟨⟨⟨i',a',d',n'⟩,c'⟩,hq⟩
  change i = i' at hi
  change n = n' at hn
  change c = c' at hc
  subst i' n' c'
  let z : P.Item S L := ⟨(⟨i,a,d,n⟩,c),hz⟩
  let q : P.Item S L := ⟨(⟨i,a',d',n⟩,c),hq⟩
  change i ≤ g.1 at ha
  change ∀ j < n, P.Sight (exacted J) (group i ⊔ g.2)
    (z.val.1.point j) (q.val.1.point j) at hs
  have hk (u l : ℕ) (hu : u ≤ g.1) (hl : l ≤ group i ⊔ g.2) (j : Fin n) :
      P.phase.name u l (z.val.1.point j) = P.phase.name u l (q.val.1.point j) :=
    (hs _ j.isLt).ordinary ((P.phase.monotone hu).trans_eq hex) hl
  refine Panel.same_bad (p := panel z R) (q := panel q R) (s := n)
    (A := fun i => (budget i:ℝ)) (x := x) (b := epoch P.B i) (i := i)
    (fun a => P.frozen S J i (R a)) (fun a => P.lid S (R a))
    (List.mem_toFinset.mpr hg) hj hu ha hl hb le_rfl ?_ rfl ?_ ?_
  · funext j
    have hr := hw.incoming h₁.active ha
    rw [he] at hr
    exact hr _ (h₁.covers j) _ (h₂.covers j) ((hs _ j.isLt).mono le_rfl le_sup_left)
  · ext j
    have hr := hw.cover (h₁.covers j) (h₂.covers j) (hk i 0 ha (Nat.zero_le _) j)
    simp only [panel,screen,mem_filter,mem_univ,true_and]
    exact iff_of_eq (congrArg (· = true) hr)
  · intro u hu l hl
    funext j
    exact Phase.key_eq.mpr (hk u l hu hl j)
end Batch
end World
end
end Erdos1183
