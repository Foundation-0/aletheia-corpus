import ExteriorHigh.FlowUltra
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


def Contains (B p : Z) := ∃ q ∈ B, ∀ z ∈ q, z ∈ p

theorem parts {p q y : Z} {k n : ℕ} (l : k ≤ n) (p' : IsFunc (natZ k) K p)
    (q' : IsFunc (natZ n) K q) (s : UniqueValues y) (pq : p ⊆ y) (qq : q ⊆ y) : p ⊆ q := by
  intro z i
  obtain ⟨a,h,b,_,rfl⟩ := mem_prod.mp (p'.1 i)
  obtain ⟨j,jk,rfl⟩ := natZ_cases h
  obtain ⟨u,r,_⟩ := q'.2 _ (natZ_lt.mpr (jk.trans_le l))
  rw [s (pq i) (qq r)]
  exact r

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable (e : Envelope M X A s G)
include r e
theorem source {k : ℕ} (b : B ∈ M) (p : B ⊆ tuples M s.d.K k) : B ∈ s.d.Q :=
  r.in_source e b (fun _ h => sub_pos r.base.outer.1 (e.mem r.base.outer.1) _ (p h))

theorem all_mapped (l : List (Letter X)) {k : ℕ} (b : B ∈ M) (p : B ⊆ tuples M s.d.K k) :
    ∀ z ∈ r.push l B, IsFunc (natZ k) (r.push l s.d.K) z := by
  have q := r.initial.model
  have m := r.model l
  have j := r.elem l
  have c : Expressible (fun _ (v : Fin 3 → Z) => ∀ z ∈ v 0, IsFunc (v 1) (v 2) z) :=
    by firstOrder
  have a : ∀ z ∈ r.push l B, IsFunc (r.push l (natZ k)) (r.push l s.d.K) z :=
    (c.transfer j q.trans m.trans ![B,natZ k,s.d.K] (by
      intro i;fin_cases i; exact r.source e b p; exact natZ_mem q _;exact r.initial.ready.board.top)).mp
      (fun _ i => (book_iff.mp (p i)).2)
  rwa [Copy.number j q m.trans] at a

theorem project_aux (l : List (Letter X)) {k : ℕ} (u : k ≤ l.length)
    (b : B ∈ M) (p : B ⊆ tuples M s.d.K k) :
    B ∈ r.label (l.take k) ↔ Contains (r.push l B) (r.seed l) := by
  induction l using List.reverseRecOn with
  | nil =>
    have y : k = 0 := by simpa using u
    subst k
    rw [List.take_zero,r.label_iff]
    exact ⟨fun h => ⟨_,h.2.2,fun _ l => l⟩,fun ⟨z,i,s⟩ =>
      ⟨b,p,Match.agree (r.all_mapped e [] b p _ i) (r.typed [])
        (isFunc_iff.mp (r.typed [])).2.1 (fun _ h => s _ h) (fun _ h => h) ▸ i⟩⟩
  | append_singleton l y ih =>
    rcases u.eq_or_lt with rfl|lt
    · rw [List.take_length,r.label_iff]
      have z := r.typed (l ++ [y])
      exact ⟨fun h => ⟨_,h.2.2,fun _ l => l⟩,fun ⟨a,i,s⟩ =>
        ⟨b,p,Match.agree (r.all_mapped e _ b p _ i) z
          (isFunc_iff.mp z).2.1 (fun _ h => s _ h) (fun _ h => h) ▸ i⟩⟩
    have k' : k ≤ l.length := by simpa using lt
    rw [List.take_append_of_le_length k',ih k']
    have t := r.pre l y
    have c : Expressible (fun _ (v : Fin 2 → Z) => Contains (v 0) (v 1)) :=
      by unfold Contains;firstOrder
    have map : Contains (r.push l B) (r.seed l) ↔
      Contains (r.push (l ++ [y]) B) ((r.t l y).j (r.seed l)) := by
      rw [append]
      exact c.transfer t.action.move.step.elem (r.model l).trans t.target.model.trans
        ![r.push l B,r.seed l] (by intro i;fin_cases i
                                   exact (r.elem l).maps (r.source e b p);exact r.position l)
    rw [map]
    constructor
    · rintro ⟨z,i,h⟩
      exact ⟨z,i,fun _ d => r.seed_step l y (h _ d)⟩
    rintro ⟨z,i,h⟩
    have m := parts k' (r.all_mapped e _ b p z i) (r.mapped (y := y) l (r.typed l) (r.position l))
      (isFunc_iff.mp (r.typed (l ++ [y]))).2.1 (fun _ d => h _ d) (r.seed_step l y)
    exact ⟨z,i,fun _ d => m d⟩

theorem projects (l : List (Letter X)) {k : ℕ} (u : k ≤ l.length)
    (b : B ∈ M) (p : B ⊆ tuples M s.d.K k) :
    B ∈ r.label (l.take k) ↔ restrictPre M s.d.K l.length B ∈ r.label l := by
  have m := r.base.outer.1
  have q := r.initial.model
  have t := r.model l
  have c : Expressible (fun _ (v : Fin 3 → Z) => ∀ z ∈ v 0, Contains (v 1) z ↔ z ∈ v 2) :=
    by unfold Contains;firstOrder
  have v := pre_mem m (e.mem m) b l.length
  have h := c.transfer (r.elem l) q.trans t.trans
    ![tuples M s.d.K l.length,B,restrictPre M s.d.K l.length B] (by
      intro i; fin_cases i
      exact q.trans _ e.inner (r.tuples_in e _)
      exact r.source e b p
      exact r.subset_in e (l := l) (B := restrictPre M s.d.K l.length B) v sep_subset)
  have g : Contains (r.push l B) (r.seed l) ↔ r.seed l ∈ r.push l (restrictPre M s.d.K l.length B) :=
    h.mp (fun _ i => ⟨fun h => mem_sep.mpr ⟨i,h⟩,fun y => (mem_sep.mp y).2⟩) _
      (r.label_iff.mp (r.unit e l)).2.2
  rw [r.project_aux e l u b p,g,r.label_iff]
  exact ⟨fun i => ⟨v,sep_subset,i⟩,fun i => i.2.2⟩

theorem system {χ : Ord} (b : s.a = χ.toZFSet) (x : Letter X) :
    ExteriorHigh.System M X s.d.K χ r.label :=
  ⟨e.mem r.base.outer.1,r.internal e,r.measure e,r.many e χ b x,
    fun l _ u _ i p => r.projects e l u i p⟩

end Walk

end
end UniversalDet.ExteriorHigh.Flow
