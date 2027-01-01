import Erdos1183.CleanRun

/-!
A sign-independent superset of the ignored positions. A live mask
can be ignored only at the original prefix and below its threshold.
After the live window every ignored position lies in that same prefix.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

variable {s a b m : ℕ} {q : State s} {z w : Word s} {g : Step s} {L : List (Step s)}

theorem flip_comm (w : Word s) (I J : Sites s) :
    flip (flip w I) J = flip (flip w J) I := by
  ext i
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [flip,hi,hj]

def acted (w : Word s) : List (Step s) → Word s
  | [] => w
  | g::gs => acted (flip w g.edit) gs

theorem acted_flip (w : Word s) (I : Sites s) (L : List (Step s)) :
    acted (flip w I) L = flip (acted w L) I := by
  induction L generalizing w with
  | nil => rfl
  | cons g gs ih => rw [acted,acted,flip_comm w I,ih]

theorem run_word (q : State s) (L : List (Step s)) : (run q L).word = acted q.word L := by
  induction L generalizing q with
  | nil => rfl
  | cons g gs ih => rw [run,ih,Step.evolve_word,acted]

namespace Step

def outside (g : Step s) (a : ℕ) :=
  if g.live then
    if (g.masks.through a).card < g.threshold then g.masks.through a else ∅
  else g.masks.through a

def late (g : Step s) (a : ℕ) := if g.live then ∅ else g.masks.through a

def liveCost (g : Step s) := if g.live then g.threshold else 0

theorem live_bound (g : Step s) (a : ℕ) :
    (g.outside a).card ≤ g.liveCost + (g.late a).card := by
  by_cases hl : g.live = true
  · by_cases h : (g.masks.through a).card < g.threshold
    · simpa [outside,hl,h,liveCost,late] using h.le
    · simp [outside,hl,h,liveCost,late]
  · simp [outside,hl,liveCost,late]

theorem erased_sub (ha : a ≤ q.level) (hb : q.level ≤ g.last)
    (hw : g.live = true → g.last ≤ a+1) :
    (g.evolve q).ignored ⊆ q.ignored ∪ g.outside a := by
  by_cases hr : g.refresh q
  · rw [g.evolve_refresh hr]
    exact empty_subset _
  rw [g.evolve_erase hr]
  refine union_subset_union Subset.rfl ?_
  by_cases hl : g.live = true
  · have h₀ := hw hl
    have h₁ := lt_of_le_of_ne hb (fun he => hr (Or.inl he))
    have he : q.level = a := by omega
    have ht := g.short_if_live hr hb hl
    rw [he] at ht
    simp [he,outside,hl,ht]
  · simp only [outside,hl]
    exact g.masks.nested ha

end Step

def outside (a : ℕ) : List (Step s) → Sites s
  | [] => ∅
  | g::gs => g.outside a ∪ outside a gs

def liveCost : List (Step s) → ℕ
  | [] => 0
  | g::gs => g.liveCost + liveCost gs

def lateCost (a : ℕ) : List (Step s) → ℕ
  | [] => 0
  | g::gs => (g.late a).card + lateCost a gs

theorem outside_card (a : ℕ) (L : List (Step s)) :
    (outside a L).card ≤ liveCost L + lateCost a L := by
  induction L with
  | nil => simp [outside,liveCost,lateCost]
  | cons g gs ih =>
    rw [outside,liveCost,lateCost]
    refine (card_union_le _ _).trans ?_
    have h := g.live_bound a
    omega

theorem ignored_sub (ho : ordered b L) (hs : shortLive a L)
    (ha : a ≤ q.level) (hb : q.level ≤ b) :
    (run q L).ignored ⊆ q.ignored ∪ outside a L := by
  induction L generalizing q b with
  | nil => simp [run,outside]
  | cons g gs ih =>
    have hg := hb.trans ho.1
    have he := g.erased_sub ha hg (hs _ (List.mem_cons_self ..))
    have hn := g.level_mono hg
    rw [run,outside,← union_assoc]
    exact Subset.trans (ih ho.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (ha.trans hn.1) hn.2) (union_subset_union he Subset.rfl)

theorem proxy_failure {I : Sites s} (ho : ordered a L) (hs : shortLive a L)
    (hf : ¬ (run (State.clear (flip w I) a) L).Good z m) :
    (errors (flip (acted w L) I) z \ outside a L).card ≤ m := by
  let q := State.clear (flip w I) a
  have he : (run q L).ignored ⊆ outside a L := by
    simpa only [q,State.clear,empty_union] using ignored_sub (q := q) ho hs le_rfl le_rfl
  have hw : (run q L).word = flip (acted w L) I := (run_word q L).trans (acted_flip w I L)
  rw [← hw]
  refine (card_le_card ?_).trans (Nat.le_of_not_gt hf)
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (he h)⟩



/-- A symbolic row need name only the labels up to its own last
active level. A larger edit is contained in the sign-independent proxy. -/
def projected (h : ℕ) (w : Word s) : List (Step s) → Word s
  | [] => w
  | g::gs => projected h (if g.last ≤ h then flip w g.edit else w) gs

theorem projected_flip (h : ℕ) (w : Word s) (I : Sites s) (L : List (Step s)) :
    projected h (flip w I) L = flip (projected h w L) I := by
  induction L generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [projected,projected]
    by_cases hg : g.last ≤ h
    · simp only [hg,↓reduceIte,flip_comm w I,ih]
    · simp only [hg,↓reduceIte,ih]

theorem run_mono (ho : ordered b L) (hb : q.level ≤ b) : q.level ≤ (run q L).level := by
  induction L generalizing b q with
  | nil => exact le_rfl
  | cons g gs ih =>
    have he := g.level_mono (hb.trans ho.1)
    exact he.1.trans (ih ho.2 he.2)

theorem acted_agree {h : ℕ} (ho : ordered b L) (hs : shortLive a L)
    (ha : a ≤ q.level) (hb : q.level ≤ b) (hl : (run q L).level ≤ h)
    {i : Fin s} (hi : i ∉ outside a L) (w : Word s) :
    acted w L i = projected h w L i := by
  induction L generalizing b q w with
  | nil => rfl
  | cons g gs ih =>
    have he := g.level_mono (hb.trans ho.1)
    have hn := ih ho.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (ha.trans he.1) he.2 hl (fun hx => hi (mem_union_right _ hx))
    rw [acted,projected,hn]
    by_cases hg : g.last ≤ h
    · simp only [hg,↓reduceIte]
    · have hr : ¬ g.refresh q := by
        intro h'
        have hr := (run_mono ho.2 he.2).trans hl
        rw [g.evolve_refresh h'] at hr
        exact hg hr
      have hsub : g.edit ⊆ g.outside a := by
        by_cases hv : g.live = true
        · have hw := hs g (List.mem_cons_self ..) hv
          have ht := lt_of_le_of_ne (hb.trans ho.1) (fun e => hr (Or.inl e))
          have heq : q.level = a := by omega
          have ht' := g.short_if_live hr ht.le hv
          rw [heq] at ht'
          simp only [Step.outside,hv,ht',↓reduceIte]
          exact g.masks.nested (ha.trans ht.le)
        · simp only [Step.outside,hv]
          exact g.masks.nested (ha.trans (hb.trans ho.1))
      have hoff : i ∉ g.edit := fun hx => hi (mem_union_left _ (hsub hx))
      simp only [hg,↓reduceIte,projected_flip,flip_off hoff]

theorem projected_failure {h : ℕ} {I : Sites s} (ho : ordered a L) (hs : shortLive a L)
    (hl : (run (State.clear (flip w I) a) L).level ≤ h)
    (hf : ¬ (run (State.clear (flip w I) a) L).Good z m) :
    (errors (flip (projected h w L) I) z \ outside a L).card ≤ m := by
  refine le_trans (card_le_card ?_) (proxy_failure ho hs hf)
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have e := acted_agree ho hs le_rfl le_rfl hl hn (flip w I)
  rw [acted_flip,projected_flip] at e
  rw [mem_errors] at hi
  exact mem_sdiff.mpr ⟨mem_errors.mpr (by rw [e]; exact hi),hn⟩



def lateUnion (a : ℕ) : List (Step s) → Sites s
  | [] => ∅
  | g::gs => g.late a ∪ lateUnion a gs

theorem live_remainder (a : ℕ) (L : List (Step s)) :
    (outside a L \ lateUnion a L).card ≤ liveCost L := by
  induction L with
  | nil => simp [outside,lateUnion,liveCost]
  | cons g gs ih =>
    have hs : outside a (g::gs) \ lateUnion a (g::gs) ⊆
        (g.outside a \ g.late a) ∪ (outside a gs \ lateUnion a gs) := by
      intro i hi
      simp only [outside,lateUnion,mem_sdiff,mem_union] at hi ⊢
      tauto
    have hg : (g.outside a \ g.late a).card ≤ g.liveCost := by
      by_cases hl : g.live = true
      · simpa [Step.late,hl,Step.liveCost] using g.live_bound a
      · simp [Step.outside,Step.late,hl,Step.liveCost]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hg ih))

theorem outside_bill (a : ℕ) (L : List (Step s)) (D : Sites s) :
    (outside a L \ D).card ≤ liveCost L + (lateUnion a L \ D).card := by
  have he : outside a L \ D ⊆ (outside a L \ lateUnion a L) ∪ (lateUnion a L \ D) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    tauto
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (live_remainder a L) _))

end
end Erdos1183.Near
