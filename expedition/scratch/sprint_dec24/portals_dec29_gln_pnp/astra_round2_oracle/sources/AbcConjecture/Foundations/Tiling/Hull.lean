module

public import AbcConjecture.Foundations.Tiling.FiltrationPartyEnds
public import AbcConjecture.Foundations.Tiling.Pencil
import AbcConjecture.Foundations.Tiling.PencilLaws.ColumnLaw
import AbcConjecture.Foundations.Tiling.BasisEnds.Spans

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def End.tell (e : End A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (lab : ∀ p, A → M p)
    (q : Q → E2) : End A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  finX := Sum.rec e.finX inferInstance
  T ω z := if ∀ p, z (.inr p) = lab p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

def End.HullOf (e' e : End A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (lab : ∀ p, A → M p) (q : Q → E2),
    e'.Img (e.tell M lab q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab p ω

def End.IsIdleExtension (R : ℝ) (e' e : End A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → E2), (∀ p, ‖q p‖ ≤ R) ∧ e'.Img (e.tell (fun _ => Unit) (fun _ _ => ()) q)

namespace End
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem tell_T (e : End A) (lab : ∀ p, A → M p) (q : Q → E2) (ω z) :
    (e.tell M lab q).T ω z = chi (∀ p, z (.inr p) = lab p ω) * e.T ω fun l => z (.inl l) := ite_eq_chi_mul _

private theorem tot_tell (e : End A) (lab : ∀ p, A → M p) (q : Q → E2) (z) :
    (e.tell M lab q).tot z = e.tot fun l => z (.inl l) := by
  refine congrArg (· + e.w0) ((Fintype.sum_sum_type fun l => (e.tell M lab q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def labelledLetters (e : End A) (lab : ∀ p, A → M p) (q : Q → E2) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.tell M lab q).X l := Sum.rec y fun p => lab p ω

private theorem tot_tell_labelledLetters (e : End A) (lab : ∀ p, A → M p) (q : Q → E2) (ω y) :
    (e.tell M lab q).tot (labelledLetters e lab q ω y) = e.tot y := tot_tell ..

private theorem Spans.tell {P : A → Type} [∀ ω, Fintype (P ω)] {e : End A} {n c} (h : e.Spans (P := P) n c)
    (lab : ∀ p, A → M p) (q : Q → E2) :
    (e.tell M lab q).Spans (fun ω y => labelledLetters e lab q ω (n ω y)) c := fun ω x => by
  refine (tell_T ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (chi_and _ _).symm.trans (congrArg chi (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem img_tell (e : End A) (lab : ∀ p, A → M p) (q : Q → E2) : e.Img (e.tell M lab q) :=
  ((Spans.self e).loc ((Spans.self e).tell lab q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (tot_tell_labelledLetters ..).ge).img fun l => .inr ⟨.inl l, rfl⟩

private theorem mul_tell_img {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : End A) (f : End B)
    (lab : ∀ p, A → M p) (q : Q → E2) (lab' : ∀ p, B → M' p) (q' : Q' → E2) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → lab p ω.1 = lab p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → lab' p ω.2 = lab' p ω'.2) :
    ((e.tell M lab q).mul (f.tell M' lab' q')).Img ((e.mul f).tell N lb (Sum.elim q q')) := by
  refine ((((Spans.self e).tell lab q).mul ((Spans.self f).tell lab' q')).loc
    (((Spans.self e).mul (Spans.self f)).tell lb _) ?_ fun ω y => le_of_eq ?_).img ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [tot_join, tot_tell_labelledLetters, tot_tell_labelledLetters, tot_tell_labelledLetters, tot_join]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem blk_tell_img (a : ι → End A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (lab : ∀ i p, A → M i p) (q : ∀ i, Q i → E2) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ lab i p ω.2 = lab i p ω'.2) :
    (blk fun i => (a i).tell (M i) (lab i) (q i)).Img ((blk a).tell N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).tell (M i) (lab i) (q i)
  have old (i l j ω) (y : ∀ l, (a j).X l) :
      emb a' j (labelledLetters (a j) (lab j) (q j) ω y) (some ⟨i, .inl l⟩) = emb a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (emb_self (a := a') _ _).trans (emb_self y l).symm
    · exact (emb_ne (a := a') _ hj _).trans (emb_ne y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      emb a' i (labelledLetters (a i) (lab i) (q i) ω y) (some ⟨i, .inr p⟩) = some (lab i p ω) := emb_self (a := a') _ _
  refine ((Spans.blk fun i => (Spans.self (a i)).tell (lab i) (q i)).loc
    ((Spans.blk fun i => Spans.self (a i)).tell lb _) ?_ fun ω y => le_of_eq ?_).img ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (old i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (old i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (emb_ne (a := a') _ (Ne.symm hj) _).trans (emb_ne (a := a') _ hj'.symm _).symm
  · exact (tot_emb (a := a') _).trans ((tot_tell_labelledLetters ..).trans ((tot_tell_labelledLetters ..).trans (tot_emb y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem exists_label_reading (e : End A) {N : Type} [Nonempty N] (lab : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end End

section
set_option linter.unusedSectionVars false
theorem End.Img.hullOf {e e' : End A} (h : e'.Img e) : e'.HullOf e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (End.img_tell ..),
    fun p => p.elim⟩
theorem End.Img.idleOf_of_img {e e' : End A} (h : e'.Img e) (R : ℝ) : e'.IsIdleExtension R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (End.img_tell ..)⟩
theorem End.HullOf.up {e e' : End A} (h : e'.HullOf e) (c : ℝ) : (e'.up c).HullOf (e.up c) :=
  let ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  ⟨Q, _, M, _, lab, q, h.up le_rfl, hq⟩
theorem End.IsIdleExtension.up {R : ℝ} {e e' : End A} (h : e'.IsIdleExtension R e) (c : ℝ) : (e'.up c).IsIdleExtension R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem End.HullOf.mul {e e' : End A} {f f' : End B} (h : e'.HullOf e) (h' : f'.HullOf f) :
    (e'.mul f').HullOf (e.mul f) := by
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, lab', q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (lab p ω.1)) fun p ω => some (lab' p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (End.mul_tell_img e f lab q lab' q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (End.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (End.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem End.IsIdleExtension.mul {R : ℝ} {e e' : End A} {f f' : End B} (h : e'.IsIdleExtension R e) (h' : f'.IsIdleExtension R f) :
    (e'.mul f').IsIdleExtension R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (End.mul_tell_img e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem End.blk_hullOf {a a' : ι → End A} (h : ∀ i, (a' i).HullOf (a i)) : (blk a').HullOf (blk a) := by
  choose Q _ M _ lab q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (lab p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (blk_img h).trans
    (blk_tell_img a lab q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (lab i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have hω' : ω'.1 = i := not_not.1 fun hω' => by cases e'.trans (ite_eq_right hω')
    exact ⟨hω', Option.some.inj (e'.trans (ite_eq_left hω'))⟩
  · obtain ⟨r', hr'⟩ := exists_label_reading (blk a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := exists_emb hx
      by_cases hj : j = i
      · subst hj
        rw [blk_T_emb] at hx
        exact (congrArg _ (emb_self y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (emb_ne y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : End B) (u : End A) (k : B → A → ℚ)
include hG

private theorem ex_link_tell {M Q : Type} [Fintype M] [Fintype Q] (lab : A → M) (q : Q → E2) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω) {δ : ℝ}
    (hδ : HalfPerimeter (u.d '' S ∪ Set.range q) ≤ HalfPerimeter (u.d '' S) + δ) :
    (link s t (u.tell (fun _ => M) (fun _ => lab) q) k).ex F G ≤
      (link s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨ω₀⟩⟩
  · rw [WeightedPlacedTensor.ex_of_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedPlacedTensor.ex_nonneg ..) (Real.exp_pos _).le
  let a := link s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => lab ω₀) r
  have hc : a.Knows S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hv : ∀ v ∈ S', c v (z v) = lab α := fun v hv => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hv).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (hv v h).trans (hv w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hv).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (link s t (u.tell (fun _ => M) (fun _ => lab) q) k).Img (a.addLabelLegs (.inr l₀) (c (.inr l₀)) q) := by
    refine WeightedPlacedTensor.Img.of_reads (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((ite_eq_chi_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (End.tell_T ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => chi (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((tot_link ..).trans (Eq.symm ((WeightedPlacedTensor.tot_addLabelLegs ..).trans ((tot_link ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (End.tot_tell u (fun _ => lab) q fun l => z (.inr l)).symm
  refine (h₁.ex_le F hG).trans ((WeightedPlacedTensor.ex_labelTransfer_le F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [V1_eq_halfPerimeter, V1_eq_halfPerimeter, Set.Sum.elim_range, hS']
  have h₂ := WeightedPlacedTensor.ex_nonneg F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem ex_link_hull {u' : End A} (h : u'.HullOf u) : (link s t u' k).ex F G ≤ (link s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  refine ((link_img (End.Img.refl t) h k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨ω₀⟩⟩
  · rw [WeightedPlacedTensor.ex_of_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact WeightedPlacedTensor.ex_nonneg ..
  suffices H : ∀ D : Finset Q, (link s t (u.tell M (D.piecewise lab fun p _ => lab p ω₀) q) k).ex F G ≤
      (link s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (link_step (End.Loc.refl t) (((End.Spans.self u).tell _ q).loc (End.Spans.self u) ?_
      fun _ _ => (End.tot_tell_labelledLetters ..).le) k).img.ex_le F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise lab fun p _ => lab p ω₀
    have hbd : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := ex_link_tell (F := F) (s := s) hG t (u.tell M lb q) k (lab p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => lab p ω₀) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((End.tell_T ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.tell M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← firstIntrinsicVolume_convexHull hbd]
        exact firstIntrinsicVolume_mono (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 hbd))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((link_step (End.Loc.refl t) (((End.Spans.self u).tell _ q).loc
      (((End.Spans.self u).tell lb q).tell _ _) ?_ fun _ _ => le_of_eq ?_) k).img.ex_le F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise lab (fun p _ => lab p ω₀) p' ω =
          (insert p D).piecewise lab (fun p _ => lab p ω₀) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [End.tot_tell_labelledLetters, End.tot_tell_labelledLetters, End.tot_tell_labelledLetters]

private theorem expValue_link_le_of_idle {R : ℝ} (hR : 0 ≤ R) {a a' : ι → End A} (h : ∀ i, (a' i).IsIdleExtension R (a i))
    (k : B → ι × A → ℚ) : (link s t (End.blk a') k).ex F G ≤
      (link s t (End.blk a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((link_img (End.Img.refl t) ((End.blk_img h).trans (End.blk_tell_img a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [WeightedPlacedTensor.ex_of_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedPlacedTensor.ex_nonneg ..) (Real.exp_pos _).le
  refine ex_link_tell hG t (End.blk a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt End.blk_T_of_ne hx)
  · refine (firstIntrinsicVolume_le_add_pi_mul_of_dist_le (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem ex_pencil_hull {s G : ℝ} (hG : 0 < G) {b b' : κ → End A} {a a' : ι → End A} (hb : ∀ k, (b' k).HullOf (b k))
    (ha : ∀ i, (a' i).HullOf (a i)) (m : Matrix κ ι ℚ) : (pencil s b' a' m).ex F G ≤ (pencil s b a m).ex F G := by
  rw [pencil, pencil, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up]
  refine mul_le_mul_of_nonneg_left ((ex_link_hull hG _ _ _ (End.blk_hullOf ha)).trans ?_) (Real.exp_pos _).le
  rw [ex_link_swap, ex_link_swap F G s (End.blk b)]
  exact ex_link_hull hG _ _ _ (End.blk_hullOf hb)

theorem expValue_pencil_le_of_idle {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → End A} {a a' : ι → End A}
    (hb : ∀ k, (b' k).IsIdleExtension R (b k)) (ha : ∀ i, (a' i).IsIdleExtension R (a i)) (m : Matrix κ ι ℚ) :
    (pencil s b' a' m).ex F G ≤ (pencil s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [pencil, pencil, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (WeightedPlacedTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((expValue_link_le_of_idle hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [ex_link_swap, ex_link_swap F G s (End.blk b)]
  exact expValue_link_le_of_idle hG _ hR hb _

variable {I : Finset Bit} {j : ℕ} {x : LeveledPartitionParty Bit} {E E' : Finset ℝ}

private def partyEndLetters (x : LeveledPartitionParty Bit) (E : Finset ℝ) (ω : Words I j) : ∀ l, (partyEndAtLevels I j x E).X l :=
  Option.rec ω fun e => ω.lab (x e)

private theorem spans_partyEndAtLevels (x : LeveledPartitionParty Bit) (E : Finset ℝ) :
    (partyEndAtLevels I j x E).Spans (fun ω (_ : Unit) => partyEndLetters x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (ite_eq_chi_mul 1).trans (congrArg (chi · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem tot_partyEndAtLevels (z) : (partyEndAtLevels I j x E).tot z = -latWt x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem partyEndAtLevels_img (h : E ⊆ E') : (partyEndAtLevels I j x E).Img (partyEndAtLevels I j x E') := by
  refine ((spans_partyEndAtLevels x E).loc (spans_partyEndAtLevels x E') ?_ fun _ _ => ((tot_partyEndAtLevels _).trans (tot_partyEndAtLevels _).symm).le).img ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem eq_top_of_breaksIn (hx : x.Plus) (hE : BreaksIn x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem partyEndAtLevels_le (hx : x.Plus) (hE : BreaksIn x E) (hE' : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * wd j ≤ R) :
    ∃ e, (partyEndAtLevels I j x E').IsIdleExtension R e ∧ e.HullOf (partyEndAtLevels I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let lab (t : Q) (ω : Words I j) : Labels I j := ω.lab (x t.1)
  let q (t : E') : E2 := !₂[t * wd j, 0]
  refine ⟨(partyEndAtLevels I j x E).tell (fun _ => Labels I j) lab fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, lab, _, End.Img.refl _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * wd j := mul_nonneg (hE' t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((spans_partyEndAtLevels x E').loc (((spans_partyEndAtLevels x E).tell _ _).tell _ q) ?_ fun _ _ => le_of_eq ?_).img ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.lab (x t) = ω'.lab (x t)
        rw [eq_top_of_breaksIn hx hE (hE' t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [End.tot_tell_labelledLetters, End.tot_tell_labelledLetters, tot_partyEndAtLevels, tot_partyEndAtLevels]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, hmin⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hE' t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => hmin u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (Words.lab (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * wd j, 0] : E2) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := chi_ne_zero.1 (left_ne_zero_of_mul ((ite_eq_chi_mul 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (Words.lab (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.lab hxe.symm)

end AbcFoundations.Tiling
