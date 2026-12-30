module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u

namespace PreLen
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_sup_le (A A' B B' : M.toPP.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle _ (A' ⊔ B) _).trans (add_le_add (M.rel_sup_le _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.rel_sup_le _ _ _

theorem rel_inf_inf_le (A A' B B' : M.toPP.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle _ (A' ⊓ B) _).trans (add_le_add (M.rel_inf_le _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.rel_inf_le _ _ _

theorem rel_mono {A A' B B' : M.toPP.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_mono_left hA B).trans (M.rel_anti_right A' hB)

theorem rel_le_of_split {P P' Q X : M.toPP.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have hZ : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.rel_mono_left le_sup_left P').trans
    ((M.rel_triangle (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf]
    exact (M.rel_mono_left hZ _).trans (M.rel_sup_le _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel_sup_left', inf_comm]

theorem exists_thin_step {P : ℝ → M.toPP.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.rel_anti_right _ (hP (ht n))))

def Near {α : Type} (l : Filter α) (A B : α → M.toPP.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace Near
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toPP.Sub ι}

theorem of_rel_le {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.Near l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem of_le (h : ∀ᶠ x in l, A x ≤ B x) : M.Near l A B :=
  of_rel_le tendsto_const_nhds (h.mono fun _ hx => (M.rel_of_le hx).le)

theorem trans (h : M.Near l A B) (h' : M.Near l B C) : M.Near l A C :=
  of_rel_le (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_triangle _ _ _)

theorem mono (h : M.Near l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.Near l A B :=
  ((of_le hA).trans h).trans (of_le hB)

theorem sup (h : M.Near l A A') (h' : M.Near l B B') : M.Near l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  of_rel_le (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_sup_sup_le _ _ _ _)

theorem inf (h : M.Near l A A') (h' : M.Near l B B') : M.Near l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  of_rel_le (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_inf_inf_le _ _ _ _)

theorem sup_le (h : M.Near l A C) (h' : M.Near l B C) : M.Near l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.sup h'

theorem le_inf (h : M.Near l A B) (h' : M.Near l A C) : M.Near l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.inf h'

theorem finsetSup_le {J : Type*} {s : Finset J} {F : J → α → M.toPP.Sub ι} (h : ∀ j ∈ s, M.Near l (F j) C) :
    M.Near l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).sup_le (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem le_finsetInf {J : Type*} {s : Finset J} {F : J → α → M.toPP.Sub ι} (h : ∀ j ∈ s, M.Near l A (F j)) :
    M.Near l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).le_inf (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rel_eq_zero [l.NeBot] {X Y : M.toPP.Sub ι} (h : M.Near l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end Near
end PreLen

namespace Len
variable {R : Type} [CommRing R] (M : Len.{u} R) {ι : Type} [Fintype ι] {A B : M.toPP.Sub ι}

theorem le_of_forall_rel_le (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem le_of_near {α : Type} {l : Filter α} [l.NeBot] (h : M.toPreLen.Near l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.rel_eq_zero
end Len

end AbcFoundations
