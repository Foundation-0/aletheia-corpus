import PCurvature.Hull.Complex.Numbers
import PCurvature.Hull.Complex.Liouville
noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField Arch
open Arakelov.Places (Over powers numbers spot)
open GaussianVarieties.Pascal (num)
open Maass.Reduction.ValuationRanks.Valuations hiding spot numbers
open Maass.Adic (Scalars)
variable [Ground] {ι κ E : Type} [Finite ι] [Finite κ] [Field E] [NumberField E] {v : L.Place} {s t r : ℝ} {e : E →+* Qbar} {w : InfinitePlace E} {x η : τ → E}
  {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] {Q : Width τ}

namespace Arch
variable (o : Over none v) (𝔉 : Frame matrices Q) (A : Space Q I ι) (B : Space Q J κ) {a : ∀ i, Matrix (J i) (I i) E}

theorem sizeAt (adm : Adm fun i => e (x i)) (h : ∀ w : InfinitePlace E, Deep s fun i => w (x i)) : matrices.SizeAt (spot none) (-s • spot none) fun i => e (x i) := by
  have pos : (0 : ℝ) < Module.finrank ℚ E := mod_cast Module.finrank_pos
  refine (Maass.AllFields.SizeOn.of_abs e adm (.single none (-s * Module.finrank ℚ E)) ?_).mono (le_of_eq ?_)
  · rintro (_ | p) ⟨z, m, n⟩ c l
    · refine (Deep.house h (-(c / Module.finrank ℚ E)) (neg_lt.1 ((lt_div_iff₀ pos).2 (by simpa using l)))).mono fun i h => ?_
      refine (pow_le_pow_left₀ (house_nonneg _) h _).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    · rw [spot, Option.elim, matrices.infty_eq e] at m
      exact (m (mul_eq_zero_of_right _ (Maass.AllFields.eq_zero_of_inf ((matrices.wide e).div_inf (by simp)) n))).elim
  · rw [spot, Option.elim, matrices.infty_eq e, smul_smul]; exact Finsupp.linearCombination_single ..

def DeepAt (w : InfinitePlace E) (s : ℝ) (a : ∀ i, Matrix (J i) (I i) E) : Prop := ∀ x : τ → E, (∀ᶠ i in τ.𝒰, ∃ p q, a i p q = x i) → Deep s fun i => w (x i)

omit [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [NumberField E] [Field E] in
theorem exists_entries {β : Type} {f : τ → E → β} {y : τ → β} (h : ∀ᶠ i in τ.𝒰, ∃ p q, f i (a i p q) = y i) :
    ∃ x : τ → E, (∀ᶠ i in τ.𝒰, ∃ p q, a i p q = x i) ∧ ∀ᶠ i in τ.𝒰, f i (x i) = y i :=
  (Eventually.choice (r := fun i x => (∃ p q, a i p q = x) ∧ f i x = y i) (h.mono fun _ ⟨p, q, e⟩ => ⟨_, ⟨p, q, rfl⟩, e⟩)).imp fun _ => eventually_and.1

omit [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [NumberField E] in
theorem DeepAt.smul (h : DeepAt w s a) (k : Deep t fun i => w (x i)) (l : r ≤ t + s := by linarith) : DeepAt w r fun i => x i • a i := fun _ m =>
  have ⟨y, m, eq⟩ := exists_entries (a := a) (f := (x · * ·)) m
  (k.mul (h y m)).of_le (eq.mono fun _ eq => by simp [← eq])

theorem r_op (adm : Entries Adm fun i => (a i).map e) (h : ∀ w, DeepAt w s a) : (powers o).r s (𝔉.op A B fun i => (a i).map e) ≤ 0 := by
  obtain ⟨x, size, eq⟩ := (Arakelov.Places.exists_numbers none).choose_spec s
  obtain ⟨D, le, size', -⟩ := Entries.exists_size (W := matrices) (Z := Function.support (spot none).1) (a := fun i => x i • (a i).map e) (D := 0) fun _ m =>
    have ⟨y, m, eq⟩ := exists_entries (a := a) (f := (x · * e ·)) m
    ((size.mul (sizeAt (adm (m.mono fun _ ⟨p, q, k⟩ => ⟨p, q, congrArg e k⟩)) (h · y m))).congr eq).mono (le_of_eq (by module))
  have value := Arch.pol_le (𝔉.mor A B size') (o.avoids le)
  rw [op_scal _ _ _ size.adm adm, Scalars.val_injective ((val_scal size.adm).trans eq.symm)] at value
  exact value

theorem r_num (adm : Adm fun i => e (x i)) (h : ∀ w : InfinitePlace E, Deep s fun i => w (x i)) : (powers o).r s (Scalars.val (scal fun i => e (x i))) ≤ 0 :=
  val_scal adm ▸ Arakelov.Places.r_num o (sizeAt adm h) fun _ _ => le_rfl

theorem r_sum {α : Type} (S : Finset α) {a : α → L.Map ι κ} (h : ∀ l, (powers o).r s (a l) ≤ 0) : (powers o).r s (∑ l ∈ S, a l) ≤ 0 :=
  (Finset.le_sum_of_subadditive _ (by simp) ((powers o).r_add s) ..).trans (Finset.sum_nonpos fun l _ => h l)

theorem r_smul {z : Scalars L} (h : (powers o).r t (Scalars.val z) ≤ 0) (a : L.Map ι κ) (l : r ≤ t + s) : (powers o).r r (z • a) ≤ (powers o).r s a := by
  grw [(powers o).r_mono _ l, smul_def, Powers.r_comp, (powers o).r_diag h, zero_add]

variable (e w η) in
structure Singles : Prop where
  adm : Adm fun i => e (η i)
  near : Deep 2 fun i => w (η i - 1)
  far : ∀ w' ≠ w, Deep 2 fun i => w' (η i)

variable (e w) in
theorem exists_singles : ∃ η, Singles e w η := by
  obtain ⟨f, h, adm⟩ := exists_approx e w.embedding 2
  exact ⟨(f · 1), adm (.const _) (by simp), (Deep.exp le_rfl).le fun i => by simpa [← w.norm_embedding_eq] using (h i 1 (by simp)).1,
    fun _ n => (Deep.exp le_rfl).le fun i => (h i 1 (by simp)).2 _ (by simpa)⟩

namespace Singles
variable (h : Singles e w η)
include h

omit [NumberField E] in
theorem deep : Deep 0 fun i => w (η i) := (h.near.mono zero_le_two).of_sub (.const _)

theorem r_sub (pos : 0 < (powers o).r 1 (Scalars.val (scal fun i => e (η i)))) : (powers o).r 1 (Scalars.val ((scal fun i => e (η i)) - 1)) ≤ 0 := by
  have adm := h.adm.sub (.const 1)
  have k := r_num o (e := e) (x := fun i => η i * (η i - 1)) (s := 1 + 1) (by simpa using h.adm.mul adm) fun w' => by
    simp only [map_mul]
    obtain rfl | n := eq_or_ne w' w
    · exact h.deep.mul h.near
    · exact (h.far _ n).mul (t := 0) (.of_sub (y := η) (by simpa using .const _) ((h.far _ n).mono zero_le_two))
  simp only [map_mul, map_sub, map_one] at k
  rw [scal_mul h.adm adm, scal_sub h.adm (.const 1), scal_one, map_mul] at k
  exact nonpos_of_mul_nonpos_left (((powers o).le_r_tens (indep_scalar ..) 1 1).trans (by rwa [diag_unit])) pos

theorem op (test : (powers o).r 1 (Scalars.val ((scal fun i => e (η i)) - 1)) ≤ 0) (adm : Entries Adm fun i => (a i).map e) (deep : DeepAt w s a) :
    (powers o).r s (𝔉.op A B fun i => (a i).map e) ≤ 0 := by
  obtain ⟨n, all⟩ : ∃ n : ℕ, ∀ w, DeepAt w (s - n) a := by
    obtain ⟨t, k⟩ := deep_of_adm e (S := fun i => {x | ∃ p q, a i p q = x}) fun x m => adm (m.mono fun _ ⟨_, ⟨p, q, k⟩, l⟩ => ⟨p, q, (congrArg e k).trans l⟩)
    exact ⟨⌈s - t⌉₊, fun w x m => (k w x m).mono (by linarith [Nat.le_ceil (s - t)])⟩
  induction n generalizing a s with
  | zero => exact r_op o 𝔉 A B adm (by simpa using all)
  | succ n ih =>
    push_cast at all
    have eq (i) : (η i • a i).map e = e (η i) • (a i).map e := by ext; simp
    have k := ih (a := fun i => η i • a i) (s := s) (by simpa only [eq] using adm.smul h.adm) (deep.smul h.deep) fun w' => by
      obtain rfl | ne := eq_or_ne w' w
      exacts [deep.smul h.deep (by simp), (all w').smul (h.far _ ne)]
    simp only [eq] at k; rw [op_scal _ _ _ h.adm adm] at k
    have l := (r_smul o test _ (add_sub_cancel 1 s).ge).trans (ih adm (fun x m => (deep x m).mono (by simp)) fun w x m => (all w x m).mono (by linarith))
    rw [← Powers.r_neg] at l
    simpa [sub_smul] using ((powers o).r_add ..).trans (add_nonpos k l)

theorem above_iff : Above e w v ↔ Over none v ∧ 0 < rkBelow v 1 (Scalars.val (scal fun i => e (η i))) := by
  refine ⟨fun ⟨o, k⟩ => ⟨o, ?_⟩, fun ⟨o, pos⟩ => ⟨o, fun {x s} adm deep => ?_⟩⟩
  · have adm := (Adm.const 1).sub h.adm
    replace k := k (x := fun i => 1 - η i) (by simpa) ((h.near.mono one_le_two).le fun _ => (w.1.map_sub ..).le)
    simp only [map_sub, map_one] at k; rw [← val_scal adm, scal_sub (.const 1) h.adm, scal_one, rkBelow_eq o] at k
    exact one_pos.trans_le (by simpa [(powers o).r_one, rkBelow_eq o] using ((powers o).r_add 1 _ (Scalars.val (scal fun i => e (η i)))).trans (add_le_of_nonpos_left k))
  have eq (i) : (x i • 1 : Matrix (Fin (Width.N τ i)) (Fin (Width.N τ i)) E).map e = e (x i) • 1 := by ext; simp [Matrix.one_apply, apply_ite e]
  have k := h.op o (Pascal.anyFrame matrices (.N τ)) (.block _) (.block _) (a := fun i => x i • 1) (s := s) (h.r_sub o pos) (by simpa only [eq] using Pascal.entries_smul adm)
    (.smul (s := 0) (fun y m => (Deep.const 1).of_le (m.mono fun _ ⟨p, q, k⟩ => by rw [← k, Matrix.one_apply]; split <;> simp)) deep (by simp))
  simp only [eq] at k; rwa [Acts.op_block] at k
end Singles
end Arch

variable (e) in
theorem existsUnique_above (o : Over none v) : ∃! w, Above e w v := by
  classical
  choose η h using exists_singles e
  refine existsUnique_of_exists_of_unique ?_ fun w w' a a' => by_contra fun n => ((h w).above_iff.1 a).2.not_ge ?_; swap
  · exact val_scal (h w).adm ▸ a'.num (h w).adm (((h w).far _ (Ne.symm n)).mono one_le_two)
  by_contra! no
  have adm : Adm fun i => ∑ w, e (η w i) := SumClosed.sum fun w _ => (h w).adm
  have k := r_num o (e := e) (x := fun i => 1 - ∑ w, η w i) (s := 1) (by simpa using (Adm.const 1).sub adm) fun w' => by
    refine .mono (.le (.abs_sum (w := w') .univ (x := fun w i => η w i - if w = w' then 1 else 0) fun w => ?_) fun i => (w'.1.map_sub ..).trans_le (by simp; rfl)) one_le_two
    split_ifs with n; exacts [n ▸ (h w).near, by simpa using (h w).far _ (Ne.symm n)]
  simp only [map_sub, map_one, map_sum] at k
  rw [scal_sub (.const 1) adm, scal_one, scal_sum _ fun w => (h w).adm] at k
  have := ((powers o).r_add ..).trans (add_nonpos k (r_sum o .univ fun w => not_lt.1 fun p => no w ((h w).above_iff.2 ⟨o, p⟩)))
  norm_num [(powers o).r_one] at this

variable (e w) in
theorem isOpen_above : IsOpen {v | Above e w v} := by
  obtain ⟨η, h⟩ := exists_singles e w
  simp only [h.above_iff]
  exact (Arakelov.Places.isOpen_over none).inter (isOpen_lt continuous_const (continuous_rkBelow ..))

namespace Above
variable (h : Above e w v)
include h

omit [NumberField E] in
theorem comap {E' : Type} [Field E'] (f : E' →+* E) : Above (e.comp f) (w.comap f) v := ⟨h.1, fun a l => h.num a l⟩

omit [NumberField E] in
theorem smul (adm : Adm fun i => e (x i)) (l : ∀ c < t, ∀ᶠ i in τ.𝒰, w (x i) ≤ Real.exp (-c * τ.N i))
    (a : L.Map ι κ) (k : r ≤ t + s) : rkBelow v r ((scal fun i => e (x i)) • a) ≤ rkBelow v s a := r_smul h.1 (val_scal adm ▸ h.num adm l) a k

theorem op (𝔉 : Frame matrices Q) (A : Space Q I ι) (B : Space Q J κ) {a : ∀ i, Matrix (J i) (I i) E} (adm : Entries Adm fun i => (a i).map e)
    (l : ∀ c < s, ∀ᶠ i in τ.𝒰, ∀ p q, w (a i p q) ≤ Real.exp (-c * τ.N i)) : rkBelow v s (𝔉.op A B fun i => (a i).map e) ≤ 0 :=
  have ⟨_, k⟩ := exists_singles e w
  k.op h.1 𝔉 A B (k.r_sub h.1 (k.above_iff.1 h).2) adm fun _ m c lt => (m.and (l c lt)).mono fun _ ⟨⟨p, q, k⟩, l⟩ => (congrArg w k).ge.trans (l p q)

theorem act (𝔉 : Frame matrices Q) {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) E} (adm : Entries Adm fun i => (a i).map e)
    (l : ∀ c < s, ∀ᶠ i in τ.𝒰, ∀ p q, w (a i p q) ≤ Real.exp (-c * τ.N i)) : rkBelow v s (𝔉.act fun i => (a i).map e) ≤ 0 := by
  simpa only [Acts.op_block] using h.op 𝔉 (.block Q) (.block Q) adm l
end Above
end PCurvatureTheory.Hull
