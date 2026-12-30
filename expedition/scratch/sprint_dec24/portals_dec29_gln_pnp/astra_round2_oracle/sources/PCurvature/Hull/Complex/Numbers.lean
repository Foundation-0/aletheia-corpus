import PCurvature.Hull.Complex.Defs
import PCurvature.Hull.Boxes.Round
noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations Filter Topology GaussianVarieties Setting Ground RankTwoForms.Planes NumberField Real ComplexConjugate
open GaussianVarieties.Pascal (num)
open Maass.Adic (Scalars)
variable [Ground] {E α : Type} [Field E] [NumberField E] {s t r : ℝ} (e : E →+* Qbar)

section
variable {x y : τ → Qbar}
theorem val_scal (h : Adm x) : Scalars.val (scal x) = num matrices x := by
  have k : ∃ z : Scalars L, Scalars.val z = num matrices x := ⟨⟨_, Frame.on_scalar _ h⟩, rfl⟩
  simpa only [scal, k, ↓reduceDIte] using k.choose_spec

theorem scal_one : scal (fun _ => 1) = 1 := Scalars.val_injective (by rw [val_scal (.const 1), Pascal.num_one, map_one])

theorem scal_congr (h : Adm x) (k : ∀ᶠ i in τ.𝒰, x i = y i) : scal x = scal y :=
  Scalars.val_injective (by rw [val_scal h, val_scal (h.congr k), Pascal.num_congr h k])

theorem scal_add (h : Adm x) (k : Adm y) : scal (fun i => x i + y i) = scal x + scal y :=
  Scalars.val_injective (by rw [map_add, val_scal h, val_scal k, val_scal (h.add k), Pascal.num_add h k])

theorem scal_mul (h : Adm x) (k : Adm y) : scal (fun i => x i * y i) = scal x * scal y :=
  Scalars.val_injective (by rw [map_mul, val_scal h, val_scal k, val_scal (h.mul k), Pascal.num_mul h k])

theorem scal_zero : scal (fun _ => 0) = 0 := by simpa using scal_add (.const 0) (.const 0)

theorem scal_sub (h : Adm x) (k : Adm y) : scal (fun i => x i - y i) = scal x - scal y := eq_sub_of_add_eq (by simp [← scal_add (h.sub k) k])

theorem scal_sum (S : Finset α) {x : α → τ → Qbar} (h : ∀ l, Adm (x l)) : scal (fun i => ∑ l ∈ S, x l i) = ∑ l ∈ S, scal (x l) := by
  induction S using Finset.cons_induction with
  | empty => exact scal_zero
  | cons l S _ ih => simp only [Finset.sum_cons]; rw [scal_add (h l) (SumClosed.sum fun l _ => h l), ih]

theorem scal_ne_zero (h : Adm x) (k : ∀ᶠ i in τ.𝒰, x i ≠ 0) : scal x ≠ 0 := fun z => by
  have inj : Function.Injective (num matrices x) := Frame.injective_scalar _ h k
  rw [← val_scal h, z] at inj
  exact zero_ne_one (α := Scalars L) (Scalars.val_injective (by ext1; exact inj (by simp)))

theorem op_scal {ι κ : Type} [Finite ι] [Finite κ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] {Q : Width τ} (𝔉 : Frame matrices Q)
    (A : Space Q I ι) (B : Space Q J κ) (h : Adm x) {a} (k : Entries Adm a) : 𝔉.op A B (fun i => x i • a i) = scal x • 𝔉.op A B a := by
  ext u j
  rw [Acts.op_smul _ _ _ h k, show _ = num matrices x from 𝔉.scalar_eq _ h, ← val_scal h]
  simp [Maass.Reduction.ValuationRanks.Valuations.smul_def, Maass.Reduction.ValuationRanks.Valuations.diag_apply]
end

namespace Arch
def Deep (s : ℝ) (f : τ → ℝ) : Prop := ∀ c < s, ∀ᶠ i in τ.𝒰, f i ≤ exp (-c * τ.N i)

namespace Deep
variable {f g : τ → ℝ}
theorem mono (h : Deep s f) (l : t ≤ s) : Deep t f := fun c k => h c (k.trans_le l)

theorem of_le (h : Deep s f) (l : ∀ᶠ i in τ.𝒰, g i ≤ f i) : Deep s g := fun c k => (l.and (h c k)).mono fun _ h => h.1.trans h.2

theorem le (h : Deep s f) (l : ∀ i, g i ≤ f i) : Deep s g := h.of_le (.of_forall l)

protected theorem exp (l : t ≤ -s) : Deep s fun i => exp (t * τ.N i) := fun c k => .of_forall fun _ => by dsimp only; gcongr; linarith

theorem const (C : ℝ) : Deep 0 fun _ => C := fun _ l =>
  (tendsto_exp_atTop.comp ((Width.N τ).tendsto_cast.const_mul_atTop (neg_pos.2 l))).eventually_ge_atTop C

theorem mul (h : Deep s f) (k : Deep t g) (l : r ≤ s + t := by linarith) (p : ∀ i, 0 ≤ g i := by intro; positivity) : Deep r fun i => f i * g i := fun c _ => by
  filter_upwards [h (s - (r - c) / 2) (by linarith), k (t - (r - c) / 2) (by linarith)] with i h k
  have := p i
  grw [h, k, ← exp_add, ← add_mul]; gcongr exp (?_ * _); linarith

theorem add (h : Deep s f) (k : Deep s g) : Deep s fun i => f i + g i := fun c l => by
  obtain ⟨d, lo, hi⟩ := exists_between l
  exact ((const 2).mul (r := d) (.exp le_rfl) (zero_add d).ge).of_le (((h d hi).and (k d hi)).mono fun _ h => by linarith [h.1, h.2]) c lo

theorem sum (S : Finset α) {f : α → τ → ℝ} (h : ∀ l, Deep s (f l)) : Deep s fun i => ∑ l ∈ S, f l i := by
  induction S using Finset.cons_induction with
  | empty => exact fun _ _ => by simp [exp_nonneg]
  | cons l S _ ih => simpa only [Finset.sum_cons] using (h l).add ih

omit [NumberField E] in
theorem abs_sum {w : InfinitePlace E} (S : Finset α) {x : α → τ → E} (h : ∀ l, Deep s fun i => w (x l i)) : Deep s fun i => w (∑ l ∈ S, x l i) :=
  (sum S h).le fun _ => w.1.sum_le ..

omit [NumberField E] in
theorem of_sub {w : InfinitePlace E} {x y : τ → E} (h : Deep s fun i => w (x i - y i)) (k : Deep s fun i => w (y i)) : Deep s fun i => w (x i) :=
  (h.add k).le fun i => (congrArg w (sub_add_cancel (x i) (y i))).ge.trans (w.1.add_le ..)

theorem house {x : τ → E} (h : ∀ w : InfinitePlace E, Deep s fun i => w (x i)) : Deep s fun i => house (x i) := fun c l =>
  (eventually_all.2 (h · c l)).mono fun _ h => (canonicalEmbedding.norm_le_iff ..).2 fun φ => h (.mk φ)
end Deep

theorem deep_of_adm {S : τ → Set E} (h : ∀ x : τ → Qbar, (∀ᶠ i in τ.𝒰, x i ∈ e '' S i) → Adm x) :
    ∃ s, ∀ (w : InfinitePlace E) (x : τ → E), (∀ᶠ i in τ.𝒰, x i ∈ S i) → Deep s fun i => w (x i) :=
  have ⟨K, _, _, j, D, h⟩ := Adm.uniform h
  Exists.intro _ fun w x m => (Deep.exp (neg_neg |D none|).ge).of_le <| (h.and m).mono fun i h => by
    obtain ⟨y, k, l⟩ := h.1 ⟨_, h.2, rfl⟩
    let := e.toAlgebra
    have : Algebra.IsAlgebraic E Qbar := .tower_top (K := ℚ) E
    rw [← w.norm_embedding_eq, ← ComplexEmbedding.lift_algebraMap_apply Qbar, show algebraMap E Qbar _ = _ from k.symm]
    exact (norm_embedding_le_house y ((ComplexEmbedding.lift Qbar w.embedding).comp j)).trans <| (le_total _ 1).elim (·.trans (one_le_exp (by positivity))) fun h =>
      (le_self_pow₀ h (Module.finrank_pos (R := ℚ) (M := K)).ne').trans ((l none).trans (by grw [← le_abs_self]))

structure Whole (s : ℝ) (x : τ → E) : Prop where
  int (i) : IsIntegral ℤ (x i)
  deep (w : InfinitePlace E) : Deep (-s) fun i => w (x i)

theorem Whole.low {x : τ → E} (h : Whole s x) (c) (l : s < c) : ∀ᶠ i in τ.𝒰, IsIntegral ℤ (x i) ∧ house (x i) ≤ exp (c * τ.N i) := by
  simpa [h.int] using Deep.house h.deep _ (neg_lt_neg l)

theorem Whole.size {x : τ → E} (h : Whole s x) : matrices.Size (s • matrices.infty) fun i => e (x i) := .of_house e h.low

omit [Ground] in
theorem exists_round (φ : E →+* ℂ) : ∃ C > 0, ∀ z : ℂ, (ComplexEmbedding.IsReal φ → z.im = 0) →
    ∃ x : 𝓞 E, ‖φ x - z‖ ≤ C ∧ ∀ w ≠ InfinitePlace.mk φ, w x ≤ C := by
  classical
  by_cases real : ComplexEmbedding.IsReal φ
  · refine (Boxes.exists_round E).imp fun C => And.imp_right fun h z k => (h (Pi.single (.mk φ) z) fun w _ => ?_).imp fun x h =>
      ⟨by simpa [real] using h (.mk φ), fun w n => by simpa [n, w.norm_embedding_eq] using h w⟩
    simp [Pi.single_apply, apply_ite, k real]
  · simpa [real] using Boxes.exists_round_at real

theorem exists_approx (φ : E →+* ℂ) (R : ℝ) : ∃ f : τ → ℂ → E,
    (∀ i (z : ℂ), (ComplexEmbedding.IsReal φ → z.im = 0) → ‖φ (f i z) - z‖ ≤ exp (-R * τ.N i) ∧ ∀ w ≠ InfinitePlace.mk φ, w (f i z) ≤ exp (-R * τ.N i)) ∧
    ∀ {z : τ → ℂ} {s}, (Deep s fun i => ‖z i‖) → (∀ i, ComplexEmbedding.IsReal φ → (z i).im = 0) → Adm fun i => e (f i (z i)) := by
  obtain ⟨C, pos, h⟩ := exists_round φ
  choose! f near far using h
  obtain ⟨D, big⟩ := exists_nat_ge ((C + 1) * exp R)
  have p : 0 < D := mod_cast (lt_of_lt_of_le (by positivity) big : (0 : ℝ) < D)
  have le (i) : C / D ^ τ.N i ≤ exp (-R * τ.N i) := by
    grw [← big, mul_pow, ← le_self_pow₀ (a := C + 1) (by linarith) (τ.N_pos i).ne', ← div_div, div_le_one_of_le₀ (a := C) (by simp) (by positivity)]
    simp [← exp_nat_mul, exp_neg, mul_comm]
  have key (i) (z : ℂ) (k : ComplexEmbedding.IsReal φ → z.im = 0) : ‖φ (f ((D ^ τ.N i : ℕ) * z) / D ^ τ.N i) - z‖ ≤ exp (-R * τ.N i) ∧
      ∀ w ≠ InfinitePlace.mk φ, w (f ((D ^ τ.N i : ℕ) * z) / D ^ τ.N i) ≤ exp (-R * τ.N i) := by
    replace k (h : ComplexEmbedding.IsReal φ) : ((D ^ τ.N i : ℕ) * z).im = 0 := by rw [Complex.mul_im, Complex.natCast_im, k h]; simp
    refine ⟨?_, fun w n => ?_⟩
    · grw [← le, ← near _ k, map_div₀, div_sub' (by simp [p.ne'])]; simp
    · grw [← le, ← far _ k w n]; simp [← w.norm_embedding_eq]
  refine ⟨_, key, fun {z s} h k => ?_⟩
  have deep (w : InfinitePlace E) : Deep (min s R) fun i => w (f ((D ^ τ.N i : ℕ) * z i) / D ^ τ.N i) := by
    refine ((h.mono inf_le_left).add (.exp (t := -R) (by simp))).le fun i => ?_
    obtain rfl | n := eq_or_ne w (.mk φ)
    · grw [← (key i _ (k i)).1]; exact norm_le_insert' (φ _) _
    · grw [(key i _ (k i)).2 w n]; simp
  have : Whole (log D - min s R) fun i => (f ((D ^ τ.N i : ℕ) * z i) : E) := ⟨fun _ => RingOfIntegers.isIntegral_coe _, fun w =>
    ((deep w).mul (.exp (neg_neg (log D)).ge)).le fun i => by simp [exp_mul, exp_log, p, p.ne', ← w.norm_embedding_eq]⟩
  simpa [div_eq_mul_inv] using (this.size e).adm.mul (.pow (D : Qbar)⁻¹ (n := τ.N) ⟨1, by simp⟩)
end Arch

theorem exists_rounding {φ : E →+* ℂ} (h : ¬ComplexEmbedding.IsReal φ) (R : ℝ) : ∃ f : τ → ℂ → E,
    (∀ᶠ i in τ.𝒰, ∀ z, ‖φ (f i z) - z‖ ≤ exp (-R * τ.N i)) ∧
    ∀ (z : τ → ℂ) (C : ℝ), (∀ᶠ i in τ.𝒰, ‖z i‖ ≤ exp (C * τ.N i)) → Adm fun i => e (f i (z i)) :=
  (Arch.exists_approx e φ R).imp fun _ k => ⟨.of_forall fun i z => (k.1 i z (by simp [h])).1, fun _ C l => k.2 ((Arch.Deep.exp (neg_neg C).ge).of_le l) (by simp [h])⟩
end PCurvatureTheory.Hull
