import PCurvature.Hull.Use.Small
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Order.Filter.Germ.Basic

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] (ι : F →+* ℂ) (𝒰 : Ultrafilter ℕ) [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)]

theorem const_le_exp (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝒰, K ≤ exp (ε * N) :=
  top.1 ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).eventually_ge_atTop K)

def Below (c : ℕ → ℂ) (C : ℝ) : Prop := ∀ᶠ N : ℕ in 𝒰, ‖c N‖ ≤ exp (C * N)

namespace Below
variable {𝒰} {c d : ℕ → ℂ} {C D : ℝ}

omit top in
theorem mono (h : Below 𝒰 c C) (le : C ≤ D) : Below 𝒰 c D := Eventually.mono h fun _ h => h.trans (by gcongr)

omit top in
theorem mul (h : Below 𝒰 c C) (h' : Below 𝒰 d D) : Below 𝒰 (c * d) (C + D) := by
  filter_upwards [h, h'] with N h h'
  rw [Pi.mul_apply, norm_mul, add_mul, exp_add]; gcongr

theorem add (h : Below 𝒰 c C) (h' : Below 𝒰 d C) (lt : C < D) : Below 𝒰 (c + d) D := by
  filter_upwards [h, h', const_le_exp 𝒰 2 (sub_pos.2 lt)] with N h h' two
  calc _ ≤ 2 * exp (C * N) := (norm_add_le ..).trans (by linarith)
    _ ≤ exp ((D - C) * N) * exp (C * N) := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

end Below

def moderate : Subalgebra ℂ (ℕ → ℂ) where
  carrier := {c | ∃ C, Below 𝒰 c C}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  add_mem' := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨_, (h.mono (le_max_left C D)).add (h'.mono (le_max_right C D)) (lt_add_one _)⟩
  algebraMap_mem' z := ⟨1, const_le_exp 𝒰 ‖z‖ one_pos⟩

def tiny : Ideal (moderate 𝒰) where
  carrier := {c | ∀ C, Below 𝒰 c C}
  add_mem' h h' C := (h _).add (h' _) (sub_one_lt C)
  zero_mem' C := .of_forall fun N => by simp [exp_nonneg]
  smul_mem' := fun ⟨_, D, hc⟩ _ h C => (hc.mul (h (C - D))).mono (by simp)

variable {𝒰} in
theorem exists_le_norm {c : moderate 𝒰} (h : c ∉ tiny 𝒰) : ∃ C, ∀ᶠ N : ℕ in 𝒰, exp (C * N) < ‖c.1 N‖ := by
  obtain ⟨C, h⟩ := not_forall.1 h
  exact ⟨C, by simpa only [not_le] using 𝒰.eventually_not.2 h⟩

instance : (tiny 𝒰).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun I c le hc mem => ?_⟩
  · obtain ⟨N, h, hN⟩ := (Eventually.and (h (-1)) (top.1 (eventually_gt_atTop 0))).exists
    simp [hN.ne'] at h
  obtain ⟨C, h⟩ := exists_le_norm hc
  let d : moderate 𝒰 := ⟨c.1⁻¹, -C, h.mono fun N h => by simpa [exp_neg] using inv_anti₀ (exp_pos _) h.le⟩
  have : 1 - d * c ∈ tiny 𝒰 := fun D => h.mono fun N h => by simp [d, norm_pos_iff.1 ((exp_pos _).trans h), exp_nonneg]
  simpa using I.add_mem (le this) (I.mul_mem_left d mem)

def CN := moderate 𝒰 ⧸ tiny 𝒰

instance : Field (CN 𝒰) :=
  letI := Ideal.Quotient.field (tiny 𝒰)
  inferInstanceAs (Field (moderate 𝒰 ⧸ tiny 𝒰))

namespace CN
variable {𝒰}

def mk : moderate 𝒰 →+* CN 𝒰 := Ideal.Quotient.mk _

instance instAlgebraComplex : Algebra ℂ (CN 𝒰) := (mk.comp (algebraMap ℂ (moderate 𝒰))).toAlgebra

instance instCharZero : CharZero (CN 𝒰) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective

theorem mk_surjective : Function.Surjective (mk (𝒰 := 𝒰)) := Ideal.Quotient.mk_surjective

def out (x : CN 𝒰) : moderate 𝒰 := (mk_surjective x).choose

@[simp] theorem mk_out (x : CN 𝒰) : mk x.out = x := (mk_surjective x).choose_spec

theorem mk_eq_zero {c : moderate 𝒰} : mk c = 0 ↔ ∀ C, Below 𝒰 c C := Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq {c d : moderate 𝒰} : mk c = mk d ↔ ∀ C, Below 𝒰 (c - d) C := Ideal.Quotient.eq

theorem mk_congr {c d : moderate 𝒰} (h : ∀ᶠ N in 𝒰, c.1 N = d.1 N) : mk c = mk d :=
  mk_eq.2 fun _ => h.mono fun N h => by simp [h, exp_nonneg]

variable (𝒰) in
def tame : ValuationSubring (CN 𝒰) where
  toSubring := Subring.map mk
    { carrier := {c | ∀ ε > 0, Below 𝒰 c.1 ε}
      mul_mem' h h' ε hε := ((h _ (half_pos hε)).mul (h' _ (half_pos hε))).mono (by simp)
      one_mem' _ := const_le_exp 𝒰 ‖(1 : ℂ)‖
      add_mem' h h' _ hε := (h _ (half_pos hε)).add (h' _ (half_pos hε)) (half_lt_self hε)
      zero_mem' _ := const_le_exp 𝒰 ‖(0 : ℂ)‖
      neg_mem' h := by simpa [Below] using h }
  mem_or_inv_mem' x := by
    obtain ⟨c, rfl⟩ := mk_surjective x
    obtain h | h := 𝒰.em fun N => ‖c.1 N‖ ≤ 1
    · exact .inl ⟨c, fun ε hε => h.mono fun N h => h.trans (one_le_exp (by positivity)), rfl⟩
    have (ε) (hε : ε > 0) : Below 𝒰 c.1⁻¹ ε :=
      h.mono fun N h => le_trans (by simpa using inv_le_one_of_one_le₀ (not_le.1 h).le) (one_le_exp (by positivity))
    refine .inr ⟨⟨_, 1, this 1 one_pos⟩, this, eq_inv_of_mul_eq_one_left ?_⟩
    exact mk_congr (c := ⟨_, 1, this 1 one_pos⟩ * c) (d := 1) (h.mono fun N h => inv_mul_cancel₀ fun e => by simp [e] at h)

theorem mk_mem_tame {c : moderate 𝒰} : mk c ∈ tame 𝒰 ↔ ∀ ε > 0, Below 𝒰 c ε :=
  ⟨fun ⟨d, h, e⟩ ε hε => by simpa using (mk_eq.1 e.symm _).add (h _ (half_pos hε)) (half_lt_self hε), fun h => ⟨c, h, rfl⟩⟩

end CN

variable {𝒰} in
def toModerate : smallRing F top.1 →+* moderate 𝒰 :=
  ((ι.compLeft ℕ).comp (Subring.subtype _)).codRestrict _ fun a => ⟨1, Small.norm_le top.1 a.2 ι one_pos⟩

variable {𝒰} in
theorem mk_toModerate_eq {a b : smallRing F top.1} : CN.mk (toModerate ι a) = CN.mk (toModerate ι b) ↔ a.1 =ᶠ[𝒰] b.1 := by
  refine ⟨fun h => ?_, fun h => CN.mk_congr (h.mono fun N => congrArg ι)⟩
  filter_upwards [CN.mk_eq.1 h (-2), Small.le_norm top.1 (a - b).2 ι one_pos, top.1 (eventually_gt_atTop 0)] with N h h' (hN : 0 < N)
  by_contra ne
  have := exp_le_exp.1 ((h' (sub_ne_zero.2 ne)).trans ((congrArg _ (map_sub ι ..)).trans_le h))
  have : (0 : ℝ) < N := mod_cast hN
  linarith

def FN : Subfield (CN 𝒰) where
  toSubring := (CN.mk.comp (toModerate ι)).range
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    obtain h | h := 𝒰.em fun N => a.1 N = 0
    · exact ⟨0, show CN.mk (toModerate ι 0) = (CN.mk (toModerate ι a))⁻¹ by simp [(mk_toModerate_eq ι (b := 0)).2 h]⟩
    refine ⟨⟨_, Small.inv a.2⟩, eq_inv_of_mul_eq_one_left ?_⟩
    exact ((CN.mk.comp (toModerate ι)).map_mul ..).symm.trans
      (((mk_toModerate_eq ι (b := 1)).2 (h.mono fun N => inv_mul_cancel₀)).trans (by simp))

namespace FN
variable {ι 𝒰}

variable (ι) in
def mk : smallRing F top.1 →+* FN ι 𝒰 := (CN.mk.comp (toModerate ι)).rangeRestrict

def out (x : FN ι 𝒰) : ℕ → F := x.2.choose.1

theorem small_out (x : FN ι 𝒰) : Small 𝒰 (out x) := x.2.choose.2

@[simp] theorem mk_out (x : FN ι 𝒰) : mk ι ⟨out x, small_out x⟩ = x := Subtype.ext x.2.choose_spec

theorem out_mk (a : smallRing F top.1) : out (mk ι a) =ᶠ[𝒰] a.1 := (mk_toModerate_eq ι).1 (mk ι a).2.choose_spec

theorem mk_surjective : Function.Surjective (mk ι (𝒰 := 𝒰)) := fun x => ⟨_, mk_out x⟩

variable (ι 𝒰) in
def germ : FN ι 𝒰 →+* Germ (𝒰 : Filter ℕ) F where
  toFun x := out x
  map_one' := Germ.coe_eq.2 (by simpa using! out_mk (ι := ι) (𝒰 := 𝒰) 1)
  map_zero' := Germ.coe_eq.2 (by simpa using! out_mk (ι := ι) (𝒰 := 𝒰) 0)
  map_mul' x y := by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (mk_surjective x) (mk_surjective y)
    exact Germ.coe_eq.2 (((mk ι).map_mul a b ▸ out_mk (a * b)).trans ((out_mk a).mul (out_mk b)).symm)
  map_add' x y := by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (mk_surjective x) (mk_surjective y)
    exact Germ.coe_eq.2 (((mk ι).map_add a b ▸ out_mk (a + b)).trans ((out_mk a).add (out_mk b)).symm)

theorem mem_tame (x : FN ι 𝒰) : x.1 ∈ CN.tame 𝒰 := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact CN.mk_mem_tame.2 fun _ => Small.norm_le top.1 a.2 ι

end FN

end PCurvatureTheory.Hull
