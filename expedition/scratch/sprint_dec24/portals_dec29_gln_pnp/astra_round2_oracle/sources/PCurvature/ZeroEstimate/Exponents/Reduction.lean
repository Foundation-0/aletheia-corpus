import PCurvature.ZeroEstimate.Order.Integrality
import PCurvature.ZeroEstimate.Order.Main
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Filter IsLocalRing
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [NumberField F] {O : ValuationSubring F} {p : ℕ}

variable (F) in
def large : Filter (ValuationSubring F) := comap (fun O => ringChar (ResidueField O)) atTop

theorem large_iff {P : ℕ → ValuationSubring F → Prop} : (∀ᶠ O : ValuationSubring F in large F, P (ringChar (ResidueField O)) O) ↔
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring F, CharP (ResidueField O) p → P p O := by
  rw [large, eventually_comap]
  refine eventually_congr ((eventually_ne_atTop 0).mono fun p hp => ⟨fun h _ O c => ?_, ?_⟩)
  · simpa only [ringChar.eq_iff.2 c] using h O (ringChar.eq_iff.2 c)
  · rintro h O rfl
    exact h ((CharP.char_is_prime_or_zero (ResidueField O) _).resolve_right hp) O inferInstance

theorem large_lt (n : ℕ) : ∀ᶠ O : ValuationSubring F in large F, n < ringChar (ResidueField O) :=
  (eventually_gt_atTop n).comap _

theorem large_prime : ∀ᶠ O : ValuationSubring F in large F, (ringChar (ResidueField O)).Prime :=
  (large_iff (P := fun p _ => p.Prime)).2 (.of_forall fun _ h _ _ => h)

theorem large_coeff (f : F[X]) : ∀ᶠ O in large F, ∀ n, f.coeff n ∈ O :=
  (large_iff (P := fun _ O => ∀ n, f.coeff n ∈ O)).2 ((Large.eventually_mem f).mono fun _ h _ => h)

theorem large_mem (x : F) : ∀ᶠ O in large F, x ∈ O := (large_coeff (C x)).mono fun _ h => by simpa using h 0

@[simp] theorem red_coe (x : O) : red O x = residue O x := dite_eq_left x.2

@[simp] theorem red_zero : red O 0 = 0 := (red_coe 0).trans (map_zero _)

@[simp] theorem red_one : red O 1 = 1 := (red_coe 1).trans (map_one _)

theorem red_add {x y : F} (hx : x ∈ O) (hy : y ∈ O) : red O (x + y) = red O x + red O y := by
  simp only [red, dite_eq_left hx, dite_eq_left hy, dite_eq_left (add_mem hx hy)]; rfl

theorem red_mul {x y : F} (hx : x ∈ O) (hy : y ∈ O) : red O (x * y) = red O x * red O y := by
  simp only [red, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_mem hx hy)]; rfl

theorem large_ne_zero {x : F} (h : x ≠ 0) : ∀ᶠ O in large F, red O x ≠ 0 := by
  filter_upwards [large_mem x, large_mem x⁻¹] with O a b c
  simpa [h, c] using red_mul a b

theorem large_independent {α β : Type} [Finite α] {v : α → β → F} (h : LinearIndependent F v) :
    ∀ᶠ O : ValuationSubring F in large F, LinearIndependent (ResidueField O) fun a b => red O (v a b) := by
  classical
  simp only [← span_flip_eq_top_iff_linearIndependent] at h ⊢
  have key (x : α → F) (hx : x ∈ Submodule.span F (.range (flip v))) : ∀ᶠ O : ValuationSubring F in large F,
      red O ∘ x ∈ Submodule.span (ResidueField O) (.range (flip fun a b => red O (v a b))) := by
    have mem (x : α → F) := eventually_all.2 fun a => large_mem (x a)
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact .of_forall fun O => Submodule.subset_span ⟨b, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy, mem x, mem y] with O hx hy a b
      convert add_mem hx hy
      exact funext fun i => red_add (a i) (b i)
    | smul c x _ hx =>
      filter_upwards [hx, large_mem c, mem x] with O hx a b
      convert Submodule.smul_mem _ (red O c) hx
      exact funext fun i => red_mul a (b i)
  filter_upwards [eventually_all.2 fun a => key (Pi.single a 1) (h ▸ trivial)] with O h
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ α)).2 fun a => ?_
  convert h a
  ext b
  simp [Pi.single_apply, apply_ite (red O)]

def redP (O : ValuationSubring F) (f : F[X]) : (ResidueField O)[X] := ∑ n ∈ f.support, monomial n (red O (f.coeff n))

@[simp] theorem coeff_redP (O : ValuationSubring F) (f : F[X]) (n : ℕ) : (redP O f).coeff n = red O (f.coeff n) := by
  simp +contextual [redP, coeff_monomial]

@[simp] theorem redP_map (f : O[X]) : redP O (f.map O.subtype) = f.map (residue O) := by ext; simp

theorem natDegree_redP (f : F[X]) : (redP O f).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n h => by simp [coeff_eq_zero_of_natDegree_lt h]

theorem exists_lift {f : F[X]} (h : ∀ n, f.coeff n ∈ O) : ∃ g : O[X], f = g.map O.subtype :=
  ((mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun j => ⟨⟨_, h j⟩, rfl⟩)).imp fun _ => .symm

theorem exists_choose (O : ValuationSubring F) [CharP (ResidueField O) p] (hp : p.Prime) {N : ℕ} (hN : ¬ p ∣ N) (c : ℤ) :
    ∃ n : ℕ, (p : ℤ) ^ 2 ∣ N * n - c ∧
      ∀ i ≤ p, ∃ β : O, (descPochhammer F i).eval (c / N : F) / i.factorial = β ∧ residue O β = n.choose i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, k, hk⟩ : ∃ n : ℕ, (p : ℤ) ^ 2 ∣ N * n - c := by
    refine ⟨((N : ZMod (p ^ 2))⁻¹ * c).val, ?_⟩
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [← mul_assoc, ZMod.coe_mul_inv_eq_one N ((hp.coprime_iff_not_dvd.2 hN).symm.pow_right 2)]
  refine ⟨n, ⟨k, hk⟩, fun i hi => ?_⟩
  have N0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨y, hy⟩ : ∃ y : O, (c / N : F) = O.subtype (n + p ^ 2 * y) := by
    refine ⟨-k * ⟨_, Large.inv_mem O hN⟩, ?_⟩
    have := congr(($hk : F))
    simp at this ⊢
    field_simp
    linear_combination -this
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub (n + p ^ 2 * y) n (descPochhammer O i)
  obtain ⟨u, hu⟩ : ∃ u : O, (p : F) = i.factorial * u := by
    obtain ⟨m, hm, e⟩ := Large.factorial_eq hp (i := i) (by nlinarith [hp.two_le])
    have m0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hm)
    refine ⟨⟨_, Large.inv_mem O hm⟩ * p ^ (1 - i / p), ?_⟩
    simp [e, mul_assoc, m0, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_of_le_mul (by omega) : i / p ≤ 1)]
  refine ⟨n.choose i + p * u * y * z, ?_, by simp⟩
  rw [hy, ← descPochhammer_map O.subtype, eval_map_apply, sub_eq_iff_eq_add.1 hz, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, div_eq_iff (by simp [Nat.factorial_ne_zero])]
  simp
  linear_combination p * y * z * hu

end PCurvatureTheory.Zero.Expo
