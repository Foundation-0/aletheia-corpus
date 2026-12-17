/- Reading edition
Defines arctan-rescaled coordinates parametrizing real and imaginary parts of symmetric
period matrices through a Gram form, proving these coordinate functions form smooth chains
of bounded degree with explicit derivative estimates.
-/

import Mathlib
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans
import P.AdditionalResults.G.GramPivotApproximation

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Finset PfaffianCounting PfaffianCounting.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (hasGraphSizeBound ι)} {α D : ℕ}

theorem prepend_map {κ : Type} (hL : IsPfaffianChain α L) {F : κ → hasGraphSizeBound ι} (hF : ∀ a, Condition (F a) ∧ ∀ j, partialDeriv j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : IsPfaffianChain α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => sub2 (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem fderiv_comp_real_function_apply {u : hasGraphSizeBound ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem contDiff_of_mem_pow_span (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : hasGraphSizeBound ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem chain_append_comp_of_hasDerivAt {κ : Type} (hL : IsPfaffianChain α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → hasGraphSizeBound ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : IsPfaffianChain (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (function_span_algebra.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have hContDiff : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (contDiff_of_mem_pow_span hL.2 (hu a)).contDiffAt
  refine ⟨prepend_map (c.2.1 _ (by omega)) (fun a => ⟨fun k => (hContDiff a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := bounded_partials c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => fderiv_comp_real_function_apply (Condition.d n.1 x) (hh a x).1 _)
      (mul_mem_pow_add3 (hq a) (sub2 (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact hContDiff a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem mem_W_pow_one_of_mem {f : hasGraphSizeBound ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (mem_span_of_mem_list h)
omit [Fintype ι] [DecidableEq ι] in
theorem mem_append_map_univ {κ : Type} [Fintype κ] (F : κ → hasGraphSizeBound ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem neg_sq_mem_pow_two {f : hasGraphSizeBound ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (mul_mem_pow_add3 (D := 1) (D' := 1) (mem_W_pow_one_of_mem List.mem_cons_self) (mem_W_pow_one_of_mem List.mem_cons_self))
end

theorem hasDerivAt_inv_and_analytic {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def exceptionRateNNReal (s : ℝ) : ℝ := 2 / π * arctan s

theorem abs_scaledArctan_lt_one (s : ℝ) : |exceptionRateNNReal s| < 1 := by
  rw [exceptionRateNNReal, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem scaledArctan_tan {u : ℝ} (h : |u| < 1) : exceptionRateNNReal (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [exceptionRateNNReal, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem scaledArctan_injective {s t : ℝ} (h : exceptionRateNNReal s = exceptionRateNNReal t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev IsSplitGadget (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev KernelTestBounds (g : ℕ) := IsSplitGadget g ⊕ IsSplitGadget g
variable {g : ℕ}

def leftParameter (p : IsSplitGadget g) : hasGraphSizeBound (KernelTestBounds g) := fun t => exceptionRateNNReal (t (.inl p))
def nu2 (i j : Fin g) : hasGraphSizeBound (KernelTestBounds g) :=
  if h : i < j then fun t => exceptionRateNNReal (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def diagonalFactor (l : ℕ) : hasGraphSizeBound (KernelTestBounds g) :=
  if h : l < g then fun t => 2 + 2 * exceptionRateNNReal (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def hIdem4 (k : ℕ) : hasGraphSizeBound (KernelTestBounds g) := ∏ l ∈ range k, diagonalFactor l
def inverseDiagonal (k : Fin g) : hasGraphSizeBound (KernelTestBounds g) := fun t => (hIdem4 (k + 1) t)⁻¹
def gramEntry (i j : Fin g) : hasGraphSizeBound (KernelTestBounds g) := fun t => weightedGramEntry (fun a b => nu2 a b t) (fun k => inverseDiagonal k t) i j
def coefficientNorm2 (g : ℕ) : List (hasGraphSizeBound (KernelTestBounds g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def GramDeterminantBounds (g : ℕ) : List (hasGraphSizeBound (KernelTestBounds g)) := (univ.toList.map fun l t => arctan (t l)) ++ coefficientNorm2 g
def hCoordBounds (g : ℕ) : List (hasGraphSizeBound (KernelTestBounds g)) := univ.toList.map inverseDiagonal ++ GramDeterminantBounds g
def LocalUniformization (g : ℕ) : List (hasGraphSizeBound (KernelTestBounds g)) := (univ.toList.map fun (p : IsSplitGadget g) t => exp (-(2 * π) * gramEntry p.1.1 p.1.2 t)) ++ hCoordBounds g

theorem cumProd_succ (k : ℕ) (t : KernelTestBounds g → ℝ) : hIdem4 (k + 1) t = hIdem4 k t * diagonalFactor k t := congrFun (prod_range_succ _ k) t

theorem diagFactor_pos_le_four (l : ℕ) (t : KernelTestBounds g → ℝ) : 0 < diagonalFactor l t ∧ diagonalFactor l t ≤ 4 := by
  unfold diagonalFactor
  split_ifs with h
  · have := abs_lt.1 (abs_scaledArctan_lt_one (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem cumProd_pos (k : ℕ) (t : KernelTestBounds g → ℝ) : 0 < hIdem4 k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [cumProd_succ]; exact mul_pos ih (diagFactor_pos_le_four k t).1

theorem cumProd_le_pow_four_mul {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : KernelTestBounds g → ℝ) : hIdem4 n t ≤ 4 ^ g * hIdem4 k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (cumProd_pos k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (cumProd_pos k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [cumProd_succ, pow_succ, mul_right_comm]
    exact mul_le_mul ih (diagFactor_pos_le_four _ t).2 (diagFactor_pos_le_four _ t).1.le (mul_pos (by positivity) (cumProd_pos k t)).le

theorem inverse_diagonal_bounds (t : KernelTestBounds g → ℝ) : DiagonalBounds (4 ^ g) fun k => inverseDiagonal k t :=
  ⟨fun _ => inv_pos.2 (cumProd_pos _ t), fun i => (le_mul_inv_iff₀ (cumProd_pos _ t)).2
    ((one_mul _).trans_le ((cumProd_le_pow_four_mul (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (cumProd_pos _ t)).2 ((inv_mul_le_iff₀ (cumProd_pos _ t)).2
        ((cumProd_le_pow_four_mul (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem nu_eq_zero_of_lt {i j : Fin g} (h : j < i) : nu2 i j = fun _ => 0 := by rw [nu2, dif_neg h.not_gt, if_neg h.ne']

theorem wittVariables (t : KernelTestBounds g → ℝ) : UnitTriangular fun a b => nu2 a b t :=
  ⟨fun i => by simp [nu2], fun _ _ h => by simp only [nu_eq_zero_of_lt h], fun i j => by
    unfold nu2
    split_ifs
    exacts [(abs_scaledArctan_lt_one _).le, by simp, by simp]⟩

theorem scaled_arctan_mem_W_pow_one (l : KernelTestBounds g) : (fun t => exceptionRateNNReal (t l)) ∈ W (GramDeterminantBounds g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (mem_W_pow_one_of_mem (mem_append_map_univ (fun l (t : KernelTestBounds g → ℝ) => arctan (t l)) l))

theorem nu_mem_W_pow_one (i j : Fin g) : nu2 i j ∈ W (GramDeterminantBounds g) ^ 1 := by
  unfold nu2
  by_cases h : i < j
  · rw [dif_pos h]; exact scaled_arctan_mem_W_pow_one _
  · rw [dif_neg h]; exact const_mem_pow _

theorem exp_two_pi_mem (k : ℕ) : hIdem4 k ∈ W (GramDeterminantBounds g) ^ k := by
  induction k with
  | zero => exact const_mem_pow 1
  | succ k ih =>
    rw [hIdem4, prod_range_succ]
    refine mul_mem_pow_add3 ih ?_
    unfold diagonalFactor
    split_ifs
    exacts [add_mem (const_mem_pow 2) (Submodule.smul_mem _ (2 : ℝ) (scaled_arctan_mem_W_pow_one _)), const_mem_pow 1]

theorem imag_entry_eq_sum (i j : Fin g) : gramEntry i j = ∑ k, inverseDiagonal k * nu2 k i * nu2 k j := funext fun t => by simp [gramEntry, weightedGramEntry]

theorem mem_pow_three (i j : Fin g) : gramEntry i j ∈ W (hCoordBounds g) ^ 3 := by
  have h : ∀ a b, nu2 a b ∈ W (hCoordBounds g) ^ 1 := fun a b => sub2 (List.subset_append_right _ (GramDeterminantBounds g)) (nu_mem_W_pow_one a b)
  have h' : ∀ k, inverseDiagonal k ∈ W (hCoordBounds g) ^ 1 := fun k => mem_W_pow_one_of_mem (mem_append_map_univ inverseDiagonal k)
  rw [imag_entry_eq_sum]
  exact sum_mem fun k _ => A.mul_mem_pow_add3 (A.mul_mem_pow_add3 (h' k) (h k i)) (h k j)

theorem chartFunctions_chain_and_analytic (g : ℕ) : IsPfaffianChain (g + 14) (LocalUniformization g) ∧ ∀ f ∈ LocalUniformization g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (hasGraphSizeBound (KernelTestBounds g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (coord_mem_span2 l)
  have c1 := chain_append_comp_of_hasDerivAt (L := []) (α := 0) (D := 2) (u := fun l (t : KernelTestBounds g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (const_mem_pow 1) (A.mul_mem_pow_add3 (co _ l) (co _ l)))
    (fun l t => hasDerivAt_inv_and_analytic (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_sq_mem_pow_two) univ.toList
  have c2 := chain_append_comp_of_hasDerivAt (L := coefficientNorm2 g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (mem_W_pow_one_of_mem (List.mem_cons_of_mem _ (mem_append_map_univ (fun l (t : KernelTestBounds g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have hInvBound := chain_append_comp_of_hasDerivAt (L := GramDeterminantBounds g) (D := g) (u := fun k : Fin g => hIdem4 (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (exp_two_pi_mem _)) (fun _ t => hasDerivAt_inv_and_analytic (cumProd_pos _ t).ne') (fun _ => neg_sq_mem_pow_two) univ.toList
  have hExpBound := chain_append_comp_of_hasDerivAt (L := hCoordBounds g) (u := fun (p : IsSplitGadget g) t => -(2 * π) * gramEntry p.1.1 p.1.2 t) (h := exp) hInvBound
    (fun p => Submodule.smul_mem _ (-(2 * π)) (mem_pow_three _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (mem_W_pow_one_of_mem List.mem_cons_self)) univ.toList
  exact ⟨((function_span_algebra.1 _ _ _ 0).2.2.2.2.2.2.1 hExpBound.1).2.1 _ (by omega), hExpBound.2⟩

theorem card_upperPairs_le (g : ℕ) : Fintype.card (IsSplitGadget g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem chartFunctions_length_le (g : ℕ) : (LocalUniformization g).length ≤ 5 * (g * g) + g := by
  have := card_upperPairs_le g
  simp only [LocalUniformization, hCoordBounds, GramDeterminantBounds, coefficientNorm2, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem pow_span_arctan_le_chart {D : ℕ} : W (GramDeterminantBounds g) ^ D ≤ W (LocalUniformization g) ^ D :=
  sub2 fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem eq_of_real_imag_coords_eq {t t' : KernelTestBounds g → ℝ} (hx : ∀ p, leftParameter p t = leftParameter p t') (hy : ∀ i j, i ≤ j → gramEntry i j t = gramEntry i j t') : t = t' := by
  have h1 := fun i j hij => (pivot_eq_of_exact (wittVariables t) (inverse_diagonal_bounds t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (pivot_eq_of_exact (wittVariables t') (inverse_diagonal_bounds t').pos hy i j hij)
  have h2 : ∀ i, inverseDiagonal i t = inverseDiagonal i t' := fun i => by simpa only [(wittVariables t).one, (wittVariables t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, hIdem4 k t = hIdem4 k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact scaledArctan_injective (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [cumProd_succ, cumProd_succ, h3 i i.2.le, mul_right_inj' (cumProd_pos _ _).ne', diagonalFactor, dif_pos i.2] at h4
    exact scaledArctan_injective (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((inverse_diagonal_bounds t').pos i).ne', nu2, dif_pos (show i < j from l)] at h4
    exact scaledArctan_injective h4

theorem exists_param_of_gram_approx {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IsSplitGadget g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (hOffDiag8 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |ldlEntry Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, leftParameter p t = X p) ∧ (∀ i, inverseDiagonal i t = ldlEntry Y i i) ∧ ∀ i j, i ≤ j → gramEntry i j t = Y i j := by
  have w : ∀ i, d i - η ≤ ldlEntry Y i i ∧ ldlEntry Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have hDiagPos : ∀ i, 0 < ldlEntry Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then ldlEntry Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = ldlEntry Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * ldlEntry Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨hDiagPos _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : KernelTestBounds g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / ldlEntry Y p.1.1 p.1.1 / 2 - 1 else ldlEntry Y p.1.1 p.1.2 / ldlEntry Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, diagonalFactor i t = D i / ldlEntry Y i i := fun i => by
    have a := div_pos (D2 i).1 (hDiagPos i)
    have b := (div_lt_iff₀ (hDiagPos i)).2 (D2 i).2
    rw [diagonalFactor, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [scaledArctan_tan (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, hIdem4 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [cumProd_succ, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, inverseDiagonal i t = ldlEntry Y i i := fun i => by rw [inverseDiagonal, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nu2 i j t = ldlEntry Y i j / ldlEntry Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (hDiagPos i).ne']; exact (wittVariables t).one i
    · rw [nu2, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine scaledArctan_tan ?_
      have a := abs_sub_abs_le_abs_sub (ldlEntry Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (hDiagPos i), div_lt_one (hDiagPos i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (hOffDiag8 i j l) (d0 i).le]
  refine ⟨t, fun p => scaledArctan_tan (hX p), e1, fun i j hij => ?_⟩
  rw [gramEntry, gramForm_eq_diag_add_sum (wittVariables t), e1, e2 i j hij, mul_div_cancel₀ _ (hDiagPos i).ne', routed_value_eq_sub_sum, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (hDiagPos k).ne', mul_div_assoc]

theorem abs_fderiv_imag_entry_le {t ξ : KernelTestBounds g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (nu2 i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (hIdem4 (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (gramEntry i j) t ξ| ≤ g * (3 * ((4 ^ g * inverseDiagonal i t) ^ 2 * Λ)) := by
  have hDiffAt : ∀ {f : hasGraphSizeBound (KernelTestBounds g)} {D}, f ∈ W (LocalUniformization g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((contDiff_of_mem_pow_span (chartFunctions_chain_and_analytic g).2 h).differentiable (by simp)) t
  have a := fun a b => hDiffAt (pow_span_arctan_le_chart (nu_mem_W_pow_one a b))
  have b := fun k => hDiffAt (mem_W_pow_one_of_mem (List.mem_append_right _ (mem_append_map_univ inverseDiagonal k)))
  have hNonneg := (abs_nonneg _).trans (h1 i j)
  rw [imag_entry_eq_sum, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine abs_sum_le_card_mul3 _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := fderiv_comp_real_function_apply (hDiffAt (pow_span_arctan_le_chart (exp_two_pi_mem (k + 1)))) (hasDerivAt_inv_and_analytic (cumProd_pos (k + 1) t).ne').1 ξ
    change fderiv ℝ (inverseDiagonal k) t ξ = -(inverseDiagonal k t * inverseDiagonal k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (inverse_diagonal_bounds t).le k i l
    have g2 := (inverse_diagonal_bounds t).one i
    have hPos := (inverse_diagonal_bounds t).pos k
    generalize 4 ^ g * inverseDiagonal i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu hvLe => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) hvLe (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ hPos.le (by nlinarith) ((wittVariables t).le k i) (h1 k j))
    have hTermBound := abs_le.1 (m _ _ _ hPos.le (by nlinarith) ((wittVariables t).le k j) (h1 k i))
    have hTermBound2 := abs_le.1 (m (inverseDiagonal k t * inverseDiagonal k t) (nu2 k i t * nu2 k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((wittVariables t).le k i)).trans ((wittVariables t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, hTermBound.1, hTermBound.2, hTermBound2.1, hTermBound2.2]
  · rw [nu_eq_zero_of_lt l, show inverseDiagonal k * (fun _ => 0) * nu2 k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem cexp_period_coordinate_eq (u y : ℝ) : cexp (2 * π * I * (exceptionRateNNReal u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, exceptionRateNNReal]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end GrowthBounds.GraphParametrization
