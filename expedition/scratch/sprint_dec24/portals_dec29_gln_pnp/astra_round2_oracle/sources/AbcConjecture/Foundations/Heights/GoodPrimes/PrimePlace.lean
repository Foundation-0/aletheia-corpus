module

public import AbcConjecture.Foundations.Heights.Transfer.LimitData
public import AbcConjecture.Foundations.Heights.GoodPrimes.GenericSequences
public import AbcConjecture.Foundations.Heights.GoodPrimes.Cone
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.PlaceIncrements.SquarefreePlace

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
namespace GoodPrimes
variable {R : Regime} (S : Setup R) {f : ℕ → ℝ}

theorem le_pow_of_isBigO {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, Regime.tendsto_J.eventually_ge_atTop C, TameOperations.one_le_J R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem range_le (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have big := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (Regime.tendsto_J (R := R))).eventually_ge_atTop C
  filter_upwards [hC, big, TameOperations.one_le_J R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem lam_sq_le : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lam_le, TameOperations.one_le_J R] with i hi hJ
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem height_isBigO {y} (h : S.Adm y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lam_sq_le S, TameOperations.one_le_J R] with i hi hJ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_div_lam_sq (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TameOperations.lam_top S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_busemann_primePlace (hP : (LimitPlaceIndex.fin P).IsAdmissiblePlace R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.Rep y x.1) {n}
    (hn : S.BdPts P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.place (.fin P)).auxiliaryFunction₃ x (S.pt P n))) := by
  refine ((S.finLink hP).busemann_pt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, Setup.supp_prime, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendsto_busemann_nu (hP : (LimitPlaceIndex.fin P).IsAdmissiblePlace R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.Rep y x.1)
    (hy' : S.Rep y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).nu (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.place (.fin P)).auxiliaryFunction₃ x ((S.place (.fin P)).ν z))) := by
  obtain ⟨bd, e⟩ := (S.finLink hP).ν_pt z y' hy'
  rw [e]
  refine (tendsto_busemann_primePlace hP hℓ hy bd).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem generic_super (x z : S.X) : R.Generic fun P => S.data.Super (.fin P) x z := by
  have hy := S.rep_rep x
  have hy' := S.rep_rep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', int', hρ'⟩ := hy'.1.range
  have both : ∀ i, HarderNarasimhan.IsIntegerLabel (S.rep x i) (ρ i + ρ' i + 1) ∧ HarderNarasimhan.IsIntegerLabel (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (int' i).mono (by omega)⟩
  have small := Setup.col_small (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [range_le ((hρ.add hρ').add (TameOperations.const_isBigO_range R 1)), le_pow_of_isBigO (height_isBigO hy.1),
      le_pow_of_isBigO (height_isBigO hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((Regime.generic_of_mostPrimes small).and Regime.generic_admissible_prime_place).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finLink hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_busemann_primePlace hP eq hy hn).add (tendsto_busemann_primePlace hP eq hy' hn)).sub (tendsto_div_lam_sq S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_busemann_primePlace (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TameOperations.one_le_J R] with i hi hJ
  have col := S.d.col_at one_pos (hy.1.fin i) (hy'.1.fin i) (mesh_iff_intLab.2 (both i).1)
    (mesh_iff_intLab.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJ) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem generic_clean {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} (hZ : LimData.Fam R Z) :
    R.Generic fun P => S.data.Clean (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have items := Regime.Generic.ball count fun a _ => Regime.Generic.ball count fun b _ =>
    generic_super (S.K Z a) (S.K Z b)
  exact (items.and Regime.generic_admissible_prime_place).mono fun P ⟨h, hP⟩ =>
    S.data.clean_of_super hP hZ (S.data.super_of_dense hP hZ dense h)

end GoodPrimes
end AbcFoundations.Heights
