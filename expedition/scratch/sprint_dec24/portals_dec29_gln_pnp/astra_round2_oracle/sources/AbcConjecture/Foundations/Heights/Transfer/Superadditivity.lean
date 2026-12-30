module

public import AbcConjecture.Foundations.Heights.Transfer.Place
import AbcConjecture.Foundations.Heights.PlaceIncrements.OneIndex
import AbcConjecture.Foundations.Heights.PlaceIncrements.Superadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
theorem col_places {ι : Type} [Fintype ι] (𝔭 : ι → LimitPlaceIndex) (p : ∀ a, (S.place (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).IsAdmissiblePlace R) (hd : Pairwise fun a a' => (𝔭 a).Disj R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.place _).auxiliaryFunction₃ x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.place _).auxiliaryFunction₃ z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.place _).auxiliaryFunction₃ (x ⊞ z) (p a) := by
  have := col_all h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem block_le (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (LimitPlaceIndex.fin fun i => ∏ P ∈ Ps i, P).IsAdmissiblePlace R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.place (.fin P)).ν x) ((S.place (.fin P)).ν y) ≤ e) :
    dist ((S.place (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.place (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.exists_worst_prime h (fun i => squarefree_prod_primes (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_log_mul {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem scale_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.one_le_scales.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendsto_lip_bound {v : ℕ → ℕ} (hv : R.Exp (cst v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.Rep y x.1) (hw : S.Rep w z.1) (hy' : S.Rep y' x'.1) (hw' : S.Rep w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((LimitPlaceIndex.fin v).depth R * (dist x x' * nrm z + nrm x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.gain (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.gain (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_log_mul hv.tendsto_log.1 (hy.tendsto_dist_rep_div hy') hw.tendsto_norm_rep_div).add
    (S.tendsto_log_mul hv.tendsto_log.1 hy'.tendsto_norm_rep_div (hw.tendsto_dist_rep_div hw')), ?_⟩
  filter_upwards [S.scale_nonneg] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (Arith.gain_sub_le _ _ _ _ _) hi

private theorem abs_gain_le_bound {v : ℕ → ℕ} (hv : R.Exp (cst v)) {x z : S.X} {y w}
    (hy : S.Rep y x.1) (hw : S.Rep w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((LimitPlaceIndex.fin v).depth R * (nrm x * nrm z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.gain (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_log_mul hv.tendsto_log.1 hy.tendsto_norm_rep_div hw.tendsto_norm_rep_div, ?_⟩
  filter_upwards [S.scale_nonneg] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (Arith.abs_gain_le_nrm _ _ _) hi

private theorem tendsto_increment_ultralimit {v : ℕ → ℕ} (hv : R.Exp (cst v)) {x z : S.X} {y w}
    (hy : S.Rep y x.1) (hw : S.Rep w z.1) :
    Tendsto (fun i => S.A.gain (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ulim R.U fun i => S.A.gain (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.abs_gain_le_bound hv hy hw
  refine tendsto_ultralimit_of_bounded R.U (C := (LimitPlaceIndex.fin v).depth R * (nrm x * nrm z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_finiteIncrement {v : ℕ → ℕ} (hv : R.Exp (cst v)) {x z : S.X} {y y'} (h : S.Rep y x.1) (h' : S.Rep y' z.1) :
    Tendsto (fun i => S.A.gain (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.finiteIncrement v x z)) := by
  have lim := S.tendsto_increment_ultralimit hv h h'
  have lim₀ := S.tendsto_increment_ultralimit hv (S.rep_rep x) (S.rep_rep z)
  obtain ⟨f, hf, le⟩ := S.tendsto_lip_bound hv h h' (S.rep_rep x) (S.rep_rep z)
  obtain ⟨g, hg, le'⟩ := S.tendsto_lip_bound hv (S.rep_rep x) (S.rep_rep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub lim₀) hf le
  have low := le_of_tendsto_of_tendsto (lim₀.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem finiteIncrement_place {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (y z : S.X) :
    S.finiteIncrement u y z = (LimitPlaceIndex.fin u).depth R * (S.place _).auxiliaryFunction₃ y ((S.place (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finLink hu).ν_pt z _ (S.rep_rep z)
  rw [e]
  refine ultralimit_eq_of_tendsto₂ ((S.tendsto_rescale hu ((S.finLink hu).busemann_pt y _ _ (S.rep_rep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [LimitPlaceIndex.u, h] at hi
  rw [Arith.gain_eq_sum (Int.natCast_ne_zero.2 h0) _ _ (supp (u i)) fun ℓ hℓ =>
    mem_supp_iff.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [Arith.gainAt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem finiteIncrement_eq_depth_mul_busemann (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R)
    (hd : (LimitPlaceIndex.fin v').depth R = 0) (hv : R.Exp (cst v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.finiteIncrement v y z = (LimitPlaceIndex.fin u).depth R * (S.place _).auxiliaryFunction₃ y ((S.place (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, near, -⟩ := (S.rep_rep z).smul (r : ℝ≥0)
  have lim := S.tendsto_finiteIncrement hu.2.1 (z := (r : ℝ≥0) • z) (S.rep_rep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (near i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.lam_atTop_along)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hv.tendsto_log.1
  have err := (S.tendsto_log_mul depth (S.rep_rep y).tendsto_norm_rep_div (S.rep_rep z).tendsto_norm_rep_div).add
    (S.tendsto_log_mul hu.tendsto_depth (S.rep_rep y).tendsto_norm_rep_div small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.finiteIncrement_place hu]
  refine ultralimit_eq_of_tendsto₂ (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.scale_nonneg, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [LimitPlaceIndex.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (Arith.abs_gain_mul_pow_sub_le (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem finiteIncrement_eq_zero (v) (y z : S.X) (hd : (LimitPlaceIndex.fin v).depth R = 0) (hv : R.Exp (cst v)) : S.finiteIncrement v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.abs_gain_le_bound hv (S.rep_rep y) (S.rep_rep z)
  rw [hd, zero_mul] at lim
  exact ultralimit_eq_of_tendsto₂ (squeeze_zero_norm' le lim)
theorem gain_lip (v) (y z y' z' : S.X) (hv : R.Exp (cst v)) : S.finiteIncrement v y z - S.finiteIncrement v y' z' ≤
    (LimitPlaceIndex.fin v).depth R * (dist y y' * nrm z + nrm y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendsto_lip_bound hv (S.rep_rep y) (S.rep_rep z) (S.rep_rep y') (S.rep_rep z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_finiteIncrement hv (S.rep_rep y) (S.rep_rep z)).sub
    (S.tendsto_finiteIncrement hv (S.rep_rep y') (S.rep_rep z'))) lim le

private theorem log_u₀_bounds {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem infinitePlace_admissible_and_depth_eq_one : (LimitPlaceIndex.inf (u₀ R)).IsAdmissiblePlace R ∧ (LimitPlaceIndex.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendsto_J.eventually_ge_atTop 1
  have depth : (LimitPlaceIndex.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendsto_J (a := 1)).const_add 1
    refine Regime.lim_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (log_u₀_bounds hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := log_u₀_bounds hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (log_u₀_bounds hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [LimitPlaceIndex.u, cst, Int.cast_natCast, Nat.abs_cast]
  exact (log_u₀_bounds hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.Exp (cst c))
include hac hc
omit hc in
private theorem one_le_ratio (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendsto_log_ratio : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.sz fun i => Real.log (c i / a i))) ∧ 0 ≤ R.sz fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendsto_J.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.sz fun i => Real.log (c i / a i))) := by
    refine Regime.tendsto_lim (C := R.sz (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_log.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_bInf {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R)
    (hξ : R.sz (fun i => Real.log (c i / a i)) = ξ * (LimitPlaceIndex.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.Rep y x.1) (h' : S.Rep y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.bInf (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((LimitPlaceIndex.inf u).depth R * (S.place _).auxiliaryFunction₃ x ((S.place (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendsto_log_ratio hac hc).1.div hu.tendsto_depth hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_rescale hu (((S.infLink hu).bInf x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (one_le_ratio hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.one_le_scales] with i ⟨_, hJ⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_realIncrement {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.Rep y x.1) (h' : S.Rep y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.bInf (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.realIncrement a c x z)) := by
  have lim := S.tendsto_bInf hac hc (ξ := (R.sz fun i => Real.log (c i / a i)).toNNReal) infinitePlace_admissible_and_depth_eq_one.1
    (by rw [infinitePlace_admissible_and_depth_eq_one.2, mul_one, Real.coe_toNNReal _ (tendsto_log_ratio hac hc).2]) h h' hρ
  rwa [infinitePlace_admissible_and_depth_eq_one.2, one_mul] at lim
theorem realIncrement_eq_depth_mul_busemann (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R)
    (hξ : R.sz (fun i => Real.log (c i / a i)) = ξ * (LimitPlaceIndex.inf u).depth R) :
    S.realIncrement a c y z = (LimitPlaceIndex.inf u).depth R * (S.place _).auxiliaryFunction₃ y ((S.place (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.laws infinitePlace_admissible_and_depth_eq_one.1).tendsto_busemann_clip _ y z)
    ((((S.laws hu).tendsto_busemann_clip ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := exists_standard_nat (clip_mem_bounded A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, int'⟩ := exists_standard_nat (clip_mem_bounded A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (int' i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_bInf hac hc hu hξ hw hw' hρ) (S.tendsto_realIncrement hac hc hw hw' hρ)
end Setup

end AbcFoundations.Heights
