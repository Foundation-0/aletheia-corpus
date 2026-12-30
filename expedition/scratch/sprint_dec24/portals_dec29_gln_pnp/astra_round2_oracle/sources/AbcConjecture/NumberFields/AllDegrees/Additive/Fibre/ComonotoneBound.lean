import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations HCone

namespace ComonotoneBound

private theorem integral_indicator_mul {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc, measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrable_indicator_mul (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem sum_mul_min_nonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrable_indicator_mul (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrable_indicator_mul (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_indicator_mul (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem gram_expand (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1) (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hb'' : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl, Sum.elim_inr, ha', ha'', hb',
    hb'', min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem covariance_le (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1) (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have quad : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := sum_mul_min_nonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hb0])
    rw [gram_expand a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero quad
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]



private theorem sum_sum_min_of_monotone {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem max_sub_zero_eq (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : Host}

private theorem length_step_mem_unitInterval (y : A.M.F) (s : ℝ) : 0 ≤ FiniteLengthSystem.lg (y.step s) ∧ FiniteLengthSystem.lg (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FiniteLengthSystem.length_strictMono.monotone le_top).trans_eq ?_⟩
  rw [FiniteLengthSystem.length_top_eq, A.mass]
  simp

private theorem monotone_length_step (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ => FiniteLengthSystem.lg (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FiniteLengthSystem.length_strictMono.monotone (y.anti (by gcongr))

private theorem norm_centre_sq_eq_sum_length_step {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) :
    nrm y.ctr ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
        min (FiniteLengthSystem.lg (y.step ((R : ℝ) - j))) (FiniteLengthSystem.lg (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FiniteLengthSystem.lg (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.mean_eq
  have norm := hy.nrm_sq
  rw [A.mass] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FiniteLengthSystem.lg (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FiniteLengthSystem.lg (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FiniteLengthSystem.lg (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [Fil.norm_centered_sq (show AbcFoundations.mass (A.M.Sub Unit) = 1 from A.mass), sum_sum_min_of_monotone (monotone_length_step y R),
    coeff, ← mean, norm]
  ring

end ComonotoneBound

open ComonotoneBound in
theorem comonotoneBound : ComonotoneBound := by
  intro A y z R' R hy hz
  have my := hy.mean_eq
  have mz := hz.mean_eq
  rw [A.mass, mul_one] at my mz
  have cov := covariance_le (fun j => FiniteLengthSystem.lg (y.step ((R' : ℝ) - j))) (fun i => FiniteLengthSystem.lg (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (length_step_mem_unitInterval y _).1) (fun j => (length_step_mem_unitInterval y _).2) (fun i => (length_step_mem_unitInterval z _).1)
    (fun i => (length_step_mem_unitInterval z _).2) (nrm_nonneg y.ctr) (nrm_nonneg z.ctr) (norm_centre_sq_eq_sum_length_step hy) (norm_centre_sq_eq_sum_length_step hz)
  simp only [max_sub_zero_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← my, ← mz] at cov
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [cov]

end AbcNumberFields.DegreeFree.Layer.Bounded
