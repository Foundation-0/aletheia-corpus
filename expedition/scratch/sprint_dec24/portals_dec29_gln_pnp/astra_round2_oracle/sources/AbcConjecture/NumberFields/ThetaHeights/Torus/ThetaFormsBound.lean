module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaFunctions.FourierSeriesUnique
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Summable

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

private def fourierExp (N : ℕ) (m : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (m j : ℂ) * z j) / N)

private def HasExpansion (N : ℕ) (f : (Fin g → ℂ) → ℂ) (a : (Fin g → ℤ) → ℂ) : Prop :=
  ∀ z, Summable (fun m => ‖a m * fourierExp N m z‖) ∧
    HasSum (fun m => a m * fourierExp N m z) (f z)

private lemma fourierExp_add_left (N : ℕ) (m m' : Fin g → ℤ) (z : Fin g → ℂ) :
    fourierExp N (m + m') z = fourierExp N m z * fourierExp N m' z := by
  rw [fourierExp, fourierExp, fourierExp, ← exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma fourierExp_add_right (N : ℕ) (m : Fin g → ℤ) (z w : Fin g → ℂ) :
    fourierExp N m (z + w) = fourierExp N m z * fourierExp N m w := by
  rw [fourierExp, fourierExp, fourierExp, ← exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma fourierExp_zero_left (N : ℕ) (z : Fin g → ℂ) : fourierExp N 0 z = 1 := by
  simp [fourierExp]

private lemma fourierExp_zero_right (N : ℕ) (m : Fin g → ℤ) : fourierExp N m 0 = 1 := by
  simp [fourierExp]

private lemma fourierExp_neg_mul (N : ℕ) (s : Fin g → ℤ) (z : Fin g → ℂ) :
    fourierExp N (-s) z * fourierExp N s z = 1 := by
  rw [← fourierExp_add_left, neg_add_cancel, fourierExp_zero_left]

private lemma HasExpansion.unique {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a b : (Fin g → ℤ) → ℂ} (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  have hsum : Summable fun m => ‖(a - b) m‖ := by
    refine ((ha 0).1.add (hb 0).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    simp only [fourierExp_zero_right, mul_one, Pi.sub_apply]
    exact norm_sub_le _ _
  have hvan : ∀ t : Fin g → ℝ, HasSum (fun m => (a - b) m *
      exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hz : ∀ m, fourierExp N m (fun j => (N : ℂ) * t j) =
        exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ)) := by
      intro m
      rw [fourierExp]
      congr 1
      push_cast
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h := (ha fun j => (N : ℂ) * t j).2.sub (hb fun j => (N : ℂ) * t j).2
    rw [sub_self] at h
    convert h using 1
    funext m
    rw [Pi.sub_apply, hz, sub_mul]
  exact sub_eq_zero.mp (torusSeriesUnique_holds (Fin g) (a - b) hsum hvan)

private lemma hasExpansion_zero (N : ℕ) : HasExpansion N (g := g) (fun _ => 0) 0 := by
  intro z
  simp only [Pi.zero_apply, zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

private lemma hasExpansion_one (N : ℕ) :
    HasExpansion N (g := g) (fun _ => 1) (Pi.single 0 1) := by
  intro z
  have h0 : ∀ m, m ≠ 0 → (Pi.single 0 1 : (Fin g → ℤ) → ℂ) m * fourierExp N m z = 0 :=
    fun m hm => by simp [hm]
  refine ⟨(hasSum_single (0 : Fin g → ℤ) fun m hm => by rw [h0 m hm, norm_zero]).summable, ?_⟩
  convert hasSum_single (0 : Fin g → ℤ) h0 using 1
  simp [fourierExp_zero_left]

private lemma HasExpansion.add {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : HasExpansion N f a) (hb : HasExpansion N h b) :
    HasExpansion N (fun z => f z + h z) (a + b) := by
  intro z
  refine ⟨((ha z).1.add (hb z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · convert (ha z).2.add (hb z).2 using 1
    funext m
    rw [Pi.add_apply, add_mul]

private lemma HasExpansion.const_mul {N : ℕ} {f : (Fin g → ℂ) → ℂ} {a : (Fin g → ℤ) → ℂ}
    (ha : HasExpansion N f a) (c : ℂ) : HasExpansion N (fun z => c * f z) (c • a) := by
  intro z
  refine ⟨((ha z).1.mul_left ‖c‖).congr fun m => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  · convert (ha z).2.mul_left c using 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma HasExpansion.mul {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : HasExpansion N f a) (hb : HasExpansion N h b) :
    HasExpansion N (fun z => f z * h z) (fun m => ∑' p, a p * b (m - p)) := by
  intro z
  set u : (Fin g → ℤ) → ℂ := fun p => a p * fourierExp N p z
  set v : (Fin g → ℤ) → ℂ := fun q => b q * fourierExp N q z
  have hu : Summable fun p => ‖u p‖ := (ha z).1
  have hv : Summable fun q => ‖v q‖ := (hb z).1
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun y => (y.1 + y.2, y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun x => u x.2 * v (x.1 - x.2)
  have hFe : F = (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) ∘ e := rfl
  have hFn : Summable fun x => ‖F x‖ := by
    have := (e.summable_iff (f := fun y : (Fin g → ℤ) × (Fin g → ℤ) => ‖u y.1 * v y.2‖)).mpr
      (Summable.mul_norm hu hv)
    exact this
  have hG : HasSum (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) (f z * h z) := by
    rw [← (ha z).2.tsum_eq, ← (hb z).2.tsum_eq, tsum_mul_tsum_of_summable_norm hu hv]
    exact (summable_mul_of_summable_norm hu hv).hasSum
  have hF : HasSum F (f z * h z) := by
    rw [hFe]
    exact (e.hasSum_iff).mpr hG
  have hterm : ∀ m, (∑' p, a p * b (m - p)) * fourierExp N m z = ∑' p, F (m, p) := by
    intro m
    rw [← tsum_mul_right]
    congr 1
    funext p
    have hm : fourierExp N m z = fourierExp N p z * fourierExp N (m - p) z := by
      rw [← fourierExp_add_left, add_sub_cancel]
    simp only [F, u, v, hm]
    ring
  refine ⟨?_, hF.prod_fiberwise fun m => ?_⟩
  · refine hFn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [hterm]
    exact norm_tsum_le_tsum_norm (hFn.prod_factor m)
  · rw [hterm]
    exact (hFn.of_norm.prod_factor m).hasSum

private lemma exists_hasExpansion_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, HasExpansion N (F i) a) :
    ∃ a, HasExpansion N (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasExpansion_zero N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, ?_⟩
    simpa only [Finset.sum_insert hi] using ha.add hb

private lemma exists_hasExpansion_prod {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, HasExpansion N (F i) a) :
    ∃ a, HasExpansion N (fun z => ∏ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using hasExpansion_one N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact ⟨_, by simpa only [Finset.prod_insert hi] using ha.mul hb⟩

private lemma exists_hasExpansion_pow {N : ℕ} {f : (Fin g → ℂ) → ℂ}
    (hf : ∃ a, HasExpansion N f a) (n : ℕ) : ∃ a, HasExpansion N (fun z => f z ^ n) a := by
  induction n with
  | zero => exact ⟨_, by simpa using hasExpansion_one N⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, by simpa only [pow_succ] using ha.mul hb⟩

private lemma exists_hasExpansion_thetaFunction {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (c : Characteristic g N) :
    ∃ a, HasExpansion N (fun z => thetaFunction N τ z c) a := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ι : (Fin g → ℤ) → (Fin g → ℤ) := fun n j => (N : ℤ) * n j + ((c.1 j : ℕ) : ℤ) with hι
  have hinj : Function.Injective ι := by
    intro n n' h
    funext j
    have h1 := congrFun h j
    simp only [ι, add_left_inj] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) h1
  set u : (Fin g → ℤ) → Fin g → ℂ := fun n j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N with hu
  set t : (Fin g → ℤ) → ℂ := fun n => exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
    2 * Real.pi * I * (u n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / N)) with ht
  have hterm : ∀ z n, t n * fourierExp N (ι n) z =
      exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
        2 * Real.pi * I * (u n ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N)) := by
    intro z n
    have key : (∑ j, ((ι n j : ℤ) : ℂ) * z j) / N = ∑ j, u n j * z j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ι, u]
      push_cast
      field_simp
    rw [ht, fourierExp, ← exp_add, mul_div_assoc, key]
    congr 1
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∀ z, Summable fun n => ‖t n * fourierExp N (ι n) z‖ := by
    intro z
    refine (summable_norm_thetaMoment 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / N)
      (fun j => z j + ((c.2 j : ℕ) : ℂ) / N)).congr fun n => ?_
    rw [hterm]
    simp only [monomialWeight, Multiset.map_zero, Multiset.prod_zero, one_mul, thetaTerm,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, u]
  have hθ : ∀ z, HasSum (fun n => t n * fourierExp N (ι n) z) (thetaFunction N τ z c) := by
    intro z
    convert (hsum z).of_norm.hasSum using 1
    simp only [thetaFunction, hterm, u]
  refine ⟨Function.extend ι t 0, fun z => ?_⟩
  have hext : (fun m => Function.extend ι t 0 m * fourierExp N m z) =
      Function.extend ι (fun n => t n * fourierExp N (ι n) z) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  have hextn : (fun m => ‖Function.extend ι t 0 m * fourierExp N m z‖) =
      Function.extend ι (fun n => ‖t n * fourierExp N (ι n) z‖) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  exact ⟨hextn ▸ (summable_extend_zero hinj).mpr (hsum z),
    hext ▸ (hasSum_extend_zero hinj).mpr (hθ z)⟩

private lemma exists_hasExpansion_eval {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (G : MvPolynomial (Characteristic g N) ℂ) :
    ∃ a, HasExpansion N (fun z => eval (thetaFunctionVector N τ z) G) a := by
  have hfun : (fun z => eval (thetaFunctionVector N τ z) G) =
      fun z => ∑ d ∈ G.support, G.coeff d * ∏ c, thetaFunction N τ z c ^ d c := by
    funext z
    rw [eval_eq']
    rfl
  rw [hfun]
  refine exists_hasExpansion_sum _ _ fun d _ => ?_
  obtain ⟨a, ha⟩ := exists_hasExpansion_prod Finset.univ
    (fun c z => thetaFunction N τ z c ^ d c)
    fun c _ => exists_hasExpansion_pow (exists_hasExpansion_thetaFunction hN hτ c) (d c)
  exact ⟨_, ha.const_mul (G.coeff d)⟩

private lemma eval_smul_of_isHomogeneous {σ : Type*} [Finite σ] {G : MvPolynomial σ ℂ}
    {k : ℕ} (hG : G.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) G = c ^ k * eval x G := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma thetaFunction_add_lattice {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) (c : Characteristic g N) :
    thetaFunction N τ (z + latticePoint τ (fun j => (N : ℤ) * p j) 0) c =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) *
        thetaFunction N τ z c := by
  rw [thetaQuasiPeriodic_holds g N τ z _ 0 c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ∑ j, ((N : ℂ) * (p j : ℂ)) * (((c.2 j : ℕ) : ℂ) / N) =
      ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => by field_simp
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    mul_add, Finset.sum_add_distrib]
  push_cast
  rw [h1]
  ring

private def formFactor (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ) : ℂ :=
  exp (-(k : ℂ) * (Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
    τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))))

private lemma eval_add_lattice {N k : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {G : MvPolynomial (Characteristic g N) ℂ} (hG : G.IsHomogeneous k)
    (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval (thetaFunctionVector N τ (z + latticePoint τ (fun j => (N : ℤ) * p j) 0)) G =
      formFactor N k τ p * fourierExp N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
        eval (thetaFunctionVector N τ z) G := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hvec : thetaFunctionVector N τ (z + latticePoint τ (fun j => (N : ℤ) * p j) 0) =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) •
        thetaFunctionVector N τ z := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    exact thetaFunction_add_lattice hN hτ p z c
  rw [hvec, eval_smul_of_isHomogeneous hG, ← exp_nat_mul, formFactor, fourierExp, ← exp_add]
  congr 2
  have h1 : ∑ j, ((-(((k * N ^ 2 : ℕ) : ℤ) * p j) : ℤ) : ℂ) * z j =
      -((k : ℂ) * N ^ 2) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : ∑ j, (((N : ℤ) * p j : ℤ) : ℂ) * z j = (N : ℂ) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Pi.neg_apply, dotProduct] at *
  rw [h1, h2]
  field_simp
  ring

private lemma HasExpansion.coeff_shift {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : HasExpansion N f a) (w : Fin g → ℂ) (c : ℂ)
    (s : Fin g → ℤ) (hf : ∀ z, f (z + w) = c * fourierExp N (-s) z * f z) (m : Fin g → ℤ) :
    a m * fourierExp N m w = c * a (m + s) := by
  have h1 : HasExpansion N (fun z => f (z + w)) (fun m => a m * fourierExp N m w) := by
    intro z
    have e : ∀ m, a m * fourierExp N m w * fourierExp N m z =
        a m * fourierExp N m (z + w) := fun m => by
      rw [fourierExp_add_right]
      ring
    simp only [e]
    exact ha (z + w)
  have h2 : HasExpansion N (fun z => f (z + w)) (fun m => c * a (m + s)) := by
    intro z
    have e : ∀ m, c * a (m + s) * fourierExp N m z =
        c * fourierExp N (-s) z * (a (m + s) * fourierExp N (m + s) z) := fun m => by
      rw [fourierExp_add_left]
      linear_combination (-(c * a (m + s) * fourierExp N m z)) * fourierExp_neg_mul N s z
    simp only [e]
    constructor
    · have := ((Equiv.addRight s).summable_iff
        (f := fun m => ‖a m * fourierExp N m z‖)).mpr (ha z).1
      exact (this.mul_left ‖c * fourierExp N (-s) z‖).congr fun m => by simp
    · rw [hf z]
      exact (((Equiv.addRight s).hasSum_iff
        (f := fun m => a m * fourierExp N m z)).mpr (ha z).2).mul_left _
  exact congrFun (h1.unique hN h2) m

private lemma exists_of_mem_span {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (thetaFunctionVector N τ z) G}) :
    ∃ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (thetaFunctionVector N τ z) G := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by funext z; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hy
    exact ⟨G + H, hG.add hH, by funext z; simp⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by funext z; simp⟩

private lemma exists_residue_add {K : ℕ} (hK : 0 < K) (m : Fin g → ℤ) :
    ∃ (r : Fin g → Fin K) (p : Fin g → ℤ),
      m = (fun j => ((r j : ℕ) : ℤ)) + fun j => (K : ℤ) * p j := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  refine ⟨fun j => ⟨(m j % K).toNat, ?_⟩, fun j => m j / K, ?_⟩
  · have h1 := Int.emod_nonneg (m j) hK'.ne'
    have h2 := Int.emod_lt_of_pos (m j) hK'
    omega
  · funext j
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact (Int.emod_add_mul_ediv (m j) K).symm

private def expansionCoeff (N : ℕ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℤ) → ℂ := by
  classical
  exact if h : ∃ a, HasExpansion N f a then h.choose else 0

private lemma expansionCoeff_eq {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : HasExpansion N f a) : expansionCoeff N f = a := by
  have h : ∃ a, HasExpansion N f a := ⟨a, ha⟩
  simp only [expansionCoeff, h, ↓reduceDIte]
  exact h.choose_spec.unique hN ha

theorem thetaFormsBound_holds : ThetaFormsBound := by
  classical
  intro g N k τ hN hk hτ
  have hN0 : N ≠ 0 := hN.ne'
  have hK : 0 < k * N ^ 2 := by positivity
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (thetaFunctionVector N τ z) G} with hV
  have hexp : ∀ f ∈ V, HasExpansion N f (expansionCoeff N f) := by
    intro f hf
    obtain ⟨G, -, rfl⟩ := exists_of_mem_span hf
    obtain ⟨a, ha⟩ := exists_hasExpansion_eval hN0 hτ G
    rwa [expansionCoeff_eq hN0 ha]
  let Φ : V →ₗ[ℂ] (Fin g → Fin (k * N ^ 2)) → ℂ :=
    { toFun := fun f r => expansionCoeff N f (fun j => ((r j : ℕ) : ℤ))
      map_add' := fun f h => by
        funext r
        have := expansionCoeff_eq hN0 ((hexp f f.2).add (hexp h h.2))
        change expansionCoeff N
          (fun z => (f : (Fin g → ℂ) → ℂ) z + (h : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl
      map_smul' := fun c f => by
        funext r
        have := expansionCoeff_eq hN0 ((hexp f f.2).const_mul c)
        change expansionCoeff N (fun z => c * (f : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    obtain ⟨G, hG, hfG⟩ := exists_of_mem_span f.2
    have ha := hexp f f.2
    have hres : ∀ r : Fin g → Fin (k * N ^ 2),
        expansionCoeff N (f : (Fin g → ℂ) → ℂ) (fun j => ((r j : ℕ) : ℤ)) = 0 :=
      fun r => congrFun hf0 r
    have hqp : ∀ (p : Fin g → ℤ) (z : Fin g → ℂ),
        (f : (Fin g → ℂ) → ℂ) (z + latticePoint τ (fun j => (N : ℤ) * p j) 0) =
          formFactor N k τ p * fourierExp N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
            (f : (Fin g → ℂ) → ℂ) z := by
      intro p z
      rw [hfG]
      exact eval_add_lattice hN0 hτ.1 hG p z
    have hzero : ∀ m, expansionCoeff N (f : (Fin g → ℂ) → ℂ) m = 0 := by
      intro m
      obtain ⟨r, p, rfl⟩ := exists_residue_add hK m
      have h1 := ha.coeff_shift hN0 _ _ _ (hqp p) (fun j => ((r j : ℕ) : ℤ))
      rw [hres r, zero_mul] at h1
      have hF : formFactor N k τ p ≠ 0 := exp_ne_zero _
      exact (mul_eq_zero.mp h1.symm).resolve_left hF
    apply Subtype.ext
    funext z
    have h := (ha z).2
    simp only [hzero, zero_mul] at h
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact h.unique hasSum_zero
  calc Module.finrank ℂ V ≤ Module.finrank ℂ ((Fin g → Fin (k * N ^ 2)) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (k * N ^ 2) ^ g := by simp [Module.finrank_fintype_fun_eq_card]

end AbcNumberFields.ThetaHeights
