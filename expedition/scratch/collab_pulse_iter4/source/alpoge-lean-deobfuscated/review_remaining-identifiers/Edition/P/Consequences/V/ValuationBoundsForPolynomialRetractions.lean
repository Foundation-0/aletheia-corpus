/- Reading edition
Develops valuation estimates for polynomial retractions and uses descent through finitely
many nonzero sizes to obtain a uniform annihilation bound modulo a subgroup for small
p-primary torsion points.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.I.IntegralPolynomialQuadraticRemainder
public import P.Consequences.V.ValuationBoundsForSmallMultiples

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ReductionTorsionBoundReduction
open MvPolynomial

theorem valuation_nat_cast_le_one3 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem valuation_sum_mul_le {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem valuation_mul_le_of_mem {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem valuation_natCast_eq_one_of_not_dvd {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (hValLt17 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (valuation_nat_cast_le_one3 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hValLt17
  simp at this

theorem eval_alg_equiv_of_coeff_fixed {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure PolynomialRetraction (S : ProductCompatibility) (O : ValuationSubring S.E) extends GaussianRayAgreement S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.RationalPoint2 S.E)
  G₀ : AddSubgroup (S.G.RationalPoint2 S.E)
  n_ne_zero : n ≠ 0
  evalEq : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.Has2 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.RationalPoint2 S.E,
    p'.Has2 (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).Has2 y → y o = 1 →
      eval y (f o) ≠ 0 → p'.Has2 fun l => eval y (f l)

namespace PolynomialRetraction
variable {S : ProductCompatibility} {O : ValuationSubring S.E} (R : PolynomialRetraction S O)

def integralRetractionCoeffs (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (exists_integral_linear_approximation O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem linear_coeff_mem (l i : Fin (S.r + 1)) : R.integralRetractionCoeffs l i ∈ O :=
  (exists_integral_linear_approximation O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def ratio_scalar_descends (l i : Fin (S.r + 1)) : S.E := R.integralRetractionCoeffs l i - R.e l * R.integralRetractionCoeffs R.o i

theorem point_mem_cone (l i : Fin (S.r + 1)) : R.ratio_scalar_descends l i ∈ O :=
  sub_mem (R.linear_coeff_mem l i) (mul_mem (R.integral l) (R.linear_coeff_mem R.o i))

def energy (X : S.G.RationalPoint2 S.E) : S.G.RationalPoint2 S.E :=
  open Classical in
  if h : ∃ Y : S.G.RationalPoint2 S.E, Y.Has2 fun l => eval (R.normalizedRep2 X) (R.f l) then h.choose else 0

def energySize (X : S.G.RationalPoint2 S.E) : O.ValueGroup := R.size (R.energy X)

theorem approx {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.normalizedRep2 X) (R.f l) - R.e l - ∑ i, R.integralRetractionCoeffs l i * (R.normalizedRep2 X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (exists_integral_linear_approximation O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.normalizedRep2 X - R.e) hX.size_lt_one2.le ((R.size_le_iff3 _ _).1 le_rfl)
  simpa [integralRetractionCoeffs, R.evalEq] using h

theorem valuation_eval_sub_base_le_size {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.normalizedRep2 X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.size_lt_one2.le)
  have h2 := valuation_sum_mul_le O (R.linear_coeff_mem l) ((R.size_le_iff3 X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem valuation_denominator_sub_one_le {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) :
    O.valuation (eval (R.normalizedRep2 X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.inChart.2.1] using R.valuation_eval_sub_base_le_size hX R.o

theorem valuation_denominator_eq_one {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) :
    O.valuation (eval (R.normalizedRep2 X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.valuation_denominator_sub_one_le hX) hX.size_lt_one2
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem denominator_ne_zero {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) : eval (R.normalizedRep2 X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.valuation_denominator_eq_one hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem retract_eq_of_has {X Y : S.G.RationalPoint2 S.E} (hY : Y.Has2 fun l => eval (R.normalizedRep2 X) (R.f l)) : R.energy X = Y := by
  have h : ∃ Y : S.G.RationalPoint2 S.E, Y.Has2 fun l => eval (R.normalizedRep2 X) (R.f l) := ⟨Y, hY⟩
  rw [energy, dif_pos h]
  exact importedLogForms.RationalPoint2.Has2.ext h.choose_spec hY

theorem retract_has_and_sub_nsmul_mem {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) :
    (R.energy X).Has2 (fun l => eval (R.normalizedRep2 X) (R.f l)) ∧ R.energy X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.has_transfer.1 hX.has_transfer.2 (R.denominator_ne_zero hX)
  rw [R.retract_eq_of_has hp']
  exact ⟨hp', hsub⟩

theorem retract_eq_of_sub_mem {X X' : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (hX' : R.Small2 X')
    (hs : X' - X ∈ R.S₀) : R.energy X' = R.energy X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.has_transfer.1 hX.has_transfer.2 (R.denominator_ne_zero hX)
  have h := hinv (X' - X) hs (R.normalizedRep2 X') (by simpa using hX'.has_transfer.1) hX'.has_transfer.2 (R.denominator_ne_zero hX')
  rw [R.retract_eq_of_has hp', R.retract_eq_of_has h]

theorem retract_normalized_coordinates {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) :
    (R.energy X).Has2 (R.normalizedRep2 (R.energy X)) ∧ R.normalizedRep2 (R.energy X) R.o = 1 ∧
      R.normalizedRep2 (R.energy X) = fun l => (eval (R.normalizedRep2 X) (R.f R.o))⁻¹ * eval (R.normalizedRep2 X) (R.f l) := by
  have hNonzero := R.denominator_ne_zero hX
  have hh := (R.retract_has_and_sub_nsmul_mem hX hG).1.smul (inv_ne_zero hNonzero)
  have ho : ((eval (R.normalizedRep2 X) (R.f R.o))⁻¹ • fun l => eval (R.normalizedRep2 X) (R.f l)) R.o = 1 := by
    simp [hNonzero]
  have hc := R.restrict_eq_of_normalized_rep hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem retract_quadratic_error_bound {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.normalizedRep2 (R.energy X) l - R.e l - ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 X i - R.e i)) ≤
      R.size X * R.size X := by
  have hNonzero := R.denominator_ne_zero hX
  have hvo := R.valuation_denominator_eq_one hX
  set γ := R.size X
  set evalBase := eval (R.normalizedRep2 X) (R.f R.o)
  set evalLine := eval (R.normalizedRep2 X) (R.f l)
  set al := ∑ i, R.integralRetractionCoeffs l i * (R.normalizedRep2 X i - R.e i)
  set linearBase := ∑ i, R.integralRetractionCoeffs R.o i * (R.normalizedRep2 X i - R.e i)
  have hγ : γ ≤ 1 := hX.size_lt_one2.le
  have hGammaSq : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have hApprox : O.valuation (evalLine - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (evalBase - 1 - linearBase) ≤ γ * γ := by simpa [R.inChart.2.1] using R.approx hX R.o
  have hAlVal : O.valuation al ≤ γ := valuation_sum_mul_le O (R.linear_coeff_mem l) ((R.size_le_iff3 X _).1 le_rfl)
  have hao : O.valuation linearBase ≤ γ := valuation_sum_mul_le O (R.linear_coeff_mem R.o) ((R.size_le_iff3 X _).1 le_rfl)
  have hValSub : O.valuation (evalBase - 1) ≤ γ := R.valuation_denominator_sub_one_le hX
  have hsum : ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 X i - R.e i) = al - R.e l * linearBase := by
    show ∑ i, (R.integralRetractionCoeffs l i - R.e l * R.integralRetractionCoeffs R.o i) * (R.normalizedRep2 X i - R.e i) =
      ∑ i, R.integralRetractionCoeffs l i * (R.normalizedRep2 X i - R.e i) - R.e l * ∑ i, R.integralRetractionCoeffs R.o i * (R.normalizedRep2 X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.normalizedRep2 (R.energy X) l - R.e l - ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 X i - R.e i) =
      evalBase⁻¹ * ((evalLine - R.e l - al) - R.e l * (evalBase - 1 - linearBase) - (al - R.e l * linearBase) * (evalBase - 1)) := by
    rw [hsum, (R.retract_normalized_coordinates hX hG).2.2]
    have hinv : evalBase⁻¹ * evalBase = 1 := inv_mul_cancel₀ hNonzero
    dsimp only
    linear_combination (R.e l + al - R.e l * linearBase) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le hApprox (valuation_mul_le_of_mem O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le hAlVal (valuation_mul_le_of_mem O (R.integral l) hao)) hValSub

theorem retract_small_and_size_le {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) :
    R.Small2 (R.energy X) ∧ R.size (R.energy X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.normalizedRep2 (R.energy X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.retract_quadratic_error_bound hX hG l) (mul_le_of_le_one_left' hX.size_lt_one2.le)
    have h2 := valuation_sum_mul_le O (R.point_mem_cone l) ((R.size_le_iff3 X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.retract_normalized_coordinates hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.size_lt_one2⟩, (R.size_le_iff3 _ _).2 hle⟩

theorem retract_mem {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) : R.energy X ∈ R.G₀ := by
  have h := R.le (R.retract_has_and_sub_nsmul_mem hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem retract_zero : R.energy 0 = 0 := by
  apply R.retract_eq_of_has
  rw [GaussianRayAgreement.normalizedRep_zero]
  simpa [R.evalEq] using R.zeroEval

theorem retract_size_zero : R.energySize 0 = 0 := by
  rw [energySize, retract_zero, GaussianRayAgreement.size_zero2]

theorem energySize_le_size {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) : R.energySize X ≤ R.size X :=
  (R.retract_small_and_size_le hX hG).2

theorem coordinates_arithmetic_action (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.RationalPoint2 S.E} {y} (hY : Y.Has2 y) (hy : y R.o = 1) :
    R.normalizedRep2 (S.act2 τ Y) = fun l => τ (y l) :=
  R.restrict_eq_of_normalized_rep (S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem arithmetic_action_retract_eq (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.RationalPoint2 S.E}
    (hX : R.Small2 X) (hG : X ∈ R.G₀) (hs : S.act2 τ X - X ∈ R.S₀) : S.act2 τ (R.energy X) = R.energy X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.has_transfer.1 hX.has_transfer.2 (R.denominator_ne_zero hX)
  have hHasAction : (S.act2 τ X).Has2 fun l => τ (R.normalizedRep2 X l) :=
    S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.has_transfer.1
  have hHasShift : (X + (S.act2 τ X - X)).Has2 fun l => τ (R.normalizedRep2 X l) := by
    simpa using hHasAction
  have ho : (fun l => τ (R.normalizedRep2 X l)) R.o = 1 := by simp [hX.has_transfer.2]
  have hfo : eval (fun l => τ (R.normalizedRep2 X l)) (R.f R.o) ≠ 0 := by
    rw [eval_alg_equiv_of_coeff_fixed τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.denominator_ne_zero hX)
  have h := hinv _ hs _ hHasShift ho hfo
  simp only [eval_alg_equiv_of_coeff_fixed τ _ (hτ _)] at h
  rw [R.retract_eq_of_has hp']
  exact importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem exists_fixedPoint_of_bounded_orbit (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.act2 τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.energySize X := by
  obtain ⟨l, hl⟩ := R.exists_coordinate_attaining_size (R.energy X)
  have hc := R.retract_normalized_coordinates hX hG
  refine ⟨R.normalizedRep2 (R.energy X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.coordinates_arithmetic_action τ hc.1 hc.2.1
  rw [R.arithmetic_action_retract_eq τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem retract_nsmul_eq_retract_retract {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) :
    R.energy (R.n • X) = R.energy (R.energy X) := by
  refine R.retract_eq_of_sub_mem (R.retract_small_and_size_le hX hG).1 (R.retract_mem hX hG) (GaussianRayAgreement.Small2.shift_nsmul _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.retract_has_and_sub_nsmul_mem hX hG).2

theorem retract_size_nsmul_le {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) : R.energySize (R.n • X) ≤ R.energySize X := by
  rw [energySize, energySize, R.retract_nsmul_eq_retract_retract hX hG]
  exact (R.retract_small_and_size_le (R.retract_small_and_size_le hX hG).1 (R.retract_mem hX hG)).2

theorem retract_size_nsmul_eq_of_periodic {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.energySize (R.n • X) = R.energySize X := by
  have hk : ∀ k (Y : S.G.RationalPoint2 S.E), R.Small2 Y → Y ∈ R.G₀ → R.energySize ((R.n ^ k) • Y) ≤ R.energySize Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY hYStep
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (GaussianRayAgreement.Small2.shift_nsmul _ hY R.n).1 (R.G₀.nsmul_mem hYStep _)) (R.retract_size_nsmul_le hY hYStep)
  refine le_antisymm (R.retract_size_nsmul_le hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (GaussianRayAgreement.Small2.shift_nsmul _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem retract_nsmul_nsmul_eq {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.energy (R.n • p • X) = R.energy (p • R.energy X) := by
  refine R.retract_eq_of_sub_mem (GaussianRayAgreement.Small2.shift_nsmul _ (R.retract_small_and_size_le hX hG).1 p).1 (R.G₀.nsmul_mem (R.retract_mem hX hG) _)
    (GaussianRayAgreement.Small2.shift_nsmul _ (GaussianRayAgreement.Small2.shift_nsmul _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.retract_has_and_sub_nsmul_mem hX hG).2) _

theorem retract_size_double_nsmul_le {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.energySize (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.energySize X) * R.energySize X := by
  have hQ := (R.retract_small_and_size_le hX hG).1
  rw [energySize, R.retract_nsmul_nsmul_eq hX hG p]
  exact le_trans (R.retract_small_and_size_le (GaussianRayAgreement.Small2.shift_nsmul _ hQ p).1 (R.G₀.nsmul_mem (R.retract_mem hX hG) _)).2 (GaussianRayAgreement.Small2.size_nsmul_le _ hQ p)

theorem le_retract_size_double_nsmul {X : S.G.RationalPoint2 S.E} (hX : R.Small2 X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.energySize (R.n • X) = R.energySize X) (hp : R.energySize X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.energySize X ≤ R.energySize (R.n • p • X) := by
  set γ := R.energySize X with hGammaDef2
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.energy X
  have hQ := (R.retract_small_and_size_le hX hG).1
  have hEnergy := R.retract_mem hX hG
  have hpQ := (GaussianRayAgreement.Small2.shift_nsmul _ hQ p).1
  have hpSmulMem := R.G₀.nsmul_mem hEnergy p
  have hGammaLe : γ ≤ 1 := hQ.size_lt_one2.le
  have hSizeLe : R.size (p • Q) ≤ γ := le_trans (GaussianRayAgreement.Small2.size_nsmul_le _ hQ p)
    (mul_le_of_le_one_left' (max_le (valuation_nat_cast_le_one3 O p) hGammaLe))
  have hSizeEq : R.size (R.energy Q) = γ := by rw [← hn, energySize, R.retract_nsmul_eq_retract_retract hX hG]
  obtain ⟨l, hl⟩ := R.exists_coordinate_attaining_size (R.energy Q)
  have h1 := (GaussianRayAgreement.Small2.shift_nsmul _ hQ p).2
  have h2 := le_trans (R.retract_quadratic_error_bound hpQ hpSmulMem l) (mul_le_mul' hSizeLe hSizeLe)
  have h3 := R.retract_quadratic_error_bound hQ hEnergy l
  have hmid : O.valuation (∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 (p • Q) i - R.e i - p * (R.normalizedRep2 Q i - R.e i))) ≤ γ * γ :=
    valuation_sum_mul_le O (R.point_mem_cone l) h1
  have hCoordEq : R.normalizedRep2 (R.energy (p • Q)) l - R.e l - p * (R.normalizedRep2 (R.energy Q) l - R.e l) =
      (R.normalizedRep2 (R.energy (p • Q)) l - R.e l - ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 (p • Q) i - R.e i)) +
      ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 (p • Q) i - R.e i - p * (R.normalizedRep2 Q i - R.e i)) -
      p * (R.normalizedRep2 (R.energy Q) l - R.e l - ∑ i, R.ratio_scalar_descends l i * (R.normalizedRep2 Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have hCoordVal : O.valuation (R.normalizedRep2 (R.energy (p • Q)) l - R.e l - p * (R.normalizedRep2 (R.energy Q) l - R.e l)) ≤ γ * γ := by
    rw [hCoordEq]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (valuation_mul_le_of_mem O (natCast_mem O p) h3)
  have hValMul : O.valuation ((p : S.E) * (R.normalizedRep2 (R.energy Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, hSizeEq]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt hCoordVal (hValMul ▸ hlt))
  rw [energySize, R.retract_nsmul_nsmul_eq hX hG p, ← hValMul, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.normalizedRep2 (R.energy (p • Q)) l - R.e l)) (Finset.mem_univ l)

end PolynomialRetraction

theorem eq_zero_of_finite_strict_descent {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (hDecrease2 : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have hNonzero : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (hDecrease2 j (hNonzero j (by omega))) (ih h (by omega))
      · subst h; exact hDecrease2 i (hNonzero i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (hNonzero i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem PolynomialRetraction.finite_bddAbove {S : ProductCompatibility} {O : ValuationSubring S.E} (R : PolynomialRetraction S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (hValLt17 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (hSegment2 : finiteValueGroupSegment O p I) : ∃ K : ℕ, ∀ (w : S.G.RationalPoint2 S.E) (a : ℕ), w ∈ R.G₀ → R.Small2 w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.act2 τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨hSegment2.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_nat_cast_le_one3 O t)) hValLt17
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.RationalPoint2 S.E := fun i => p ^ i • w with hLiftEq
  have hXMem : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.Small2 (X i) := fun i => (GaussianRayAgreement.Small2.shift_nsmul _ hw _).1
  have hXSucc : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [hLiftEq, pow_succ, smul_smul, mul_comm]
  have hActionMem : ∀ i, ∀ τ ∈ I, S.act2 τ (X i) - X i ∈ R.S₀ := fun i τ hTauMem => by
    simp only [hLiftEq, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ hTauMem) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, hLiftEq]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.energySize (X i) with hVDef
  have hn : ∀ i, R.energySize (R.n • X i) = R.energySize (X i) := fun i => R.retract_size_nsmul_eq_of_periodic (hXs i) (hXMem i) hj (hper i)
  have hVSucc : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.retract_size_double_nsmul_le (hXs i) (hXMem i) p
    rw [← hXSucc, hn (i + 1)] at h
    exact h
  have hVLt : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.energySize_le_size (hXs i) (hXMem i)) (hXs i).size_lt_one2
  have hDecrease2 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (hVSucc i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt hValLt17 (hVLt i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using hVSucc i) zero_le'
  have hVZero : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have hXZero : X i = 0 := by
      simp only [hLiftEq]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [hVDef, hXZero, R.retract_size_zero]
  have hpValNe : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hpValLe : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.le_retract_size_double_nsmul (hXs (i + k)) (hXMem (i + k)) p (hn (i + k)) ih.2
        rw [← hXSucc, hn (i + k + 1)] at hl
        refine ⟨fun hMem => ?_, lt_trans (hDecrease2 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (hMem ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact hpValNe h
        · exact ih.1 h
    exact (key a).1 (hVZero (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hpValLe i h0, (hVLt i).le, R.exists_fixedPoint_of_bounded_orbit I hI (hXs i) (hXMem i) (hActionMem i)⟩
  have hK := eq_zero_of_finite_strict_descent V _ hSegment2 hmem hDecrease2 hz
  set K := hSegment2.toFinset.card
  have hps := R.retract_small_and_size_le (hXs K) (hXMem K)
  have h0 : R.energy (X K) = 0 := GaussianRayAgreement.Small2.eq_zero_of_size_eq_zero _ hps.1 hK
  have h := (R.retract_has_and_sub_nsmul_mem (hXs K) (hXMem K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end ReductionTorsionBoundReduction

open ReductionTorsionBoundReduction in
theorem conclusion_of_comparison : ReductionTorsionBoundReduction := by
  intro hComp hSubdatum exists_retract hStabInput hSpecInput S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, hS0⟩ := hComp S (S.specialisationStabilizer P) (hSubdatum S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, heSpec⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := exists_retract S K P hP S₀ G₀ hS0 hG₀ o e he heSpec
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O hO hT p hp hValLt17 I hI hSegment2
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have heMem : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := hS0.2.1
  set indexG := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.specialisationStabilizer P)).index
  have hIndexNe : indexG ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hNsmulMem : ∀ x, indexG • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hNsmulS0 : ∀ x ∈ S.specialisationStabilizer P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.specialisationStabilizer P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := hS0.2.2.1 indexG hIndexNe s hs
    exact hNsmulMem s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have hnValNe : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (valuation_nat_cast_le_one3 O n) ((inv_le_one₀ (zero_lt_iff.2 hnValNe)).1 hinv)
  let C : GaussianRayAgreement S O :=
    { o, e, inChart := he, zeroEval := heSpec, integral := heMem, add := (hSpecInput S O hO).1 o e he heSpec heMem }
  let R : PolynomialRetraction S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, evalEq := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨hReduce, hK⟩ := R.finite_bddAbove hunit p hp hValLt17 I hI' hSegment2
  obtain ⟨H, H₁, -, hH₁, -⟩ := hStabInput S O hO
  refine ⟨n * p ^ hReduce * (n₀ * indexG), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ hIndexNe), ?_⟩
  intro u hu hcong hNotMem
  set w := (n₀ * indexG) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * indexG) • u = indexG • n₀ • u by rw [smul_smul, Nat.mul_comm indexG n₀]]
    exact hNsmulMem _
  have hus : R.Small2 u := GaussianRayAgreement.small_of_reduces_to_zero C hcong
  have hws : R.Small2 w := (GaussianRayAgreement.Small2.shift_nsmul _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', hNotDvd, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have hSmulPowZero : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * indexG) = (n₀ * indexG) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (hSpecInput S O hO).2 _ m' ((hH₁ _).1 hy) (valuation_natCast_eq_one_of_not_dvd O hp hValLt17 hNotDvd) hSmulPowZero
  have hActionW : ∀ τ ∈ I, S.act2 τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * indexG) • u = indexG • n₀ • u by rw [smul_smul, Nat.mul_comm indexG n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (hNsmulS0 _ (hNotMem τ hτ)) _
  have h := hK w a hwG hws hpa hActionW
  rw [show n * p ^ hReduce * (n₀ * indexG) = (n * p ^ hReduce) * (n₀ * indexG) from rfl, ← smul_smul]
  exact hS0.1 h

end ArithmeticResults.LogCotangent2
