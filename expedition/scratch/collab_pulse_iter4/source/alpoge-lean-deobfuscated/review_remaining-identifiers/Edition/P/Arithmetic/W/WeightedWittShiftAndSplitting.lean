/- Reading edition
Develops weighted coefficient bounds for truncated Witt vectors and combines shifted
polynomial expansions with span estimates to establish the splitting result.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.C.ClearedWittPerturbationCoefficients
import P.Arithmetic.F.FilteredWittSubstitutionAndLocalBounds
import P.Arithmetic.W.WittMatrixAndSegmentFiltrationBounds
import P.Arithmetic.W.WittCoefficientBoundsUnderReduction
import P.Arithmetic.F.FilteredSpanReindexAndTerminalStage
import P.Arithmetic.W.WittTeichmullerAndTriangularWeights

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def weightedCoeffBound (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def Closed2 (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a → weightedCoeffBound Φ ω γ b →
    weightedCoeffBound Φ ω γ (a + b) ∧ weightedCoeffBound Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a → weightedCoeffBound Φ ω γ' b →
    weightedCoeffBound Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)}

private lemma weighted_coeff_bound_zero (γ : ℤ) : weightedCoeffBound (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma weightedCoeffBound.mono (hΦ : Monotone Φ) (ha : weightedCoeffBound Φ ω γ a) (h : γ' ≤ γ) :
    weightedCoeffBound Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma weightedCoeffBound.add (hC : Closed2 (p := p) Φ ω) (ha : weightedCoeffBound Φ ω γ a) (hb : weightedCoeffBound Φ ω γ b) :
    weightedCoeffBound Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma weightedCoeffBound.neg2 (hC : Closed2 (p := p) Φ ω) (ha : weightedCoeffBound Φ ω γ a) : weightedCoeffBound Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma weightedCoeffBound.mul_of_nonneg2 (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : weightedCoeffBound Φ ω γ a) (hb : weightedCoeffBound Φ ω γ' b) (h : 0 ≤ γ') : weightedCoeffBound Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma weightedCoeffBound.one_add_pow_sub_one (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : weightedCoeffBound Φ ω γ b) : ∀ a : ℕ, weightedCoeffBound Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact weighted_coeff_bound_zero γ
  | a + 1 => by
    have ih := weightedCoeffBound.one_add_pow_sub_one hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.mul_of_nonneg2 hC hΦ hb hγ).add hC hb)

private lemma weightedCoeffBound.range_sum_bound (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : weightedCoeffBound Φ ω γ b) :
    ∀ n : ℕ, weightedCoeffBound Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact weighted_coeff_bound_zero γ
  | n + 1 => by
    have ih := weightedCoeffBound.range_sum_bound hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.mul_of_nonneg2 hC hΦ (hb.neg2 hC) hγ).add hC (hb.neg2 hC)

private lemma weightedCoeffBound.power_expression_bound (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (CoordPolynomial S fun _ : κ => m + 1)} (hh : weightedCoeffBound Φ ω γ h) (e : ℤ)
    (n : ℕ) : weightedCoeffBound Φ ω γ (truncatedOneAddZPow p h e (n + 1) - 1) := by
  have hA := hh.one_add_pow_sub_one hC hΦ hγ e.toNat
  have hB := (hh.range_sum_bound hC hΦ hγ n).one_add_pow_sub_one hC hΦ hγ (-e).toNat
  have eq : truncatedOneAddZPow p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [truncatedOneAddZPow]
    ring
  rw [eq]
  exact hA.add hC ((hA.mul_of_nonneg2 hC hΦ hB hγ).add hC hB)

omit [Fact p.Prime] in
private lemma witt_variable_coeff_of_lt {o : κ} {j : ℕ} (hj : j < m + 1) :
    (wittVariables p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : CoordIndex fun _ : κ => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma weighted_coeff_bound_variable (hBase4 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : weightedCoeffBound Φ ω γ (wittVariables p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_variable_coeff_of_lt hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : CoordIndex fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using hBase4
  · exact zero_mem _

private lemma weighted_coeff_bound_map_const {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    weightedCoeffBound Φ ω γ (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section GaussianRayAgreement
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma mul_one_add_sub_self {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma weighted_perturbation_bound (hC : Closed2 (p := p) Φ ω) (hΦ : Monotone Φ) (hBase4 : (1 : S) ∈ Φ 0)
    {Γ xWeight uWeight : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (huWeightNonpos : uWeight ≤ 0)
    (hWeightNonneg17 : 0 ≤ Γ + uWeight) {x : CoordinateFamily p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, weightedCoeffBound Φ ω xWeight (WittVector.map C (x l))) (hu : weightedCoeffBound Φ ω uWeight (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    weightedCoeffBound Φ ω (xWeight + (Γ + uWeight))
      (rescaledWittFamily p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : weightedCoeffBound Φ ω Γ (wittVariables p (fun _ : Option ι => m + 1) S (some l)) := weighted_coeff_bound_variable hBase4 hω _
  have hh : weightedCoeffBound Φ ω (Γ + uWeight) ((δ : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * wittVariables p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact weighted_coeff_bound_zero _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (weighted_coeff_bound_variable hBase4 hω _)
  have hW := hh.power_expression_bound hC hΦ hWeightNonneg17 (e l) n
  rw [rescaledWittFamily, mul_one_add_sub_self]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.mul_of_nonneg2 hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end GaussianRayAgreement

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma shifted_eval_coeff_eq_sum (x : CoordinateFamily p ι S) (ζ : CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1))
    (Q : WittCoordinatePolynomial K (m + 1) ι) (J : WittMultiIndex fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (CoordPolynomial S fun _ : ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : CoordinateFamily p ι (CoordPolynomial S fun _ : ι => m + 1) :=
    CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) x + wittVariables p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have hCoeffMap : ∀ v : CoordIndex fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have hTruncMap : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          witt_variable_coeff_of_lt i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) hTruncMap
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : CoordIndex (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : WittCoordinatePolynomial K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact hCoeffMap v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma index_eq_weight {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : CoordIndex (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma index_weight_nonneg {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : WittMultiIndex fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : CoordIndex (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma nonneg_and_mem_of_conditional_mem {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma scaled_power_le_weight_bound {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem shifted_coefficient_estimate : RescaledActiveCoeffReduction := by
  intro hAssume2 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hBox15 hu₁ hSetAux
    J hIndexJ
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', haUnit, ha'⟩, hx, -⟩ := hBox15
  have hu1Eq : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [haUnit, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← hu1Eq] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, hBase4, hSLMul, -, -, -, -, -⟩ := hAssume2 p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
    rescaledWittFamily p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : rescaledWittJet p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have hShiftEq : rescaledWittFamily p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [rescaledWittJet, hShiftEq]
  rw [hP, shifted_eval_coeff_eq_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (CoordIndex fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have hWeightIndex : Finsupp.weight ω J = (index p m Γ J : ℤ) := (index_eq_weight (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast hIndexJ
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have hOneMem : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have hSuperMulOne : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨hSubData, hSubProp2, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hOneMem hSuperMulOne
  have hC₁ : Closed2 (p := p) Φ₁ ω := ⟨hSubData, hSubProp2⟩
  have hConstMem : ∀ s : WittVector p S, weightedCoeffBound Φ₁ ω 0 (WittVector.map C s) := fun s =>
    weighted_coeff_bound_map_const fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, weightedCoeffBound Φ₁ ω Γ (ζ l) := fun l =>
    (weighted_perturbation_bound hC₁ hΦ₁ hOneMem (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => hConstMem _) (hConstMem _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨hv1Left, -⟩ := nonneg_and_mem_of_conditional_mem hv₁ h0
  have hI := index_eq_weight (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at hv1Left
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have affine_height_le_projection_add_const : (shift p m x Q).coeff I ∈ 𝔅 := hSetAux I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else evalSpace p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have hOneMem2 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using hBase4
  have hSuperMulTwo : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact hSLMul _ _ y z hy hz
  obtain ⟨hSubData2, hSubProp, hSubRest⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ hOneMem2 hSuperMulTwo
  have hC₂ : Closed2 (p := p) Φ₂ ω := ⟨hSubData2, hSubProp⟩
  have hWittImp : ∀ s : WittVector p S, WittWeightBound p K (m + 1) w c s →
      weightedCoeffBound Φ₂ ω (-1) (WittVector.map C s) := fun s hs => weighted_coeff_bound_map_const fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (scaled_power_le_weight_bound hp) (hs j (by omega))
  have hζ₂ : ∀ l, weightedCoeffBound Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    weighted_perturbation_bound hC₂ hΦ₂ hOneMem2 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => hWittImp _ (hx l).1) (hWittImp _ ha') e hδ1 n l
  have hv₂ := hSubRest ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, hv2Right⟩ := nonneg_and_mem_of_conditional_mem hv₂ h0
  have hw₀ := index_weight_nonneg (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hWeightIneq : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul affine_height_le_projection_add_const (hmono hWeightIneq hv2Right)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

lemma ClearedDenominatorPerturbation.zero_coeff_power_product_mem_span (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : WittWeightBound p K (m + 1) w c u) (hu₁ : WittWeightBound p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      evalSpace p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := hAssume2 p K (m + 1) η S w
  have hNextStep := ClearedDenominatorPerturbation.pow_mem_evaluatedFiltration3 hAssume2 (m + 1) w (ClearedDenominatorPerturbation.coeff_zero_pow_mem_evaluated_filtration hAssume2 m c w hu) N
  have hDeltaMem : (δ : S) ∈ evalSpace p K (m + 1) w 0 := by
    have := ClearedDenominatorPerturbation.intCast_mem_evaluatedFiltration_zero hAssume2 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ hDeltaMem (ClearedDenominatorPerturbation.coeff_zero_pow_mem_evaluated_filtration hAssume2 m c w hu₁)
  have hrj := ClearedDenominatorPerturbation.pow_mem_evaluatedFiltration3 hAssume2 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at hNextStep
  refine hmono ?_ (hmul _ _ _ _ hNextStep hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem zero_coeff_span_estimate : RescaledCoeffDecompositionReduction := by
  intro hAssume2 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hBox15 hu1 affine_height_le_projection_add_const
    J hIndexJ
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hUField, hUx, -⟩ := hBox15
  obtain ⟨R, hRSpec, hR⟩ := hT
  have hDeltaBinary : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : WittWeightBound p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', hAPrimeEq⟩ := hUField
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (hAssume2 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set kcBound := rescaledWittJet p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with hFEq5
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hFEq5]
    simp [Polynomial.eval_finset_sum, ClearedDenominatorPerturbation.sum_zero_pow_eq_one (Nat.succ_pos B)]
  have key := ClearedDenominatorPerturbation.cleared_perturbation_quotient_eq (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ hDeltaBinary
  have hQuotRel := ClearedDenominatorPerturbation.coeff_zero_of_index_lt_bound (Ideal.Quotient.eq.mp key) hIndexJ
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at hQuotRel
  have hL := ClearedDenominatorPerturbation.scaled_eval_mul_coeff_bound hAssume2 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF kcBound J hIndexJ affine_height_le_projection_add_const
    (ClearedDenominatorPerturbation.zero_coeff_power_product_mem_span hAssume2 w u u₁ hUField.1 hu₁ hDeltaBinary)
  have hW := ClearedDenominatorPerturbation.cleared_evaluation_coeff_bound (b := B) (D := D) (θ := θ) hDeltaBinary R hRSpec u u' t y J
    (lt_of_le_of_lt (ClearedDenominatorPerturbation.pPowWeight_le_index hΓ J) hIndexJ)
  rw [hQuotRel] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * kcBound.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (ClearedDenominatorPerturbation.clearedEvaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (ClearedDenominatorPerturbation.clearedEvaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * kcBound.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((hAssume2 p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem split_component : RescaledChartAssembly := fun span sub lin =>
  combine_split_span_bounds span
    (assemble_linear_change_estimates span lin (weighted_rescaling_of_substitution sub)
        (pole_filtered_coefficient_estimate span sub (witt_unit_inverse_bound span sub)))
    (shifted_coefficient_estimate span sub) (zero_coeff_span_estimate span sub)

end ArithmeticCore.FixedDegree2
