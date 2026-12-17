/- Reading edition
Construct P and R with bounded weights. Control q modulo multiples of
the evaluation of P and bound the evaluated Frobenius remainder using
the given submodule times the evaluation space of degree (g + 2)¹².
-/

import P.Arithmetic.W.WittScalingAndHomogeneousClearing
import P.Vojta.W.WittFiltrationAndScaledRootExpansions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily gridCofactorSum)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction (frobeniusMap coeff_map_frobenius eval_witt_polynomial_specialize ev_coord_var_eq_frobenius_map mem_weight_at_most_of_le16)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields

private lemma growth_exponent_inequalities {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have hPow3Le8 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSixteenLe : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have hCoordUpdate3 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, hCoordUpdate3, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ hSixteenLe
    _ = (g + 2) ^ 12 := by ring

private lemma block_compatibility_ring_identity {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den cofactor5 evalConstraintExpr evQ : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (hInvEq9 : den * cofactor5 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (auxiliaryBlockCompatibility : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : evalConstraintExpr = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : evQ = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = evalConstraintExpr * (cof * x0 ^ A * cofactor5) + ∑ f, π f * (cof * x0 ^ A * cofactor5 * M * y f * n1 f ^ A * d * v f) ∧
      evalConstraintExpr - U * evQ =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have hProdOne : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have hSumEq : ∑ f, π f * (cof * x0 ^ A * cofactor5 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * cofactor5 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have hWeightedSumEq : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hSumEq, hWeightedSumEq]
  simp only [mul_assoc] at hsy hsg auxiliaryBlockCompatibility hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * cofactor5))) * hP - cof * (x0 ^ A * (cofactor5 * M)) * hsy +
      q * (cof * (x0 ^ A * (cofactor5 * M))) * h2 + q * cofactor5 * (∏ f, v f) * auxiliaryBlockCompatibility -
      q * (∏ f, b f) * (∏ f, v f) * hInvEq9 - q * hProdOne
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section WittSection3
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma frobenius_coeff_mem_filtration_of_bound (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y c w) :
    frobeniusMap p n S w ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y c := by
  have h := PeriodRepresentation.pow_mem_evaluated_filtration p (PrimeFieldClosure p) n y (hw 0 hn) (p ^ (n - 1))
  rw [coeff_map_frobenius]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma frobenius_coeff_map_mem_filtration_zero (w : WittVector p (PrimeFieldClosure p)) :
    frobeniusMap p n S (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y 0 := by
  rw [coeff_map_frobenius, WittVector.map_coeff, ← map_pow]
  exact PeriodRepresentation.algebraMap_mem_filtration p (PrimeFieldClosure p) n y _

omit [Algebra (PrimeFieldClosure p) S] in
private lemma frobenius_coeff_eval_params_vars {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    frobeniusMap p n S (evalParamsVars c z F) = eval₂ (Int.castRingHom S)
        (fun a => frobeniusMap p n S (Sum.elim c z a)) F := by
  rw [evalParamsVars, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma eval_mem_filtration_of_total_degree {σ : Type} (v : σ → S) (hWitness : ∀ a, v a ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (PrimeFieldClosure p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine PeriodRepresentation.sum_mem_filtration p (PrimeFieldClosure p) n y v (fun _ => 1) hWitness _ fun d hd => ?_
  have hDegLe : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast hDegLe

omit [CharP S p] in
private lemma prod_mem_evaluatedFiltration {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y c) :
    ∏ a ∈ s, f a ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PeriodRepresentation.one_mem_degree_zero p (PrimeFieldClosure p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert PeriodRepresentation.mul_mem_filtration p (PrimeFieldClosure p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end WittSection3

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem period_encoding_remainder_mem_filtration (hClearing : Lifts3.HomogeneousClearing) (𝒜 : IsBasis2 γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, QuotientRepresentation (𝒜.embedInterval j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → ResidueClosureWittVectors p) (c : γ → ResidueClosureWittVectors p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
    (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ) S) (E : WittVector p S)
    (hE : evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (∏ j, rename (boundaryIndexEmbed j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl)
      (specialize c' (rename (boundaryIndexEmbed l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (boundaryIndexEmbed j) (den j))))
    (t : ι → WittVector p S) (scale36 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (hInvEq10 : evalParamsVars (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t 𝒜.D * scale36 = 1)
    (hDs : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (evalParamsVars (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t 𝒜.D))
    (hExists29 : ∀ j f, ∃ v ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (evalParamsVars (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (submod : Submodule (PrimeFieldClosure p) S)
    (hq : ∀ f, q ∈ Submodule.span (PrimeFieldClosure p)
        {(scale36 * evalParamsVars (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n
          (fun i => scale36 * evalParamsVars (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.z j f i))
              k ⊔ submod) :
    ∃ P R : WittCoordinatePolynomial (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ),
      P ∈ weightAtMost p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ weightAtMost p _ _ 1 k' ∧
      R ∈ weightAtMost p _ _ 1 k' ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {ev (PrimeFieldClosure p) _ x P} * PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        submod * PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (PrimeFieldClosure p) _ x (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) n (.inr (j, .inr 0)) * R) ∈
        submod * PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have hMapC : ∀ a, WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' (some a)) =
      WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' none) * WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
  let blockVals : μ → GridBoundary ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ),
      evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (rename (boundaryIndexEmbed i) F)) = evalParamsVars cS (blockVals i) F := by
    intro i F
    rw [eval_witt_polynomial_specialize]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have hSumBound : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have hMulBound : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have hDenProd : (∏ i, evalParamsVars cS (blockVals i) (den i)) * E = 1 := by
    simpa only [hSumBound, map_prod, hspec] using hE
  set cofactor5 := E * ∏ i ∈ Finset.univ.erase j, evalParamsVars cS (blockVals i) (den i) with hProdEq7
  have hInvEq9 : evalParamsVars cS (blockVals j) (den j) * cofactor5 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => evalParamsVars cS (blockVals i) (den i))
      (Finset.mem_univ j)] at hDenProd
    linear_combination hDenProd
  have hw : ∀ l, x (.inr (j, l)) = cofactor5 * evalParamsVars cS (blockVals j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [hMulBound, hSumBound, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (evalParamsVars cS (blockVals j) (den j)) := IsUnit.of_mul_eq_one _ hInvEq9
  have hNumEq : ∀ l, evalParamsVars cS (blockVals j) (den j) * x (.inr (j, l)) = evalParamsVars cS (blockVals j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination evalParamsVars cS (blockVals j) (num j l) * hInvEq9
  obtain ⟨-, auxiliaryBlockCompatibility, hBlockBound⟩ := (hP j (WittVector p S) cS (blockVals j)).2 cc t 0 hMapC (fun l => hX l)
    (by simp [IsBasis2.embedInterval, evalCoeffPoly])
  obtain ⟨hz, hM⟩ := (hBlockBound hden (fun l => x (.inr (j, l)))).1 hNumEq
  simp only [IsBasis2.embedInterval, evalCoeffPoly, Polynomial.eval₂_C, pow_zero, mul_one] at auxiliaryBlockCompatibility hz hM
  have hR : ∀ f, ∃ coeffPoly6 ∈ weightAtMost p (fun _ : ζ => n) (PrimeFieldClosure p) 1 k, ∃ hRest20 ∈ submod,
      q = frobeniusMap p n S (scale36 * evalParamsVars cc t (𝒜.β j f)) *
        ev (PrimeFieldClosure p) _ (fun i => scale36 * evalParamsVars cc t (𝒜.z j f i)) coeffPoly6 + hRest20 := by
    intro f
    obtain ⟨a, ha, hRest20, hbMem, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨coeffPoly6, hyMem, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨coeffPoly6, hyMem, hRest20, hbMem, rfl⟩
  choose R hRMem11 π hπ hEq68 using hR
  obtain ⟨P, Q, hPWeight, hP1, hQLower, signBit⟩ := exists_weighted_cleared_jet_pair hClearing p n k hn j R hRMem11 τ (s j) (s' j) (hτ j)
  have hXSome : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (scale36 * evalParamsVars cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : evalParamsVars cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * evalParamsVars cc t (𝒜.z j f i) := hz f b i
    linear_combination scale36 * h1 - x (.inr (j, some (f, b, i))) * hInvEq10
  obtain ⟨liftVal, hLiftEq⟩ := signBit S x (fun f i => scale36 * evalParamsVars cc t (𝒜.z j f i)) hXSome
  choose v hWitness hvb using hExists29 j
  have hFrobDef : ∀ w : WittVector p S, frobeniusFirstCoeff p n w = frobeniusMap p n S w := fun _ => rfl
  simp only [hFrobDef] at liftVal hLiftEq
  have hFrobCompat := congrArg (frobeniusMap p n S) auxiliaryBlockCompatibility
  have hM' := congrArg (frobeniusMap p n S) hM
  simp only [gridCofactorSum, map_mul, map_pow, map_prod, map_sum, map_add] at hFrobCompat hM'
  simp only [GridBoundary.boundaryFactor, ite_true, ite_false, Bool.false_eq_true] at hFrobCompat hM'
  have hde : frobeniusMap p n S (evalParamsVars cc t 𝒜.D) * frobeniusMap p n S scale36 = 1 := by rw [← map_mul, hInvEq10, map_one]
  have hFrobInv : frobeniusMap p n S (evalParamsVars cS (blockVals j) (den j)) * frobeniusMap p n S cofactor5 = 1 := by
    rw [← map_mul, hInvEq9, map_one]
  obtain ⟨hRingEq, hRingBound⟩ := block_compatibility_ring_identity (A := n * k) (q := q) (d := frobeniusMap p n S (evalParamsVars cc t 𝒜.D))
    (e := frobeniusMap p n S scale36) (M := frobeniusMap p n S (x (.inl (.inr (j, .inr 1)))))
    (U := frobeniusMap p n S (x (.inl (.inr (j, .inr 0))))) (mu := frobeniusMap p n S (x (.inr (j, none))))
    (cof := frobeniusMap p n S (evalParamsVars cS (blockVals j) (cof j))) (x0 := frobeniusMap p n S (x (.inl (.inl none))))
    (den := frobeniusMap p n S (evalParamsVars cS (blockVals j) (den j))) (cofactor5 := frobeniusMap p n S cofactor5)
    (evalConstraintExpr := ev (PrimeFieldClosure p) _ x P) (evQ := ev (PrimeFieldClosure p) _ x Q)
    (y := fun f => frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => frobeniusMap p n S (evalParamsVars cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (PrimeFieldClosure p) _ (fun i => scale36 * evalParamsVars cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb hFrobInv (fun f => by rw [hEq68 f, map_mul]) hFrobCompat hM' liftVal hLiftEq
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, frobeniusMap p n S (x (.inl l)) ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y 1 := fun l =>
    frobenius_coeff_mem_filtration_of_bound y hn (PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y (some l))
  have hEMem : frobeniusMap p n S E ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y 1 :=
    frobenius_coeff_mem_filtration_of_bound y hn (PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y none)
  have hEvalMem : ∀ i (F : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ), F.totalDegree ≤ g →
      frobeniusMap p n S (evalParamsVars cS (blockVals i) F) ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y g := by
    intro i F hF
    rw [frobenius_coeff_eval_params_vars]
    refine eval_mem_filtration_of_total_degree y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y zero_le_one (frobenius_coeff_map_mem_filtration_zero y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have hAuxMem : frobeniusMap p n S cofactor5 ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (1 + card μ * g) := by
    rw [hProdEq7, map_mul, map_prod]
    refine PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y ?_ (PeriodRepresentation.mul_mem_filtration p (PrimeFieldClosure p) n y hEMem
      (prod_mem_evaluatedFiltration y _ _ fun i _ => hEvalMem i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, hUpperBound, h12, hCoordUpdate3, hFinalBound⟩ :=
    growth_exponent_inequalities (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have hSumLe : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have hTwoAddLe : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast hUpperBound
  have hPowSumLe : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have hPow3LeK : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast hCoordUpdate3
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast hFinalBound
  have hNKNonneg : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y a)
    (hw : w ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y b) => PeriodRepresentation.mul_mem_filtration p (PrimeFieldClosure p) n y hu hw
  have hCoordMem := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    PeriodRepresentation.pow_mem_evaluated_filtration p (PrimeFieldClosure p) n y (hgen l) (n * k)
  have hd : frobeniusMap p n S (evalParamsVars cc t 𝒜.D) ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((g + 2) ^ 8 : ℕ) :=
    frobenius_coeff_mem_filtration_of_bound y hn hDs
  have ho : frobeniusMap p n S (evalParamsVars cS (blockVals j) (cof j)) * frobeniusMap p n S
      (x (.inl (.inl none))) ^ (n * k) *
      frobeniusMap p n S cofactor5 ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (hEvalMem j _ (hb j).2.1.1) (hCoordMem _)) hAuxMem)
  have hNoneMem : frobeniusMap p n S (x (.inr (j, none))) ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul hAuxMem (hEvalMem j _ ((hb j).2.2 none).1))
  have hMulMem : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), frobeniusMap p n S (x (.inl a)) *
      frobeniusMap p n S (x (.inl b)) * frobeniusMap p n S (x (.inl c)) ^ (n * k) ∈
        PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (hCoordMem c))
  have hxb : ev (PrimeFieldClosure p) _ x (leftVariableFrobeniusPower p (PrimeFieldClosure p) n (.inr (j, .inr 0))) =
      frobeniusMap p n S (x (.inl (.inr (j, .inr 0)))) :=
    ev_coord_var_eq_frobenius_map hn x _
  refine ⟨P, Q, hPWeight, mem_weight_at_most_of_le16 hP1 rk, mem_weight_at_most_of_le16 hQLower rk, ?_, ?_⟩
  · rw [hRingEq]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono hPow3LeK ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (hMulMem (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (hWitness f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, hRingBound]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := hMulMem (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := hMulMem (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) hNoneMem) (hgen (.inr (j, .inl (f, 2)))))
      (hCoordMem (.inr (j, .inl (f, 1))))
    have h5 : frobeniusMap p n S (x (.inl (.inr (j, .inr 1)))) * frobeniusMap p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        frobeniusMap p n S (x (.inl (.inr (j, .inr 0)))) * frobeniusMap p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        frobeniusMap p n S (x (.inl (.inr (j, .inr 0)))) * frobeniusMap p n S (x (.inr (j, none))) *
          frobeniusMap p n S (x (.inl (.inr (j, .inl (f, 2))))) * frobeniusMap p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (hWitness f)) h5)

end ArithmeticCore.FixedDegree2
