/- Reading edition
Bounds positive filtered spans under common Witt scaling and uses homogeneous clearing to
construct weighted polynomials representing sums of scaled jet evaluations.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.Arithmetic.C.ClearedWittTaylorVanishing
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V

section Setup10
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def evaluatedExactWeight2 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (exactWeight p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem evaluated_exact_weight_mul_le (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    evaluatedExactWeight2 p K n r w * evaluatedExactWeight2 p K n r w' ≤ evaluatedExactWeight2 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, weightedHomog_mul_mem hP hQ, by simp⟩

private theorem one_mem_exact_weight_mul_filtration (hL : PeriodRepresentation.weightedSpanLawsStatement) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ evaluatedExactWeight2 p K n r 0 * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact ArithmeticCore.UniformSelection.IsSplitGadget.C_mem_exact_weight_zero2 1 1

private theorem mul_mem_exact_weight_mul_filtration (hL : PeriodRepresentation.weightedSpanLawsStatement) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ evaluatedExactWeight2 p K n r w * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) w)
    (ht : t ∈ evaluatedExactWeight2 p K n r w' * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) w') :
    s * t ∈ evaluatedExactWeight2 p K n r (w + w') * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (evaluated_exact_weight_mul_le n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem pow_mem_exact_weight_mul_filtration (hL : PeriodRepresentation.weightedSpanLawsStatement) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ evaluatedExactWeight2 p K n r w * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ evaluatedExactWeight2 p K n r (e * w) * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using one_mem_exact_weight_mul_filtration hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := mul_mem_exact_weight_mul_filtration hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem witt_family_coeff_eq (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((wittVariables p (fun _ : κ => m + 1) (UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (wittVariables p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (wittVariables p (fun _ : κ => m + 1) (UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [wittVariables, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : CoordIndex fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (wittVariables p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [wittVariables, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : CoordIndex (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : CoordIndex fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine WittAuxiliary.truncate_eq_iff_coeff.1 ?_ j hj
  rw [map_mul, map_mul, WittAuxiliary.truncate_eq_iff_coeff.2 hY, WittAuxiliary.truncate_eq_iff_coeff.2 hU]

omit [CharP K p] in
private theorem coeff_mul_mem {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ evaluatedExactWeight2 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have hCoeffMem : ∀ k < m + 1, (wittVariables p (fun _ : Unit => m + 1) K ()).coeff k ∈
      weightAtMost p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [wittVariables, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
    rw [mem_exactWeight_iff.1 (ArithmeticCore.UniformSelection.IsSplitGadget.X_mem_exactWeight (p := p) (K := K) _) a ha]
    simp only [coordWeight]
    ring
  have h1 := (ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_coeffwise_degree_zero (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (ArithmeticCore.UniformSelection.IsSplitGadget.map_C_coeffwise_degree_one m (CoordIndex fun _ : κ => m + 1) 1 1 _ hCoeffMem) j hj'
  have h2 := (ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_exact_degree_one (p := p) (K := UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K (m + 1) Unit)
      (m + 1) m i).mul
    (ArithmeticCore.UniformSelection.IsSplitGadget.map_C_exact_degree_zero (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (wittVariables p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [ArithmeticCore.UniformSelection.IsSplitGadget.mem_exact_weight_filtration, e2] at h2
  have hSpecEq := ArithmeticCore.UniformSelection.IsSplitGadget.mem_coeffwise_weight_at_most.1 h1
  rw [e1] at hSpecEq
  rw [witt_family_coeff_eq (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, mem_exactWeight_iff.2 fun b hb => ?_, ?_⟩
      ⟨_, hSpecEq a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_exactWeight_iff.1 h2 a ha
  · change MvPolynomial.aeval (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem ev_monomial_mul_mem (hL : PeriodRepresentation.weightedSpanLawsStatement) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : WittMultiIndex fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      evaluatedExactWeight2 p K n r (indexWeight p 1 a) * PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) (indexWeight p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [indexWeight] using one_mem_exact_weight_mul_filtration hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have hEvMonomial : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := mul_mem_exact_weight_mul_filtration hL n r u (pow_mem_exact_weight_mul_filtration hL n r u (coeff_mul_mem r u v.1.1 v.2) e) ih
    rw [hEvMonomial]
    have hd : indexWeight p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + indexWeight p 1 f := by
      simp [indexWeight, Finsupp.weight_single, coordWeight]
    rwa [hd]

end Setup10

theorem span_mul_le (hL : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : PeriodRepresentation.WittWeightBound p K n x c u) (k : ℕ) :
    positiveFilteredSpan p K n k (fun i => r i * u) ≤
        positiveFilteredSpan p K n k r * PeriodRepresentation.evalSpace p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      PeriodRepresentation.evalSpace p K n (fun _ : Unit => u) d ≤ PeriodRepresentation.evalSpace p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → evaluatedExactWeight2 p K n r d ≤ positiveFilteredSpan p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨mem_weightAtLeast_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩
    · rw [mem_exactWeight_iff.1 hP a ha]; exact h1
    · rw [mem_exactWeight_iff.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have hMemA := mem_weightAtLeast_iff.1 hP.1 a ha
  have hWeightB := mem_weightAtMost_iff.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ hMemA hWeightB) (hB _ hWeightB) (ev_monomial_mul_mem hL r u a))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction (coordVar ev_coord_var_eq_frobenius_map coord_var_mem_weight_at_most coord_var_mem_weight_at_most_one2
  mem_weight_at_most_of_le16 mem_weight_at_most_of_exact_weight3)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def frobeniusFirstCoeff (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)

private def clearingVariableEmbedding (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem clearing_variable_embedding_injective (j : μ) (f : φ) (b : Bool) :
    Function.Injective (clearingVariableEmbedding (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [clearingVariableEmbedding]

private def boundaryCorrection (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → WittCoordinatePolynomial (PrimeFieldClosure p) n (Option ζ)) :
    WittCoordinatePolynomial (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ) :=
  ∑ f, coordVar p (PrimeFieldClosure p) n (.inl (.inr (j, .inl (f, c)))) * pull p (PrimeFieldClosure p) n
      (clearingVariableEmbedding j f b) (R' f)

theorem exists_weighted_cleared_jet_pair (hClearing : Lifts3.HomogeneousClearing) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → WittCoordinatePolynomial (PrimeFieldClosure p) n ζ) (hR : ∀ f, R f ∈ weightAtMost p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : WittCoordinatePolynomial (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ),
      P ∈ weightAtMost p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weightAtMost p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weightAtMost p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p] (x : CoordinateFamily p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (PrimeFieldClosure p) _ x P = frobeniusFirstCoeff p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 2))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) ∧
        ev (PrimeFieldClosure p) _ x Q = ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 3))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) +
          frobeniusFirstCoeff p n (x (.inr (j, none))) * ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 2))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
  have hpf : HasInjectivePullbackProperties p (PrimeFieldClosure p) n := ArithmeticCore.UniformSelection.IsSplitGadget.split_gadget_property_all_levels p (PrimeFieldClosure p) n
  choose R' hR' using fun f => hClearing p (PrimeFieldClosure p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullWeight : ∀ f b, pull p (PrimeFieldClosure p) n (clearingVariableEmbedding (ι := ι) j f b) (R' f) ∈ weightAtMost p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (clearing_variable_embedding_injective j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' f).1)
  have hWeightBound : ∀ c b, boundaryCorrection (ι := ι) p n j c b R' ∈ weightAtMost p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullWeight f b)
  have hPullTrue : ∀ f, pull p (PrimeFieldClosure p) n (clearingVariableEmbedding (ι := ι) j f true) (R' f) ∈
      weightAtMost p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (clearing_variable_embedding_injective j f true)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => simpa [clearingVariableEmbedding] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have hCharUniv : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (PrimeFieldClosure p) _ x (pull p (PrimeFieldClosure p) n (clearingVariableEmbedding j f b) (R' f)) =
        frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (clearing_variable_embedding_injective j f b)).2.2.1 S x]
    have he : x ∘ clearingVariableEmbedding j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [clearingVariableEmbedding]
      | some i => simp only [Function.comp_apply, clearingVariableEmbedding, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have hCharUniv2 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × ExceptionalFamily ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (PrimeFieldClosure p) _ x (boundaryCorrection p n j c b R') = ∑ f,
          frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, c))))) *
        frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [boundaryCorrection, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn, hCharUniv S x Z hx, mul_assoc]
    rfl
  refine ⟨coordVar p (PrimeFieldClosure p) n (.inl (.inr (j, .inr 1))) * boundaryCorrection p n j 2 true R',
    boundaryCorrection p n j 3 false R' + coordVar p (PrimeFieldClosure p) n (.inr (j, none)) * boundaryCorrection p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le16 (coord_var_mem_weight_at_most hn τ _) (hτ.2 f).2.1) (hPullTrue f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hWeightBound 2 true)) (by push_cast; linarith)
  · exact add_mem (mem_weight_at_most_of_le16 (hWeightBound 3 false) (by push_cast; linarith))
      (mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hWeightBound 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := hCharUniv2 S x Z hx 2 true
    have h0 := hCharUniv2 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, ev_coord_var_eq_frobenius_map hn, h1]
      rfl
    · rw [map_add, map_mul, ev_coord_var_eq_frobenius_map hn, h1, h0]
      rfl

end ArithmeticCore.FixedDegree2

end
