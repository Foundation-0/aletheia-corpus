/- Reading edition
Proves that adjoining extra point coordinates preserves specialized Hankel polynomial
coefficients after linear substitution by tracking derivations and evaluation through a
common subring.
-/

module
public import P.Consequences.S.SpecializationPipelineStatements

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem val_of_mem2 {z : RationalPoint2 L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_coe (z : RationalPoint2 L F) (y : z.A) : z.val (y : L) = z.φ y := val_of_mem2 y.2

private theorem val_add4 {z : RationalPoint2 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_of_mem2 (z.A.add_mem ha hb), val_of_mem2 ha, val_of_mem2 hb, ← map_add]; rfl

private theorem val_mul10 {z : RationalPoint2 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_of_mem2 (z.A.mul_mem ha hb), val_of_mem2 ha, val_of_mem2 hb, ← map_mul]; rfl

private theorem val_neg2 {z : RationalPoint2 L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_of_mem2 (z.A.neg_mem ha), val_of_mem2 ha, ← map_neg]; rfl

private theorem val_zero2 (z : RationalPoint2 L F) : z.val 0 = 0 := by
  rw [val_of_mem2 z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem val_one2 (z : RationalPoint2 L F) : z.val 1 = 1 := by
  rw [val_of_mem2 z.A.one_mem, ← map_one z.φ]; rfl

private theorem val_inv7 {z : RationalPoint2 L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have haNe : a ≠ 0 := by rintro rfl; exact h0 (val_zero2 z)
  have h := val_mul10 ha ha'
  rw [mul_inv_cancel₀ haNe, val_one2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem val_det3 {ι : Type} [Fintype ι] [DecidableEq ι] (z : RationalPoint2 L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have hMatrixEq : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact val_of_mem2 (h i j)
  rw [hMatrixEq, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact val_coe z _

private theorem val_prod {ι : Type} [Fintype ι] (z : RationalPoint2 L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (val_coe z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_of_mem2 (h i)).symm

private def evaluationAgreementSubring (z : RationalPoint2 L F) (z' : RationalPoint2 L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, val_mul10 ha.2.1 hb.2.1, val_mul10 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, val_one2, val_one2]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, val_add4 ha.2.1 hb.2.1, val_add4 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, val_zero2, val_zero2]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, val_neg2 ha.2.1, val_neg2 ha.1, ha.2.2]⟩

private theorem mem_evaluation_agreement_subring {z : RationalPoint2 L F} {z' : RationalPoint2 L' F} {ψ : L →+* L'} {a : L} :
    a ∈ evaluationAgreementSubring z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem inv_mem_evaluation_agreement {z : RationalPoint2 L F} {z' : RationalPoint2 L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ evaluationAgreementSubring z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ evaluationAgreementSubring z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := mem_evaluation_agreement_subring.1 ha
  have hPsiNe : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have hzBound := hz a h1 h0
  have hzPrimeBound := hz' _ h2 hPsiNe
  refine mem_evaluation_agreement_subring.2 ⟨hzBound, by rw [map_inv₀]; exact hzPrimeBound, ?_⟩
  rw [map_inv₀, val_inv7 h2 hzPrimeBound hPsiNe, val_inv7 h1 hzBound h0, h3]

end Values

section Algebra

private theorem det_mem_subring2 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem inv_entry_mem_of_det_inv_mem {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem inv_map_matrix_apply {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem sum_smul_derivation_apply2 {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem deriv_mem_closure_of_generators {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem mem_map_range_iff_coeff_mem {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem segmentPoint_map {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    segmentPoint (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [segmentPoint]
  | add p r hp hr =>
    simp only [segmentPoint] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [segmentPoint] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem projectiveForm_coeff2 {L F A : Type} [Field L] [Field F] (z : RationalPoint2 L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (projectiveForm2 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [projectiveForm2, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, val_zero2]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {P' : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem evaluation_matrix_eq_map (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => coordinateValue P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => coordinateValue P (.inl j) b) := by
  ext j b
  simp [coordinateValue, hx]

private theorem coordinate_deriv_map (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.Index2) (g : P.L) :
    coordinateDerivation P' a (ψ g) = ψ (coordinateDerivation P a g) := by
  rw [coordinateDerivation, coordinateDerivation, sum_smul_derivation_apply2, sum_smul_derivation_apply2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, evaluation_matrix_eq_map ψ hx, inv_map_matrix_apply]

private theorem map_polynomial_deriv (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.Index2 P.L) :
    MvPolynomial.map ψ (directionalDerivation P p) = directionalDerivation P' (MvPolynomial.map ψ p) := by
  simp only [directionalDerivation, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, coordinate_deriv_map ψ hx hpd]

private theorem map_iterate_polynomial_deriv (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.Index2 P.L) :
    MvPolynomial.map ψ ((directionalDerivation P)^[m] p) = (directionalDerivation P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_polynomial_deriv ψ hx hpd]

private theorem map_taylor_term (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (taylorCoeff P f m) = taylorCoeff P' (ψ f) m := by
  rw [taylorCoeff, taylorCoeff, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, map_iterate_polynomial_deriv ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem map_parameter_difference_product (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (shiftedParameterProduct P e) = shiftedParameterProduct P' e := by
  simp [shiftedParameterProduct, map_prod, hx]

private theorem hankel_polynomial_eq_map (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    taylorHankelDet P' e D = MvPolynomial.map ψ (taylorHankelDet P e D) := by
  rw [taylorHankelDet, taylorHankelDet, shiftedHankelDet, shiftedHankelDet, RingHom.map_det, ← map_parameter_difference_product ψ hx, ← map_parameter_difference_product ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [map_taylor_term ψ hx hpd]

end Transport

section Branching
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {ι : Type}
  [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (q : 𝓑.Index2 → points2 F K)

private theorem mem_of_value_ne_zero {O : points2 F K} {f : K} (h : residueValue O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [residueValue, hf])

private def pointRingGenerators : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def pointSubring : Subring P.L := Subring.closure (pointRingGenerators P q)

private def localizedPointSubring : Subring P.L :=
  Subring.closure (pointRingGenerators P q ∪ {((Matrix.of fun j b => coordinateValue P (.inl j) b).det)⁻¹, (shiftedParameterProduct P 0)⁻¹})

variable {P q}

private theorem embedding_mem_point_subring {j : 𝓑.Index2} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ pointSubring P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem constant_mem_point_subring (c : F) : algebraMap F P.L c ∈ pointSubring P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem pointSubring_le_localizedPointSubring : pointSubring P q ≤ localizedPointSubring P q :=
  Subring.closure_mono Set.subset_union_left

private theorem evaluation_det_mem_point_subring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => coordinateValue P (.inl j) b).det ∈ pointSubring P q :=
  det_mem_subring2 _ _ fun j b => embedding_mem_point_subring (hs j b)

private theorem parameter_product_mem_point_subring (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : shiftedParameterProduct P e ∈ pointSubring P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (embedding_mem_point_subring (ht j))

private theorem partial_mem_point_subring (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.Index2) :
    ∀ g ∈ pointSubring P q, P.pd (.inl j) g ∈ pointSubring P q := by
  refine deriv_mem_closure_of_generators _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.pdOnVars]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact embedding_mem_point_subring (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem partialDerivative_mem_localizedPointSubring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.Index2) :
    ∀ g ∈ localizedPointSubring P q, P.pd (.inl j) g ∈ localizedPointSubring P q := by
  have key : ∀ u ∈ pointSubring P q, u⁻¹ ∈ localizedPointSubring P q → P.pd (.inl j) u⁻¹ ∈ localizedPointSubring P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (pointSubring_le_localizedPointSubring (partial_mem_point_subring hD j u hu))
  refine deriv_mem_closure_of_generators _ _ ?_
  rintro g (hg | hg)
  · exact pointSubring_le_localizedPointSubring (partial_mem_point_subring hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (evaluation_det_mem_point_subring hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (parameter_product_mem_point_subring ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem inv_entry_mem_localized_point_ring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.Index2) :
    (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j ∈ localizedPointSubring P q :=
  inv_entry_mem_of_det_inv_mem _ _ (fun j b => pointSubring_le_localizedPointSubring (embedding_mem_point_subring (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem coord_deriv_mem_localized_point_ring (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.Index2) {g : P.L} (hg : g ∈ localizedPointSubring P q) :
    coordinateDerivation P a g ∈ localizedPointSubring P q := by
  rw [coordinateDerivation, sum_smul_derivation_apply2]
  exact sum_mem fun j _ => mul_mem (inv_entry_mem_localized_point_ring hs a j) (partialDerivative_mem_localizedPointSubring hs ht hD j g hg)

private theorem polynomial_deriv_mem_map_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.Index2 P.L}
    (hp : p ∈ (MvPolynomial.map (localizedPointSubring P q).subtype).range) :
    directionalDerivation P p ∈ (MvPolynomial.map (localizedPointSubring P q).subtype).range := by
  have hc := (mem_map_range_iff_coeff_mem _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, coord_deriv_mem_localized_point_ring hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem taylorCoeff_mem_map_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ localizedPointSubring P q) (m : ℕ) :
    taylorCoeff P g m ∈ (MvPolynomial.map (localizedPointSubring P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ localizedPointSubring P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.Index2) (localizedPointSubring P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ localizedPointSubring P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact pointSubring_le_localizedPointSubring (constant_mem_point_subring _)
  rw [taylorCoeff, MvPolynomial.smul_eq_C_mul]
  have hIterMem : ∀ n, (directionalDerivation P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (localizedPointSubring P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact polynomial_deriv_mem_map_range hs ht hD ih
  exact mul_mem (hC _ hfac) (hIterMem m)

private theorem hankel_polynomial_mem_map_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    taylorHankelDet P e D ∈ (MvPolynomial.map (localizedPointSubring P q).subtype).range := by
  have hg : shiftedParameterProduct P e / shiftedParameterProduct P 0 ∈ localizedPointSubring P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (pointSubring_le_localizedPointSubring (parameter_product_mem_point_subring ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact det_mem_subring2 _ _ fun i j => taylorCoeff_mem_map_range hs ht hD hg _

end Branching

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {P' : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι')}
  {q : 𝓑.Index2 → points2 F K} {r : ι → points2 F K} {r' : ι' → points2 F K}
  {z : RationalPoint2 P.L F} {z' : RationalPoint2 P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem point_subring_le_agreement (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : CompatibleSpecialization P z (Sum.elim q r)) (hz' : CompatibleSpecialization P' z' (Sum.elim q r')) :
    pointSubring P q ≤ evaluationAgreementSubring z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine mem_evaluation_agreement_subring.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine mem_evaluation_agreement_subring.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem localized_point_subring_le_agreement (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : CompatibleSpecialization P z (Sum.elim q r)) (hz' : CompatibleSpecialization P' z' (Sum.elim q r')) (hN : IsAdmissiblePointFamily 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    localizedPointSubring P q ≤ evaluationAgreementSubring z z' ψ.toRingHom := by
  have hb := point_subring_le_agreement ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine inv_mem_evaluation_agreement hz.inv hz'.inv (hb (evaluation_det_mem_point_subring hs)) ?_
      rw [val_det3 z (Matrix.of fun j b => coordinateValue P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => coordinateValue P (.inl j) b) j b)) =
          Matrix.of fun j b => residueValue (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine inv_mem_evaluation_agreement hz.inv hz'.inv (hb (parameter_product_mem_point_subring ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [shiftedParameterProduct, val_prod z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, val_neg2 (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def extendEmptyRight (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem specialized_hankel_coeff_invariant : SpecializedHankelCoeffCompatibility := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' hPrel hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, hPsiMap, hPsiVal, -⟩ := hPrel F K 𝓑.D (𝓑.Index2 ⊕ Empty) (𝓑.Index2 ⊕ M) P P'
    (extendEmptyRight 𝓑.Index2 M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => hPsiMap (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => hPsiVal (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    mem_of_value_ne_zero (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := localized_point_subring_le_agreement ψ hx hz hz' hN hs ht
  obtain ⟨H₀, hH0⟩ := hankel_polynomial_mem_map_range hs ht hD e D (P := P)
  let psiRestrict : localizedPointSubring P q →+* z'.A :=
    (ψ.toRingHom.comp (localizedPointSubring P q).subtype).codRestrict z'.A
      fun g => (mem_evaluation_agreement_subring.1 (hle g.2)).2.1
  let w : M → 𝓑.Index2 → z'.A := fun i a => ⟨coordinateValue P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : taylorHankelDet P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map psiRestrict H₀) := by
    rw [hankel_polynomial_eq_map ψ.toRingHom hx hpd, ← hH0, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : segmentPoint (fun i => coordinateValue P' (.inr i)) (taylorHankelDet P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map psiRestrict H₀)) := by
    rw [hP']
    exact segmentPoint_map z'.A.subtype w _
  have hR : segmentPoint (fun i a => residueValue (x i) (𝓑.s a)) (projectiveForm2 z (taylorHankelDet P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map psiRestrict H₀)) := by
    rw [← segmentPoint_map z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← val_coe]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [projectiveForm_coeff2, ← hH0, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← val_coe]
      exact ((mem_evaluation_agreement_subring.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), val_coe _ _⟩

end ArithmeticResults.Curves2
