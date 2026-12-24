/- Reading edition
Constructs a derivation-stable subring containing Taylor and Hankel coefficients and
proves their specialized Hankel coefficients have nonarchimedean absolute value at most
one under the stated hypotheses.
-/

module
public import P.Consequences.C.CurvePointIntegralityReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section Ball
variable {F : Type} [Field F]

private def absoluteValueUnitBall2 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem abs_factorial_eq_one_of_le2 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section CommRingLemmas2
variable {A : Type} [CommRing A]

private theorem det_mem_subring {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem adjugate_entry_mem_subring {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_subring S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem derivation_mem_subring_closure {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def polynomialSubring {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem mem_polynomial_subring_iff {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ polynomialSubring S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold polynomialSubring
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem monomial_mem_polynomial_subring {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ polynomialSubring (σ := σ) S :=
  (mem_polynomial_subring_iff S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end CommRingLemmas2

section Point
variable {F L : Type} [Field F] [Field L]

private theorem val_zero3 (z : RationalPoint2 L F) : z.val 0 = 0 := by
  unfold RationalPoint2.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem val_coe_eq_map (z : RationalPoint2 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold RationalPoint2.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem projectiveForm_coeff {σ : Type} (z : RationalPoint2 L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (projectiveForm2 z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [projectiveForm2, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, val_zero3]

private theorem val_sub2 (z : RationalPoint2 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := val_coe_eq_map z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← val_coe_eq_map z ⟨a, ha⟩, ← val_coe_eq_map z ⟨b, hb⟩] at this
  exact this

private theorem val_nat_cast (z : RationalPoint2 L F) (n : ℕ) : z.val (n : L) = n := by
  have := val_coe_eq_map z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem inv_mem_and_val_inv (z : RationalPoint2 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (val_zero3 z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← val_coe_eq_map z ⟨a⁻¹, hi⟩, ← val_coe_eq_map z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem det_mem_and_val_det {n : Type} [Fintype n] [DecidableEq n] (z : RationalPoint2 L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hMEq : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [hMEq, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [val_coe_eq_map, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (val_coe_eq_map z (M₀ i j)).symm

private def specializationUnitBall (z : RationalPoint2 L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((absoluteValueUnitBall2 w hw).comap z.φ).map z.A.subtype

private theorem mem_specialization_unit_ball (z : RationalPoint2 L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ specializationUnitBall z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← val_coe_eq_map]; exact h, rfl⟩

private theorem abs_val_le_one_of_mem_unit_ball (z : RationalPoint2 L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ specializationUnitBall z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [val_coe_eq_map]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}

private def basisPointGenerators (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def taylorRingGenerators (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ) : Set P.L :=
  basisPointGenerators P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.Index2, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => coordinateValue P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem partial_deriv_left_embedding (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (i j : 𝓑.Index2) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.pdOnVars]
  simp only [Sum.inl.injEq]

private theorem partial_deriv_mem_base_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (i : 𝓑.Index2) :
    ∀ a ∈ Subring.closure (basisPointGenerators P), P.pd (.inl i) a ∈ Subring.closure (basisPointGenerators P) := by
  refine derivation_mem_subring_closure _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [partial_deriv_left_embedding]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [partial_deriv_left_embedding]
    split_ifs
    · rw [𝓑.hTrans4, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem eval_det_mem_base_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) :
    (Matrix.of fun j b => coordinateValue P (.inl j) b).det ∈ Subring.closure (basisPointGenerators P) :=
  det_mem_subring _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem partial_deriv_mem_taylor_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ) (i : 𝓑.Index2) :
    ∀ a ∈ Subring.closure (taylorRingGenerators P L),
      P.pd (.inl i) a ∈ Subring.closure (taylorRingGenerators P L) := by
  have hsub : Subring.closure (basisPointGenerators P) ≤ Subring.closure (taylorRingGenerators P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine derivation_mem_subring_closure _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (partial_deriv_mem_base_closure P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (taylorRingGenerators P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (taylorRingGenerators P L) :=
      hsub (partial_deriv_mem_base_closure P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => coordinateValue P (.inl j) b).det)⁻¹ ∈ Subring.closure (taylorRingGenerators P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (partial_deriv_mem_base_closure P i _ (eval_det_mem_base_closure P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}

private theorem coordinateDerivation_mem_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ) (a : 𝓑.Index2) {r : P.L}
    (hr : r ∈ Subring.closure (taylorRingGenerators P L)) : coordinateDerivation P a r ∈ Subring.closure (taylorRingGenerators P L) := by
  have hsub : Subring.closure (basisPointGenerators P) ≤ Subring.closure (taylorRingGenerators P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold coordinateDerivation
  have happ : ∀ (s : Finset 𝓑.Index2) (f : 𝓑.Index2 → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (partial_deriv_mem_taylor_closure P L j r hr)
  have hWitness : ∀ j b, (Matrix.of fun j b => coordinateValue P (.inl j) b) j b ∈ Subring.closure (basisPointGenerators P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ basisPointGenerators P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact adjugate_entry_mem_subring _ _ hWitness _ _

private theorem directionalDerivation_mem_polynomialSubring (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.Index2 P.L} (hp : p ∈ polynomialSubring (Subring.closure (taylorRingGenerators P L))) :
    directionalDerivation P p ∈ polynomialSubring (Subring.closure (taylorRingGenerators P L)) := by
  unfold directionalDerivation
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact monomial_mem_polynomial_subring _ _ (one_mem _)
  · exact monomial_mem_polynomial_subring _ _ (coordinateDerivation_mem_closure P L a ((mem_polynomial_subring_iff _ _).1 hp β))

private theorem taylorCoeff_mem_polynomialSubring (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (taylorRingGenerators P L)) {m : ℕ} (hm : m ≤ L) :
    taylorCoeff P f m ∈ polynomialSubring (Subring.closure (taylorRingGenerators P L)) := by
  unfold taylorCoeff
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact monomial_mem_polynomial_subring _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact monomial_mem_polynomial_subring _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact directionalDerivation_mem_polynomialSubring P L (ih (by omega))

private theorem shifted_ratio_mem_taylor_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L : ℕ) (e : ℕ) :
    shiftedParameterProduct P e / shiftedParameterProduct P 0 ∈ Subring.closure (taylorRingGenerators P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (taylorRingGenerators P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold shiftedParameterProduct
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem hankel_coeff_mem_taylor_closure (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.Index2 →₀ ℕ) :
    (taylorHankelDet P e D).coeff β ∈ Subring.closure (taylorRingGenerators P L) := by
  refine (mem_polynomial_subring_iff _ _).1 ?_ β
  unfold taylorHankelDet shiftedHankelDet
  refine det_mem_subring _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact taylorCoeff_mem_polynomialSubring P L (shifted_ratio_mem_taylor_closure P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem iterated_basis_deriv_mem_point {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : IntegralBasisData F K} {y : K} {H : ℝ} {O : points2 F K} (hO : IsGoodPoint 𝓑 y H O) (b : 𝓑.Index2)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem nonarch_hankel_coeff_le_one : LocalHankelCoefficientIntegrality := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL hValBound hvt hinv hDetLe e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = residueValue (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hsMem : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => iterated_basis_deriv_mem_point (hPl j) b 0
  have hgen : taylorRingGenerators P L ⊆ specializationUnitBall z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (iterated_basis_deriv_mem_point (hPl j) b k)
      exact mem_specialization_unit_ball z hw h1 (h2 ▸ hValBound j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact mem_specialization_unit_ball z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have hWitness : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - residueValue (q j) 𝓑.t := by
        rw [val_sub2 z (natCast_mem _ _) h1, val_nat_cast, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [hWitness]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := inv_mem_and_val_inv z hE.inv hs h0
      exact mem_specialization_unit_ball z hw h3 (by rw [h4, hWitness]; exact hinv j c hc)
    · have hEntryMem : ∀ j b, (Matrix.of fun j b => coordinateValue P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (hsMem j b)).1
      obtain ⟨hDetMem, hValDet⟩ := det_mem_and_val_det z _ hEntryMem
      have hMapVal : (Matrix.of fun j b => coordinateValue P (.inl j) b).map z.val =
          Matrix.of fun j b => residueValue (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, coordinateValue]
        exact (hmem j _ (hsMem j b)).2
      rw [hMapVal] at hValDet
      have h0 : z.val (Matrix.of fun j b => coordinateValue P (.inl j) b).det ≠ 0 := by
        rw [hValDet]; exact hN.2.2
      obtain ⟨h3, h4⟩ := inv_mem_and_val_inv z hE.inv hDetMem h0
      exact mem_specialization_unit_ball z hw h3 (by rw [h4, hValDet]; exact hDetLe)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [val_nat_cast]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := inv_mem_and_val_inv z hE.inv h1 h0
      refine mem_specialization_unit_ball z hw h3 ?_
      rw [h4, val_nat_cast, map_inv₀, abs_factorial_eq_one_of_le2 w hw hL hn, inv_one]
  rw [projectiveForm_coeff]
  exact abs_val_le_one_of_mem_unit_ball z hw
    ((Subring.closure_le.2 hgen) (hankel_coeff_mem_taylor_closure P L e hD β))

end ArithmeticResults.Curves2
