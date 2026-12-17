/- Reading edition
Expands iterated partial derivatives using the inverse evaluation matrix and specializes
its entries to derive asymptotic restriction bounds for interpolation terms.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.S.SpecializationPipelineStatements
public import P.Arithmetic.K.KernelCorrectionMatrixIdentity
public import P.Consequences.D.DirectionalTaylorAndHankelDeterminants

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open NumberField Module Polynomial IntermediateField ArithmeticCore.V Finset

namespace InterpolationDerivativeRestriction

section HelperLemmas2

variable {R F : Type} [Field R] [Field F] (z : RationalPoint2 R F)

private theorem val_eq_hom_of_mem2 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_add5 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem2 z ha, val_eq_hom_of_mem2 z hb, val_eq_hom_of_mem2 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem val_mul15 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem2 z ha, val_eq_hom_of_mem2 z hb, val_eq_hom_of_mem2 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_neg2 {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_eq_hom_of_mem2 z ha, val_eq_hom_of_mem2 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem2 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem2 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem sum_mem_and_val_sum4 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using val_zero2 z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [val_add5 z hi' h'.1, h'.2]⟩

end HelperLemmas2

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def pullRestriction (z : RationalPoint2 R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : LeveledWeightedFiltration F M L) : LeveledWeightedFiltration R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [val_zero2]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [val_one2]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [val_neg2 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [val_add5 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [val_mul15 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section Lemmas8

private theorem iterate_derivation_sum {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem iterate_deriv_mul_const {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem inv_factorial_mem2 {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : LeveledWeightedFiltration R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type} [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))

private theorem right_partial_zero_on_left_field2 (l : M) {u : P.L} (hu : u ∈ P.sub2 (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.pdOnVars]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu hWitness => rw [map_add, hu, hWitness, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem iterate_pd_coord (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.pdOnVars, ↓reduceIte]

private theorem coord_deriv_parameter_eq_inv_entry (a j : 𝓑.Index2) :
    coordinateDerivation P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j := by
  simp only [coordinateDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.pdOnVars,
    Sum.inl.injEq, 𝓑.hTrans4, map_one]
  simp

private theorem iterate_partial_interpolation_sum (l : M) (j : 𝓑.Index2) (n : ℕ) :
    (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j := by
  rw [kernelCorrectionCoeff, iterate_derivation_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coord_deriv_parameter_eq_inv_entry, iterate_deriv_mul_const _ (right_partial_zero_on_left_field2 P l (TaylorHomAndHankelProperties.inverse_eval_matrix_mem_left_sub P a j)), coordinateValue,
    iterate_pd_coord]

end Lemmas8

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {y : K} {H : ℝ}
  {q : 𝓑.Index2 → points2 F K} {M : Type} [DecidableEq M] {x : M → points2 F K} {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)}
  {z : RationalPoint2 P.L F}

private theorem section_mem_point_ring (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (j : 𝓑.Index2) (b : 𝓑.Index2) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem mem_and_val_inverse_entry (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hN : IsAdmissiblePointFamily 𝓑 q) (hz : CompatibleSpecialization P z (Sum.elim q x))
    (a j : 𝓑.Index2) : (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j) = inverseEvaluationMatrix 𝓑 q a j := by
  have hm : ∀ j b, coordinateValue P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (section_mem_point_ring hPl j b)).1
  let N : Matrix 𝓑.Index2 𝓑.Index2 z.A := Matrix.of fun j b => ⟨coordinateValue P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => coordinateValue P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => residueValue (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨coordinateValue P (.inl j) b, hm j b⟩ = _
    rw [← val_eq_hom_of_mem2 z (hm j b)]
    exact (hz.mem (.inl j) _ (section_mem_point_ring hPl j b)).2
  have hValNeZero14 : z.φ N.det = (Matrix.of fun j b => residueValue (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have hDetMem : (N.det : P.L) ∈ z.A := N.det.2
  have hValDetNe : z.val (N.det : P.L) ≠ 0 := by
    rw [val_eq_hom_of_mem2 z hDetMem]
    exact hValNeZero14 ▸ hN.2.2
  have hDetNe : (N.det : P.L) ≠ 0 := fun h => hValDetNe (by rw [h, val_zero2])
  have hDetInvMem : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ hDetMem hValDetNe
  have hValDetInv : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ hDetNe]; exact val_one2 z
    rw [val_mul15 z hDetInvMem hDetMem, val_eq_hom_of_mem2 z hDetMem] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have hAdjMem : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem hDetInvMem hAdjMem, ?_⟩
  rw [val_mul15 z hDetInvMem hAdjMem, hValDetInv, val_eq_hom_of_mem2 z hAdjMem, inverseEvaluationMatrix, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem mem_of_eq_weight_of_le {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : LeveledWeightedFiltration R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem value_sum_mul_constants {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (hIntegralBasis2 : PlaceResidueProperties)
    (O : points2 F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    residueValue O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, residueValue O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (hIntegralBasis2 F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end InterpolationDerivativeRestriction

open InterpolationDerivativeRestriction in
theorem interpolation_derivative_bound : InterpolationDerivativeRestriction := by
  intro hIntegralBasis2 hSumSpec F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b hAbHyp
  classical
  let S' := pullRestriction z hz.const S
  change Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈ S'.V _ _ _
  have hIterDMem : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have hIterDBounded : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, hWitness⟩ := hz.mem (.inr l) _ (hIterDMem hf r)
    exact ⟨hA, by rw [hWitness]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, IsSpecialConstant 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((hIntegralBasis2 F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have hOneMemV : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := hIterDBounded hΓ.1 (r := 1) (by omega)
    simpa [𝓑.hTrans4] using h
  have hK : ∀ j, Φ.matrixValue (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (hIntegralBasis2 F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have hValNeZero14 : residueValue (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : residueKernelEntry 𝓑 e a b ∈ (q j).1 := by
      rw [residueKernelEntry, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ hValNeZero14)
    obtain ⟨hA, hWitness⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [hWitness]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have hPdIterMem : ∀ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [iterate_partial_interpolation_sum]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => hIterDMem (hΓ.2.2.1 a') n
    have hBasisIterMem : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = residueValue (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.Index2), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (hBasisIterMem a').1 (mem_and_val_inverse_entry hPl hN hz a' j).1
    obtain ⟨hsA, hsVal⟩ := sum_mem_and_val_sum4 z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [hsVal]
    have hIterExpand : (⇑𝓑.D)^[n] (dualEvaluationElement 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (inverseEvaluationMatrix 𝓑 q a' j) := by
      rw [dualEvaluationElement, iterate_derivation_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, iterate_deriv_mul_const _ (Derivation.map_algebraMap _ _)]
    have hValSumEq : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a' j) = residueValue (x l) ((⇑𝓑.D)^[n] (dualEvaluationElement 𝓑 q j)) := by
      rw [hIterExpand, value_sum_mul_constants hIntegralBasis2 (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [val_mul15 z (hBasisIterMem a').1 (mem_and_val_inverse_entry hPl hN hz a' j).1, (hBasisIterMem a').2, (mem_and_val_inverse_entry hPl hN hz a' j).2]
    rw [hValSumEq]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (ArithmeticCore.HankelDeterminantsAndCurves.kernel_correction_matrix_formula F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.matrixValue (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) * Φ.matrixValue (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.matrixValue (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) * Φ.matrixValue (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.matrixValue (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.Index2) := by
    rw [hΦ, iterate_pd_coord]
    exact mem_of_eq_weight_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ (hIterDBounded (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) hOneMemV)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) * Φ.matrixValue (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.Index2) := by
    have h := (hSumSpec P.L M L S').1 𝓑.Index2 univ
      (fun j => (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) * Φ.matrixValue (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.Index2)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => mem_of_eq_weight_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (hPdIterMem j) (hK j)) hOneMemV)
        rfl (by norm_num) le_rfl)
    exact mem_of_eq_weight_of_le S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := inv_factorial_mem2 S' (j := n) (by omega)
  exact mem_of_eq_weight_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end ArithmeticResults.Curves2
