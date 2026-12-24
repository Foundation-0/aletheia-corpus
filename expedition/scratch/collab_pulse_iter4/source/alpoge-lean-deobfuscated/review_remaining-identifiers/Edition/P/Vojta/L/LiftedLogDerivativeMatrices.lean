/- Reading edition
Transfers nonsingular logarithmic derivative matrices along a differential extension,
proving lifted determinants stay nonzero, prescribed log derivatives are attainable, and
derivations killing generators and constants vanish.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

private theorem val_eq_phi_of_mem5 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, hx]

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_phi_of_mem5 z hx, val_eq_phi_of_mem5 z hy, val_eq_phi_of_mem5 z (add_mem hx hy), ← map_add]
  rfl

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem5 z hx, val_eq_phi_of_mem5 z hy, val_eq_phi_of_mem5 z (mul_mem hx hy), ← map_mul]
  rfl

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem5 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem5 z z.A.one_mem]
  exact map_one z.φ

theorem val_sum_of_mem2 {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mem_and_val_add z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem val_inv_of_val_ne_zero {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (val_zero2 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← mem_and_val_mul z hx hx', mul_inv_cancel₀ hx0, val_one2 z]
end Values

private theorem div_mem_and_val_div (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [mem_and_val_mul _ hx hy', val_inv_of_val_ne_zero _ hy hy' h]⟩

private theorem sum_smul_derivation_apply5 {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.Extension3 𝒢')

theorem embedding_mem_and_val {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem log_deriv_mem_and_val_eq_div (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v) (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  div_mem_and_val_div 𝒢 ((hGermBasic ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (hWitness.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem lifted_logDeriv_matrix_eq_map (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem logDeriv_matrix_det_ne_zero (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hDetNe47 : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => log_deriv_mem_and_val_eq_div f v hGermBasic hR hWitness hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [ratioMinorMatrix, Germ.derivationEvalMatrix, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← val_eq_phi_of_mem5 _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply hDetNe47
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem lifted_logDeriv_matrix_det_ne_zero (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v) (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hDetNe47 : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [lifted_logDeriv_matrix_eq_map ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (logDeriv_matrix_det_ne_zero f I v hGermBasic hR hWitness hf hDetNe47)

omit [Fintype ι] in
private theorem logDerivPairing_eq_mulVec (g : Fin r → 𝒢'.K) (k : Fin r) :
    logDerivPairing (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [logDerivPairing, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem lifted_pairing_mem_and_val (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v) (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    logDerivPairing (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (logDerivPairing (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => log_deriv_mem_and_val_eq_div f v hGermBasic hR hWitness hf a (I b)
  have heq : logDerivPairing (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [logDerivPairing, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (embedding_mem_and_val ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [val_sum_of_mem2 _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, ratioMinorMatrix, Germ.derivationEvalMatrix, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mem_and_val_mul _ (hg b) (embedding_mem_and_val ε (hm b).1).1, (embedding_mem_and_val ε (hm b).1).2, (hm b).2, mul_comm]

theorem exists_derivation_with_logDerivs (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hDetNe47 : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDetNeZero4 : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_logDeriv_matrix_det_ne_zero ε f I v v' hGermBasic hR hWitness hf hlift hDetNe47)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hDetNeZero4, Matrix.vecMul_one]
  rw [← hc, sum_smul_derivation_apply5, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem pairing_injective_on_lifted (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hDetNe47 : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, logDerivPairing (ε.j ∘ f ∘ I) γ (v' (.inl a)) = logDerivPairing (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDetNeZero4 : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_logDeriv_matrix_det_ne_zero ε f I v v' hGermBasic hR hWitness hf hlift hDetNe47)
  have hMulEq : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← logDerivPairing_eq_mulVec ε f I v', ← logDerivPairing_eq_mulVec ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDetNeZero4, Matrix.one_mulVec]
    _ = g := by rw [hMulEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDetNeZero4, Matrix.one_mulVec]

theorem derivation_eq_zero_of_kills_generators (hGermBasic : GermBasicProperties) (hR : 𝒢.Admissible4 a X L 2) (hWitness : 𝒢.GridBoundary X L v)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (hDetNe47 : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (hVanish53 : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDetNeZero4 : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_logDeriv_matrix_det_ne_zero ε f I v v' hGermBasic hR hWitness hf hlift hDetNe47)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [sum_smul_derivation_apply5, Fintype.sum_sum_type]
    simp [hnew]
  have hCoefZero : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, hVanish53 i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M hDetNeZero4, ← Matrix.vecMul_vecMul, hCoefZero,
      Matrix.zero_vecMul]
  have hSumZero : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine CutWeightBasics.derivation_eq_zero_of_vanishes_on_basis hGermBasic 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact hSumZero _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section Approximation3
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem log_deriv_pairing_add (x y : Derivation ℚ K K) : logDerivPairing t g (x + y) = logDerivPairing t g x + logDerivPairing t g y := by
  simp only [logDerivPairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem log_deriv_pairing_smul (c : K) (x : Derivation ℚ K K) : logDerivPairing t g (c • x) = c * logDerivPairing t g x := by
  simp only [logDerivPairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem logDerivPairing_zero : logDerivPairing t g 0 = 0 := by
  simp [logDerivPairing]
end Approximation3

theorem log_deriv_pairing_eq_of_mem_span2 {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, logDerivPairing t g (e m) = logDerivPairing t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : logDerivPairing t g d = logDerivPairing t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [logDerivPairing_zero, logDerivPairing_zero]
  | add x y _ _ hx hy => rw [log_deriv_pairing_add, log_deriv_pairing_add, hx, hy]
  | smul c x _ hx => rw [log_deriv_pairing_smul, log_deriv_pairing_smul, hx]

theorem mem_range_or_succ_mem_range {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : ratioCombinationsInRange R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
