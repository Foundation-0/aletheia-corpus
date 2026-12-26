/- Reading edition
Develops level-preserving and strictly raising matrix classes for weight gradings and
combines Bruhat-type and fixed-vector hypotheses to show the group equals automorphisms
stabilizing finitely many integer polynomials.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix
open normProduct (ratMatrixToComplex)

section
variable {n : ℕ} (L : LieLattice2 n) {R : Type} [CommRing R]

theorem ad_add6 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_sub5 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem ad_smul5 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem structure_const_jacobi_sum (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem triple_sum_comm {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ad_bracket_eq_commutator6 (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hStructSum : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, hStructSum]
  rw [triple_sum_comm (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    triple_sum_comm (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    triple_sum_comm (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, structure_const_jacobi_sum]
end

section
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_zero3 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem truncatedExp_isAutomorphism (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.isAutomorphismMatrix L (Lie.truncatedExp L Z) := by
  unfold Lie.truncatedExp
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have hCubeZero : ∀ X : SquareMatrix n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have hDCube : D * D * D = 0 := by rw [mul_assoc, d3]
  have hWitness : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => ad_bracket_eq_commutator6 L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, hCubeZero, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, hDCube, zero_mulVec, ad_zero3]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hDCube, zero_mul, zero_mulVec, ad_zero3]
    rw [hWitness, hWitness, hWitness] at h0
    rw [hWitness, hWitness, hWitness, hWitness] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, hCubeZero, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have hDZero : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, hCubeZero, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have hExpMulVec : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [hExpMulVec, ad_add6, ad_add6, ad_smul5, hWitness, hWitness, hWitness]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, hCubeZero, hDZero, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem isAutomorphism_inv2 {N : ℕ} (L : LieLattice2 N) {R : Type} [CommRing R] (g : SquareMatrix N R) (hg : Lie.isAutomorphismMatrix L g) :
    Lie.isAutomorphismMatrix L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem top_withinBounds (m : ℕ) : FiniteGrowthAlgebra.withinBounds m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem exists_finite_coset_reps4 (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hA : FiniteGrowthAlgebra.domainAutomorphismProperties) {N l : ℕ} (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) :
    ∃ S : Finset (SquareMatrix N ℚ), ∀ g : SquareMatrix N ℂ, Lie.isAutomorphismMatrix H.L g → ∃ δ ∈ S, ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ ⊤, g = k * ratMatrixToComplex δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, hDenom9⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (hDenom9 ℂ (top_withinBounds c') g⁻¹).mp (isAutomorphism_inv2 H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (top_withinBounds c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have hkInv : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set deltaQ : SquareMatrix N ℚ := δ.map (Int.cast : ℤ → ℚ) with hScaleLe15
  have hC : deltaQ.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [hScaleLe15]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have hfNe : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have hDetNe : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ hfNe this.symm
  have hDetUnit : IsUnit deltaQ.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => hDetNe ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) deltaQ
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • deltaQ⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : ratMatrixToComplex ((c'.factorial : ℚ) • deltaQ⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr hDetNe
    have h2 : δ.map (Int.cast : ℤ → ℂ) * ratMatrixToComplex ((c'.factorial : ℚ) • deltaQ⁻¹) = f • 1 := by
      have : ratMatrixToComplex ((c'.factorial : ℚ) • deltaQ⁻¹) = f • (deltaQ⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [ratMatrixToComplex, hf]
      have hmul : (deltaQ * deltaQ⁻¹).map (Rat.castHom ℂ) = deltaQ.map (Rat.castHom ℂ) * (deltaQ⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ hDetUnit, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc ratMatrixToComplex ((c'.factorial : ℚ) • deltaQ⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * ratMatrixToComplex ((c'.factorial : ℚ) • deltaQ⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, hkInv, one_mul]
end

section
variable {N l : ℕ} (H : Transfer4.WeightedLieData N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def isLevelPreserving (g : SquareMatrix N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem isLevelPreserving_mul {g h : SquareMatrix N R} (hg : isLevelPreserving H μ g) (hh : isLevelPreserving H μ h) : isLevelPreserving H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem isLevelPreserving_add {g h : SquareMatrix N R} (hg : isLevelPreserving H μ g) (hh : isLevelPreserving H μ h) : isLevelPreserving H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem isLevelPreserving_smul (a : R) {g : SquareMatrix N R} (hg : isLevelPreserving H μ g) : isLevelPreserving H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem isLevelPreserving_diagonal (d : Fin N → R) : isLevelPreserving H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem isLevelPreserving_one : isLevelPreserving H μ (1 : SquareMatrix N R) := by
  rw [← diagonal_one]; exact isLevelPreserving_diagonal _

theorem ad_single_one2 (L : LieLattice2 N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem isLevelPreserving_ad_of_level_zero (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : isLevelPreserving H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [ad_single_one2, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.inducedMap i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def levelPreservingSubmonoid : Submonoid (SquareMatrix N R) where
  carrier := {g | isLevelPreserving H μ g}
  one_mem' := isLevelPreserving_one
  mul_mem' := isLevelPreserving_mul

theorem group_le_levelPreserving (Λ : FiniteGrowthAlgebra.AuxVar2 l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    FiniteGrowthAlgebra.G H Λ A ≤ levelPreservingSubmonoid H R μ := by
  unfold FiniteGrowthAlgebra.G FiniteGrowthAlgebra.T FiniteGrowthAlgebra.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold Transfer4.WeightedLieData.scale2
    exact isLevelPreserving_diagonal _
  · rintro g ⟨i, -, hLambdaMem, a, -, rfl⟩
    have h0 := isLevelPreserving_ad_of_level_zero (R := R) i (hΛ _ hLambdaMem)
    unfold FiniteGrowthAlgebra.x
    exact isLevelPreserving_add (isLevelPreserving_add isLevelPreserving_one (isLevelPreserving_smul _ h0)) (isLevelPreserving_smul _ (show isLevelPreserving H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact isLevelPreserving_mul h0 h0))

theorem group_mono {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} (h : Λ ≤ Λ') (A : Subring R) : FiniteGrowthAlgebra.G H Λ A ≤ FiniteGrowthAlgebra.G H Λ' A := by
  unfold FiniteGrowthAlgebra.G FiniteGrowthAlgebra.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, hRest⟩
  exact ⟨i, h1, h h2, hRest⟩

theorem mem_top_and_level_of_mem_kernel (A : Subring R) (g : SquareMatrix N R) (hg : g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) A) :
    g ∈ FiniteGrowthAlgebra.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨group_mono le_top A hg, group_le_levelPreserving (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) A ?_ hg⟩
  intro v hWitness
  have := (AddSubgroup.mem_inf.mp hWitness).2
  simpa using this
end

section
theorem eval_substitute_eq_aeval {N : ℕ} {k : Type} [CommRing k] (g : SquareMatrix N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (hbStep (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold hbStep
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem substitute_eq_map_iff {N : ℕ} {k : Type} [Field k] [Infinite k] (g : SquareMatrix N k) (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← eval_substitute_eq_aeval, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [eval_substitute_eq_aeval, hm, h]

theorem withinBounds_mono3 {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : FiniteGrowthAlgebra.withinBounds c' A) : FiniteGrowthAlgebra.withinBounds c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem exists_invariant_polys_for_group (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hI : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) {N l : ℕ} (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) →
      ∀ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k), Lie.isAutomorphismMatrix H.L g ∧
        ∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hBoundSpec5⟩ := hI N l H hs
  obtain ⟨𝒬, hQuotient4⟩ := hBoundSpec5 ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ hLe22 g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (withinBounds_mono3 (le_max_left _ _) hLe22)
  refine ⟨(hG g hg).1, fun Q hQ => (substitute_eq_map_iff g Q).mpr fun y => ?_⟩
  exact (hQuotient4 k (withinBounds_mono3 (le_max_right _ _) hLe22)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : Transfer4.WeightedLieData N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def isStrictlyRaising (X : SquareMatrix N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem isStrictlyRaising_zero : isStrictlyRaising H μ (0 : SquareMatrix N R) := fun _ _ h => absurd rfl h

theorem isStrictlyRaising_add {X Y : SquareMatrix N R} (hX : isStrictlyRaising H μ X) (hY : isStrictlyRaising H μ Y) : isStrictlyRaising H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem isStrictlyRaising_smul (a : R) {X : SquareMatrix N R} (hX : isStrictlyRaising H μ X) : isStrictlyRaising H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem isStrictlyRaising_mul {X Y : SquareMatrix N R} (hX : isStrictlyRaising H μ X) (hY : isStrictlyRaising H μ Y) : isStrictlyRaising H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem isStrictlyRaising_left_mul {g X : SquareMatrix N R} (hg : isLevelPreserving H μ g) (hX : isStrictlyRaising H μ X) : isStrictlyRaising H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem isStrictlyRaising_right_mul {g X : SquareMatrix N R} (hX : isStrictlyRaising H μ X) (hg : isLevelPreserving H μ g) : isStrictlyRaising H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem isStrictlyRaising_ad_of_pos (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : isStrictlyRaising H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [ad_single_one2, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.inducedMap i j k hc, add_dotProduct]; linarith

theorem unipotent_sub_one_raising (A : Subring R) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (ν : Fin l → ℤ) (u : SquareMatrix N R) (hu : u ∈ FiniteGrowthAlgebra.Upper H Λ A ν) :
    isStrictlyRaising H ν (u - 1) := by
  unfold FiniteGrowthAlgebra.Upper FiniteGrowthAlgebra.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := isStrictlyRaising_ad_of_pos (R := R) (μ := ν) (H := H) i hpos
    unfold FiniteGrowthAlgebra.x
    rw [show ∀ (X : SquareMatrix N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact isStrictlyRaising_add (isStrictlyRaising_smul _ h0) (isStrictlyRaising_smul _ (isStrictlyRaising_mul h0 h0))
  | one => simpa using (isStrictlyRaising_zero : isStrictlyRaising H ν (0 : SquareMatrix N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact isStrictlyRaising_add (isStrictlyRaising_add hx hy) (isStrictlyRaising_mul hx hy)

theorem exists_unipotent_left_inv (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, FiniteGrowthAlgebra.x H i a * FiniteGrowthAlgebra.x H i b = FiniteGrowthAlgebra.x H i (a + b))
    (A : Subring R) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (ν : Fin l → ℤ) (u : SquareMatrix N R) (hu : u ∈ FiniteGrowthAlgebra.Upper H Λ A ν) :
    ∃ v ∈ FiniteGrowthAlgebra.Upper H Λ A ν, v * u = 1 := by
  unfold FiniteGrowthAlgebra.Upper FiniteGrowthAlgebra.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨FiniteGrowthAlgebra.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [FiniteGrowthAlgebra.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, hv2Mem, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem hv2Mem hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem isUnit_lead_of_level (ν : Fin l → ℤ) (g : SquareMatrix N R) (hg : isLevelPreserving H ν g) (hu : IsUnit g.det) :
    IsUnit (FiniteGrowthAlgebra.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem mem_level_group_of_preserving (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hB : FiniteGrowthAlgebra.boundedCommonFieldExtension) (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : SquareMatrix N k),
      g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) → isLevelPreserving H μ g → g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hBoundSpec5⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ hLe22 μ g hg hgr => ?_⟩
  have hWithinFirst := withinBounds_mono3 (le_max_left _ _) hLe22
  have hTopBounds := withinBounds_mono3 (le_max_right _ _) hLe22
  obtain ⟨-, hTopCond, hx1⟩ := hc1 ⊤ k ⊤ hWithinFirst
  obtain ⟨-, hMuCond, -⟩ := hc1 (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) k ⊤ hWithinFirst
  obtain ⟨hImageAux7, -, g', -, hgg'⟩ := hTopCond g hg
  have hDetUnit2 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, hFactorization⟩ := (hBoundSpec5 ⊤ k hTopBounds μ g hImageAux7).2 inferInstance hg (isUnit_lead_of_level μ g hgr hDetUnit2)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, FiniteGrowthAlgebra.x H i a * FiniteGrowthAlgebra.x H i b = FiniteGrowthAlgebra.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, hWitness, hUPrimeMulV⟩ := exists_unipotent_left_inv hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp hUPrimeMulV
  obtain ⟨-, -, m', hm', hmm'⟩ := hMuCond m hm
  have hMPrimeMulM : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have hMPrimeMu : isLevelPreserving H μ m' := (mem_top_and_level_of_mem_kernel ⊤ m' hm').2
  have hUSubOneNegMu : isStrictlyRaising H (-μ) (u - 1) := unipotent_sub_one_raising ⊤ ⊤ (-μ) u hu
  have hVSubOneMu : isStrictlyRaising H μ (v - 1) := unipotent_sub_one_raising ⊤ ⊤ μ v hWitness
  have hUEqGVMPrime : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [hFactorization]; simp only [mul_assoc]
  have hGVMPrimeMu : isStrictlyRaising H μ (g * (v - 1) * m') := isStrictlyRaising_right_mul (isStrictlyRaising_left_mul hgr hVSubOneMu) hMPrimeMu
  have e : u = g * m' + g * (v - 1) * m' := by rw [hUEqGVMPrime]; noncomm_ring
  have hg' : isLevelPreserving H μ (g * m') := isLevelPreserving_mul hgr hMPrimeMu
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := hUSubOneNegMu i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := hGVMPrimeMu i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, hMPrimeMulM, mul_one]
  rw [this]; exact hm
end

def FixedVectorStabilizerInGroup : Prop := ∀ N l (H : Transfer4.WeightedLieData N l), FiniteGrowthAlgebra.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ ψ : SquareMatrix N k, Lie.isAutomorphismMatrix H.L ψ → (∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → ψ *ᵥ y = y) → ψ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤

section
variable {N l : ℕ} {H : Transfer4.WeightedLieData N l}

theorem isAutomorphism_mul2 {R : Type} [CommRing R] {g h : SquareMatrix N R} (hg : Lie.isAutomorphismMatrix H.L g) (hh : Lie.isAutomorphismMatrix H.L h) :
    Lie.isAutomorphismMatrix H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem wt_eq_zero_of_dot_one_zero (hs : FiniteGrowthAlgebra.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem local_theta_preserved (hs : FiniteGrowthAlgebra.Std H) {R : Type} [CommRing R] (φ : SquareMatrix N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : Vec2 N R) (hy : FiniteGrowthAlgebra.IsZeroWeightSupported H y) : FiniteGrowthAlgebra.IsZeroWeightSupported H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hYZero2 : y j = 0
  · rw [hYZero2, mul_zero]
  · have hWtZero : H.wt j = 0 := by by_contra h; exact hYZero2 (hy j h)
    by_cases hPhiZero3 : φ i j = 0
    · rw [hPhiZero3, zero_mul]
    · exact absurd (wt_eq_zero_of_dot_one_zero hs i     (by rw [hφ i j hPhiZero3, hWtZero, zero_dotProduct])) hi

theorem torus_fixes_theta {R : Type} [CommRing R] (A : Subring R) (t : SquareMatrix N R) (ht : t ∈ FiniteGrowthAlgebra.T H A) (y : Vec2 N R)
    (hy : FiniteGrowthAlgebra.IsZeroWeightSupported H y) : t *ᵥ y = y := by
  unfold FiniteGrowthAlgebra.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold Transfer4.WeightedLieData.scale2
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem group_eq_polynomial_stabilizer (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hA : FiniteGrowthAlgebra.domainAutomorphismProperties) (hI : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) (hFiniteness4 : FiniteGrowthAlgebra.BruhatDecomposition) (hF : FixedVectorStabilizerInGroup)
    (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ g : SquareMatrix N k,
        (g ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ Lie.isAutomorphismMatrix H.L g ∧ ∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hBoundSpec5⟩ := hA N l H hs
  obtain ⟨hIFirst, -, hc3⟩ := hI N l H hs
  obtain ⟨slotLabels, -, hBAuxSpec⟩ := hFiniteness4 N l H hs
  obtain ⟨widthFactor, hcPow⟩ := hF N l H hs
  obtain ⟨𝒟, hDSpec, hDenom9⟩ := hBoundSpec5 ⊤
  obtain ⟨𝒬, hQuotient4⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max hIFirst slotLabels)) widthFactor, 𝒬, fun k _ _ hLe22 g => ?_⟩
  have hWithinFirst : FiniteGrowthAlgebra.withinBounds c1 (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hTopBounds : FiniteGrowthAlgebra.withinBounds c2 (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hRelationWithinBounds : FiniteGrowthAlgebra.withinBounds hIFirst (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hNormalizerWithinBounds : FiniteGrowthAlgebra.withinBounds slotLabels (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  have hWidthWithinBounds : FiniteGrowthAlgebra.withinBounds widthFactor (⊤ : Subring k) := withinBounds_mono3 (by omega) hLe22
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ hWithinFirst
  obtain ⟨hInvariant, hOrbitWitness⟩ := hQuotient4 k hRelationWithinBounds
  have hInitial5 : ∀ h ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => hInvariant Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (substitute_eq_map_iff g Q).mpr (hInitial5 g hg Q hQ)⟩
  rintro ⟨hImageAux7, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (substitute_eq_map_iff g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, inverseFactor, hDetEq11, e⟩, -⟩ := (hDenom9 k hTopBounds g).mp hImageAux7
  rw [hKG] at hDetEq11
  obtain ⟨-, -, groupInverse, hkk', hMulInv⟩ := hG inverseFactor hDetEq11
  have hkInv : groupInverse * inverseFactor = 1 := mul_eq_one_comm.mp hMulInv
  set φ := g * groupInverse with hφ
  have hφg : φ * inverseFactor = g := by rw [hφ, mul_assoc, hkInv, mul_one]
  have hPhiLie : Lie.isAutomorphismMatrix H.L φ := isAutomorphism_mul2 hImageAux7 (hG groupInverse hkk').1
  have hPhiPreservesQ : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q hQMem y
    rw [hφ, ← mulVec_mulVec, hQ' Q hQMem, hInitial5 groupInverse hkk' Q hQMem]
  obtain ⟨b, -, hb⟩ := hTopBounds
  have hPhiEqSmulDelta : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, hMulInv, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have hWeightSumEq : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [hPhiEqSmulDelta] at hij
    refine hDSpec δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, hNMemSpec, hNSpec⟩ := (hBAuxSpec ⊤ k hNormalizerWithinBounds).2.2
  have hPhiAgreesPointwise : ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, hWMem, hw⟩ := hOrbitWitness y (φ *ᵥ y) hy (local_theta_preserved hs φ hWeightSumEq y hy) fun P hP => (hPhiPreservesQ P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := hNSpec w hWMem
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, torus_fixes_theta ⊤ t ht y hy]⟩
  set P : SquareMatrix N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have hPFixesY : ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, hPhiAgreesWithWZero⟩ : ∃ w ∈ 𝒩, ∀ y, FiniteGrowthAlgebra.IsZeroWeightSupported H y → φ *ᵥ y = w *ᵥ y := by
    by_contra hNonzero
    push_neg at hNonzero
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, hDisagreeAtY⟩ := hNonzero w.1 w.2
      apply hDisagreeAtY
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, hPFixesY y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := hPhiAgreesPointwise (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have hWZeroMemGroup : w₀ ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) := (hNMemSpec hw₀).1
  obtain ⟨hWZeroLie, -, w₀', hWZeroInvMem, hWZeroMulInv⟩ := hG w₀ hWZeroMemGroup
  have hInvMulWZero : w₀' * w₀ = 1 := mul_eq_one_comm.mp hWZeroMulInv
  have hψ : w₀' * φ ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring k) := by
    refine hcPow k hWidthWithinBounds (w₀' * φ) (isAutomorphism_mul2 (hG w₀' hWZeroInvMem).1 hPhiLie) fun y hy => ?_
    rw [← mulVec_mulVec, hPhiAgreesWithWZero y hy, mulVec_mulVec, hInvMulWZero, one_mulVec]
  have : g = w₀ * (w₀' * φ) * inverseFactor := by rw [← mul_assoc, hWZeroMulInv, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem hWZeroMemGroup hψ) hDetEq11
end

section
variable {N l : ℕ}

theorem polynomial_eval_aeval_comm (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem truncatedExp_mem_group (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hA : FiniteGrowthAlgebra.domainAutomorphismProperties) (hI : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) (hFiniteness4 : FiniteGrowthAlgebra.BruhatDecomposition) (hF : FixedVectorStabilizerInGroup)
    (H : Transfer4.WeightedLieData N l) (hs : FiniteGrowthAlgebra.Std H) : ∀ Z : Vec2 N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.truncatedExp H.L Z ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := group_eq_polynomial_stabilizer hR hA hI hFiniteness4 hF H hs
  obtain ⟨S, hS⟩ := exists_finite_coset_reps4 hR hA H hs
  intro Z hZ
  have hiff := hsep ℂ (top_withinBounds c)
  refine (hiff _).mpr ⟨truncatedExp_isAutomorphism H.L Z hZ, fun Q hQ => (substitute_eq_map_iff _ Q).mpr fun y => ?_⟩
  have hInitial5 : ∀ h ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (substitute_eq_map_iff h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with hWitness
  set F := MvPolynomial.aeval v Q with hFDef
  have hEvalT : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.truncatedExp H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [hFDef, polynomial_eval_aeval_comm]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [hWitness, Lie.truncatedExp, ad_smul5, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have hEvalMem : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (ratMatrixToComplex δ *ᵥ y) Q := by
    intro t
    have hImageAux7 : Lie.isAutomorphismMatrix H.L (Lie.truncatedExp H.L (t • Z)) :=
      truncatedExp_isAutomorphism H.L (t • Z) (by rw [ad_smul5, smul_pow, hZ, smul_zero])
    obtain ⟨δ, hδ, inverseFactor, hDetEq11, e⟩ := hS _ hImageAux7
    rw [hEvalT, e, ← mulVec_mulVec, hInitial5 inverseFactor hDetEq11]
    exact Finset.mem_image_of_mem _ hδ
  have hProdZero : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (ratMatrixToComplex δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (hEvalMem t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp hProdZero
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := hEvalT 1
  have h0 := hEvalT 0
  rw [one_smul] at h1
  have e0 : Lie.truncatedExp H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.truncatedExp, ad_zero3]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem algebraic_group_main_assembly (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hB : FiniteGrowthAlgebra.boundedCommonFieldExtension) (hFiniteness4 : FiniteGrowthAlgebra.BruhatDecomposition) (hA : FiniteGrowthAlgebra.domainAutomorphismProperties) (hI : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) (hF : FixedVectorStabilizerInGroup) :
    existsInvariantPolynomials := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := group_eq_polynomial_stabilizer hR hA hI hFiniteness4 hF H hs
  obtain ⟨c', hCPrime⟩ := mem_level_group_of_preserving hR hB H hs
  obtain ⟨S, hS⟩ := exists_finite_coset_reps4 hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ hLe22 g => ⟨hsep k (withinBounds_mono3 (le_max_left _ _) hLe22) g, fun μ =>
    ⟨fun h => mem_top_and_level_of_mem_kernel ⊤ g h, fun h => hCPrime k (withinBounds_mono3 (le_max_right _ _) hLe22) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, truncatedExp_mem_group hR hA hI hFiniteness4 hF H hs⟩
end

end PureShimura2.matrixSubring2
