/- Reading edition
Shows Frobenius iterates of a gauge matrix satisfy p-power divisibility at every level,
doubles twisted pairs, and checks that weight-lowering lattice automorphisms preserve
supported vectors and the iterate residual.
-/

import P.PureShimura.I.IteratedFrobeniusMatrixProducts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p N M : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : SquareMatrix n A} {Z : Vec2 n A} {φ : A →+* A}

theorem hLiftCongr {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : SquareMatrix n A) {v v' : Vec2 n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace TaggedIndex
variable (E : TaggedIndex H μ A)
include E
theorem level_one_of_gauge_input (a : HasIndexFactorization p H μ Λ G) : Upper p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact upper_mul (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.shift_mul_ad_eq_ad_mul_shift x, ⟨_, E.shift_mul_shift_neg⟩, diagonal_weightSupported (H := H) (S := Λ) Λ.zero_mem _⟩ (upper_zero_of_automorphism a)
theorem iterate_level_of_gauge_input (a : HasIndexFactorization p H μ Λ G) (N : ℕ) : Upper p H Λ N (iterate_shifted_ack_le φ G N) := by
  induction N with
  | zero => exact upper_zero_of_automorphism isLatticeAutomorphism_one
  | succ N ih => exact upper_mul (upper_map ih φ) (E.level_one_of_gauge_input a)
theorem pair_double_level (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (frobTwist φ G Γ N) :=
  ⟨⟨a.wn.1, gateInput_map2 a.wn.2 _⟩, two_mul N ▸ upper_mul (upper_map a.up _) (E.iterate_level_of_gauge_input a.wn.1 N),
    computable_nat_mul (G' := G.map (φ ^ N : A →+* A)) (iterate_succ3 N).symm (commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem iterate_mulVec_h_sub_pow_supported (r : IsRegular (p : A)) (a : Upper p H Λ N Γ) (b : isWeightTriangular H (-μ) Γ) : ActiveKeysBounded H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : IsIrreducibleClosed H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.gradingElement_weight_zero i h]; exact Λ.zero_mem
  have := E.weightDifference (S := {s | s ⬝ᵥ μ < 0}) ((isWeightTriangular_iff_subFamily.1 b).of_mul_of_regular_det _ (isRegular_det_of_upper r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.ad_sub, L.ad_smul, sub_mul, ← a.1, E.ad_gradingElement, smul_mul_assoc, ← smul_sub, weightDiagonal2, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (SubFamily.modularAction (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).neg2 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem mulVec_preserves_supported (a : isLatticeAutomorphism H Λ g) (b : isWeightTriangular H (-μ) g) (z : ActiveKeysBounded H μ Λ Z) : ActiveKeysBounded H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (isWeightTriangular_iff_subFamily.1 b).modularAction (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, SubFamily.modularAction (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem exists_hCofWeight_mulVec_decomp (r : IsRegular (p : A)) (a : isLatticeAutomorphism H Λ g) (b : isWeightTriangular H (-μ) g) : ∃ Y, ActiveKeysBounded H μ Λ Y ∧ ∀ (c : A) Z, ActiveKeysBounded H μ Λ Z →
    (hCofWeight p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.iterate_mulVec_h_sub_pow_supported r (upper_zero_of_automorphism a) b
  have d : ∀ (s : ℤ) (x : Vec2 n A), IsIrreducibleClosed H {v | v ⬝ᵥ μ = s} x → hCofWeight p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [hCofWeight, mulVec_diagonal, z]
      · rw [hCofWeight, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : hCofWeight p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.gradingElement_weight_zero i e)).trans (zero_dotProduct μ)
  have e2 : hCofWeight p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have e3 : hCofWeight p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.mulVec_preserves_supported a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e3, eq_add_of_sub_eq e2]
  module
theorem exists_triangular_factorization2 (P : TorsionApproximation p A) (φ : A →+* A) (a : HasIndexFactorization p H μ Λ G) (u : IsUnit (weightOneMinor H μ G)) : ∃ k g, isLatticeAutomorphism H Λ k ∧ isWeightTriangular H μ k ∧
    isLatticeAutomorphism H Λ g ∧ isWeightTriangular H (-μ) g ∧ Intertwining2 φ G (hCofWeight p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, hQImageBounded, hQFixesBounded⟩ : ∃ Q : SquareMatrix n A, (∀ v, ActiveKeysBounded H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, ActiveKeysBounded H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, ActiveKeysBounded H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => IsIrreducibleClosed.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hQImageBounded v) φ
  have hInLattice3 : ∀ v, isLatticeAutomorphism H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    bounded_mul4 (E.neg2.exp_isLatticeAutomorphism (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (liftToGenericFiber H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.neg2.isUnit_lift_of_isUnit_mod_jacobson (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.map_ex, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), ex_zero, one_mul, ← map22]
      exact ((isUnit_iff_isUnit_det _).2 (weightOneDet_shift_mul_eq_lift_det (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.neg2.hundred_le_lam (hInLattice3 v) (un v)).exists
  obtain ⟨v, e, -⟩ := perm_apply_eq_of_fixes_torsion (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (IsIrreducibleClosed.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (isWeightTriangular_map (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.neg2.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).hundred_le_lam (map_ringHom2 (hInLattice3 v') _)
      (isUnit_lift_map (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.map_ex] at m b
    have m1 := m v
    rw [hLiftCongr (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : ActiveKeysBounded H (-μ) Λ v := e ▸ IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have hInLattice3 := hInLattice3 v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [hQFixesBounded v z] at t hInLattice3 lo
  have s : SubFamily H (nonnegDotSubmonoid μ) (ad H.L A v) := IsIrreducibleClosed.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.neg2.exp_isLatticeAutomorphism z, isWeightTriangular_iff_subFamily.2 (((diagonal_weightSupported (nonnegDotSubmonoid μ).zero_mem _).add s).add (SubFamily.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (nonnegDotSubmonoid μ).add_mem s t) _)), bounded_mul4 hInLattice3 (E.neg2.exp_isLatticeAutomorphism t.1), t.2, ?_⟩
  rw [Intertwining2, mul_assoc, mul_assoc, E.neg2.ex_neg_mul_ex z, mul_one, E.map_ex, ← mul_assoc, ← mul_assoc, E.exp_mul_shift_of_neg_supported lo]
theorem isWeightTriangular_neg_of_commutesWithCalc (P : TorsionApproximation p A) (a : isLatticeAutomorphism H Λ g') (b : isWeightTriangular H (-μ) g) (b' : isWeightTriangular H (-μ) g')
    (c : Intertwining2 φ (hCofWeight p H μ A * g) (hCofWeight p H μ A * g') Γ) (u : IsUnit g.det) : isWeightTriangular H (-μ) Γ := by
  have := P.2
  have e : hCofWeight p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * hCofWeight p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : isWeightTriangular H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [hCofWeight, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := isWeightTriangular_mul (isWeightTriangular_mul (isWeightTriangular_map (inv10 b' (bounded_det2 a)) (Ideal.Quotient.mk _)) this) (isWeightTriangular_map b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (bounded_det2 a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : isLatticeAutomorphism H Λ k) (b : isWeightTriangular H μ k) (z : ActiveKeysBounded H μ Λ Z)
    (h : isWeightTriangular H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, ActiveKeysBounded H μ Λ Y ∧ isWeightTriangular H μ (ex H (π • Y) * Γ) := by
  have x := bounded_mul4 (E.exp_isLatticeAutomorphism (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.exists_unique_exp_normal_form r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.map_ex, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), ex_zero, one_mul]
    exact isWeightTriangular_map b _ : isWeightTriangular H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := isWeightTriangular_mul (inv10 e (bounded_det2 (bounded_mul4 x (E.exp_isLatticeAutomorphism y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 x),
    inv_eq_left_inv (E.ex_neg_mul_ex y'), ← smul_neg] at this
end TaggedIndex

theorem transcendenceRank2 (hOrderAux : PowerSeriesLiftProperties) : PairIterationProperties := weight_property_of_primes fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_double_level a, fun k _ h => ⟨weightLowerTriangular_of_mul_right h (isRegular_det_of_upper P.1 a.up), (isWeightTriangular_mul · h)⟩, ?_⟩
  rintro m ψ _ hPsiCondition _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, e3, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, hOneLeIOne⟩, ⟨a2, hThreeLeTwoPowIOne⟩, ⟨a3, hOneLeCo⟩, hMulLeftLe, hKMulCoBound⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := pScaling_mul_left_cancel P.1 e
  have o : ∀ M : SquareMatrix n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : FormalCoordinateData m A →+* A) = M := fun M => rfl
  have hConstantMap := commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep MvPowerSeries.C (RingHom.ext w.2.2.2)
  have hMapPsiEq := congrArg (·.map ψ) e2
  have hMapConstantCoeffEq := congrArg (·.map MvPowerSeries.constantCoeff) e3
  simp only [Intertwining2, Matrix.map_mul, pScaling_map, o, hThreeLeTwoPowIOne, hKMulCoBound, mul_one] at e3 hConstantMap hMapPsiEq hMapConstantCoeffEq
  refine ⟨⟨⟨⟨_, bounded_mul4 (bounded_mul4 (nonsing_inv (map_ringHom2 a3 ψ)) (map_ringHom2 b _)) a1, rfl⟩, _, bounded_mul4 (bounded_mul4 (map_ringHom2 b' MvPowerSeries.C) a2) (nonsing_inv hMulLeftLe), ?_⟩,
    by simpa using upper_mul (upper_zero_of_automorphism (p := p) hMulLeftLe) (upper_map a.up _), ?_⟩, ?_, hMapConstantCoeffEq, by rw [Matrix.map_mul, hKMulCoBound, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← e3, mul_nonsing_inv_cancel_right _ _ (bounded_det2 hMulLeftLe)]
  · rw [Intertwining2, ← mul_assoc, e3, mul_assoc, e1, ← mul_assoc, hConstantMap, Matrix.map_mul, ← mul_assoc _ (hCofWeight p H μ _) (_ * α), mul_assoc (β'.map ψ),
      hMapPsiEq, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← hOneLeCo]
      exact Matrix.ext fun i j => DFunLike.congr_fun (lift_comp_constantCoeff hOrderAux hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, pScaling_map, inv_map (bounded_det2 (map_ringHom2 a3 ψ)), this, inv_one, one_mul, o, hOneLeIOne, mul_one]
theorem ord2 : PairNormalizationExists := weight_property_of_primes fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, hKCondition, hKBound, g1, g2, c⟩ := E.exists_triangular_factorization2 P φ a.wn.1 u
  obtain ⟨k', g', k1', hKPrimeBound, hGPrimeCompat, hGPrimeBound, c'⟩ := E.exists_triangular_factorization2 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', hGPrimeCompat, rfl⟩, upper_conj_mul k1' a.up (nonsing_inv hKCondition),
    computable_nat_mul (commutesWithCalc_symm_inv c (bounded_det2 hKCondition)) (computable_nat_mul a.stabilizer_proj_eq_of_cond_indep c')⟩
  have e0 : frobTwist φ (hCofWeight p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * frobTwist φ G Γ N := by
    rw [frobTwist, frobTwist, mul_assoc, iterate_conjugation_comm c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det2 hKCondition),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, ActiveKeysBounded H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.iterate_mulVec_h_sub_pow_supported P.1 b.up (E.isWeightTriangular_neg_of_commutesWithCalc P hGPrimeCompat g2 hGPrimeBound b.stabilizer_proj_eq_of_cond_indep (bounded_det2 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.exists_hCofWeight_mulVec_decomp P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.exists_hCofWeight_mulVec_decomp P.1 hGPrimeCompat hGPrimeBound
  have e := congrArg (· *ᵥ E.h) b.stabilizer_proj_eq_of_cond_indep
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.comp_eq2 φ E, map_mulVec_comp3, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => reduce2 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, ActiveKeysBounded H μ Λ X ∧ iterate_shifted_ack_le φ (hCofWeight p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [iterate_shifted_ack_le, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, hYCondition, y⟩ := E.exists_hCofWeight_mulVec_decomp P.1 (map_ringHom2 hGPrimeCompat (φ ^ j)) (isWeightTriangular_map hGPrimeBound _)
      refine ⟨_, IsIrreducibleClosed.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) hYCondition ((p : B) ^ d)) (E.mulVec_preserves_supported (map_ringHom2 hGPrimeCompat (φ ^ j)) (isWeightTriangular_map hGPrimeBound _) x), ?_⟩
      rw [iterate_succ3, ← mulVec_mulVec, e, Matrix.map_mul, pScaling_map, y _ _ (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := IsIrreducibleClosed.smul x' (p : B)
  rw [mulVec_mulVec, iterate_conjugation_comm b.stabilizer_proj_eq_of_cond_indep, ← frobTwist] at e
  have U := (upper_mul (upper_zero_of_automorphism (E.exp_isLatticeAutomorphism x'')) (E.pair_double_level b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.exp_mulVec_gradingElement x'', E.ex_lo_eq x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul, smul_mul_assoc, E.ad_gradingElement] at U
  refine E.left P.1 (base_scale_input P) (map_ringHom2 k1' (φ ^ N)) (isWeightTriangular_map hKPrimeBound _) x' ?_
  rw [← e0, ← mul_assoc]
  refine isWeightTriangular_mul (fun i j h => ?_) hKBound
  have := congrFun₂ (smul_left_cancel_of_isRegular (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, hMulLeftLe⟩ := abs_le.1 (E.w j)
  rw [weightDiagonal2, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * frobTwist φ _ Δ N : SquareMatrix n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.eq_zero_of_zsmul_eq_zero
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end PureShimura2.LatticeModel.TriBits
