/- Reading edition
Proves conjugation identities between adjoint matrices and diagonal p-power weight
scalings, derivation rules for diagonal and exponential matrices, and existence of
Frobenius-compatible power series models.
-/

import P.PureShimura.D.DerivationsOfFrobeniusLifts
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.AuxiliaryHypothesis
open Matrix MvPowerSeries TriBits
open Transfer4 (WeightedLieData)

variable {n l p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A : Type} [CommRing A]

theorem ad_scaledDiag_conj (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : Vec2 n A) :
    ad H.L A (weightPowerDiagonal p H μ A *ᵥ x) * weightPowerDiagonal p H μ A = (p : A) • weightPowerDiagonal p H μ A * ad H.L A x := by
  rw [weightPowerDiagonal, ← diagonal_smul]
  refine (intervalGrading (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem twisted_ad_conj (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : Vec2 n A) :
    hCofWeight p H μ A * ad H.L A (weightPowerDiagonal p H μ A *ᵥ x) = (p : A) • ad H.L A x * hCofWeight p H μ A := by
  ext i j
  simp only [hCofWeight, weightPowerDiagonal, mul_diagonal, diagonal_mul, ad_apply_eq_sum, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.inducedMap q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem map_derivation_diag_pow_eq_zero (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem map_derivation_eq (G : TaggedIndex H μ A) (d : Derivation ℤ A A) {Z : Vec2 n A} (a : ActiveKeysBounded H μ Λ Z) (b : ActiveKeysBounded H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.eq_zero_of_zsmul_eq_zero
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.eq_zero_of_zsmul_eq_zero, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.ad_bracket_eq_commutator (L := H.L) Z (d ∘ Z)
  rw [G.exists_fourth_roots a b, L.ad_zero, eq_comm, sub_eq_zero] at h2
  rw [h1, matrix_derivation_mul, derivation_ad, ← h2, ← two_smul A, smul_smul, G.eq_zero_of_zsmul_eq_zero, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.degree_blockSum_ge a a b, smul_zero, add_zero]
theorem derivation_pow_mul2 (d : right2 A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [map_mul_eq_leibniz, derivation_pow2, h0, h1]; ring
theorem mulVec_apply_mem_of_support {I : Ideal A} {v : Vec2 n A} (M : SquareMatrix n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem exists_frobenius_power_series_model : UniversalChartExists := fun n l H s => (curve_point_gives_solution s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (power_series_lift_properties p m A φ₀ hp h1 h2).1
  have G : TaggedIndex H μ (FormalCoordinateData m A) := (hc.2 p μ hp cp w).2 _ _ (mvPowerSeries h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hComplete : IsAdicComplete (varIdeal (Fin m) A) (FormalCoordinateData m A) := inferInstance
  have hPowMem : ∀ i, (X i ^ (r + 1) : FormalCoordinateData m A) ∈ varIdeal (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (X_mem_augmentationIdeal i) _ r.succ_pos
  have dX : ∀ i j, partialDeriv i (X j : FormalCoordinateData m A) = if i = j then 1 else 0 := fun i j => by
    rw [show partialDeriv i (X j : FormalCoordinateData m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have hDerivPhiX : ∀ i j, partialDeriv i (φ (X j)) = if i = j then ((r + 2 : ℕ) : FormalCoordinateData m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, derivation_pow2, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have hDerivPhi : ∀ i f, partialDeriv i (φ f) = ((r + 2 : ℕ) : FormalCoordinateData m A) * X i ^ (r + 1) * φ (partialDeriv i f) := fun i f => by
    rw [derivation_frobenius_chain h hp _ (partial_deriv_C i)]; simp only [hDerivPhiX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → Vec2 n (FormalCoordinateData m A) := fun i => Pi.single (e i).1 1
  have hActiveU : ∀ i, ActiveKeysBounded H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, partialDeriv i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (partialDeriv i), derivation_one]
  let Z : Vec2 n (FormalCoordinateData m A) := ∑ i, (X i : FormalCoordinateData m A) • u i
  have hActiveZ : ActiveKeysBounded H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact hActiveU i c (right_ne_zero_of_mul y)
  have hDerivZ : ∀ i, partialDeriv i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, map_mul_eq_leibniz]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have hGValid : isLatticeAutomorphism H Λ g := hg ▸ bounded_mul4 (map_ringHom2 a₀ C) (G.exp_isLatticeAutomorphism hActiveZ)
  have dg : ∀ i, g.map (partialDeriv i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, matrix_derivation_mul, map_derivation_eq G _ hActiveZ (hDerivZ i ▸ hActiveU i), hDerivZ, show (g₀.map C).map (partialDeriv i) = 0 from Matrix.ext fun _ _ => partial_deriv_C i _,
      zero_mul, zero_add, mul_assoc]
  set Q := weightPowerDiagonal (r + 2) H μ (FormalCoordinateData m A) with hQ
  choose B hB using fun i => exists_fixed_of_contracting hComplete (fun v => (X i ^ (r + 1) : FormalCoordinateData m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact mul_mem_pow_succ (hPowMem i) (mulVec_apply_mem_of_support _ _ fun j _ => by simpa using frobenius_preserves_ideal_pow h hp (z j))
  have hMulVecU : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : FormalCoordinateData m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (bounded_det2 hGValid)]
  refine ⟨m, ⟨X, partialDeriv, B, φ, hCofWeight _ H μ _ * g⟩, ⟨⟨mvPowerSeries h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI hIdx x τ hτ => intervalProjection2 hp h2 h3.2 hI hIdx x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, hGValid, rfl⟩, h, fun i => ⟨rfl, partial_deriv_C i⟩, ?_⟩
  · refine eq_zero_of_dvd_all_pow hComplete fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (hActiveU i c y).2, sub_zero]
      refine mul_mem_pow_succ (hPowMem i) (mulVec_apply_mem_of_support _ _ fun j y => frobenius_preserves_ideal_pow h hp (ih j fun y' => z ?_))
      rw [hQ, weightPowerDiagonal, mul_diagonal] at y
      simpa using add_mem ((nonsing_inv hGValid).2 c j (left_ne_zero_of_mul y)) y'
  · show partialDeriv i (B j c) - partialDeriv j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases hInjective28 : i = j
    · subst hInjective28
      have := congrFun (L.ad_mul_vec_antisymm (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.eq_zero_of_zsmul_eq_zero]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : FormalCoordinateData m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + partialDeriv i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : FormalCoordinateData m A) : FormalCoordinateData m A) • Q *ᵥ (φ ∘ partialDeriv i ∘ B j) := fun i j hInjective28 => by
      have := congrArg (partialDeriv i ∘ ·) (hMulVecU j)
      simp only [← mulVec_smul, derivation_mulVec] at this
      rw [dg, show Q.map (partialDeriv i) = 0 from map_derivation_diag_pow_eq_zero _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.exists_fourth_roots (hActiveU i) (hActiveU j), zero_add] at this
      rwa [show partialDeriv i ∘ (u j + B j) = partialDeriv i ∘ B j from funext fun c => by simp [du],
        show partialDeriv i ∘ ((X j ^ (r + 1) : FormalCoordinateData m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : FormalCoordinateData m A) : FormalCoordinateData m A) • φ ∘ partialDeriv i ∘ B j
          from funext fun c => derivation_pow_mul2 (partialDeriv i) (r + 1) ((dX i j).trans (if_neg hInjective28)) (hDerivPhi i (B j c)), mulVec_smul] at this
    have E := L.harm.monoElt hGValid.1.2 (u i + B i) (u j + B j)
    rw [hMulVecU, hMulVecU, L.ad_smul, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, ad_scaledDiag_conj w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, ad_map_ringHom, map_mulVec_comp3, L.ad_add, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.exists_fourth_roots (hActiveU i) (hActiveU j), L.ad_mul_vec_antisymm (B i) (u j)] at E
    let K : Vec2 n (FormalCoordinateData m A) := partialDeriv i ∘ B j - partialDeriv j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : FormalCoordinateData m A) : FormalCoordinateData m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ partialDeriv i ∘ B j - φ ∘ partialDeriv j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j hInjective28, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm hInjective28),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (bounded_det2 hGValid), one_mulVec] at F
    refine sub_eq_zero.1 (eq_zero_of_dvd_all_pow hComplete (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact mul_mem_pow_succ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hPowMem i))) (mulVec_apply_mem_of_support _ _ fun j _ => frobenius_preserves_ideal_pow h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (hCofWeight _ H μ _ * g).map (partialDeriv i) + hCofWeight _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, partialDeriv i (φ (X j)) • φ ∘ B j) * (hCofWeight _ H μ _ * g)
    simp only [hDerivPhiX, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [matrix_derivation_mul, show (hCofWeight _ H μ _).map (partialDeriv i) = 0 from map_derivation_diag_pow_eq_zero _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.ad_add, hGValid.1.2, hMulVecU, L.ad_smul, L.ad_smul, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, twisted_ad_conj w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (hCofWeight _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, pScaling_map, G.map_ex, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.ad_zero]⟩

end PureShimura2.LatticeModel.AuxiliaryHypothesis
