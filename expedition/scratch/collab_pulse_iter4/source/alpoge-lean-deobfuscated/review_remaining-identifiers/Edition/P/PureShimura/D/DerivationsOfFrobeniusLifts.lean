/- Reading edition
Develops derivation rules for matrices, vectors, adjoint actions, and powers, studies
Frobenius lifts preserving ideal powers with a chain rule, and deduces normalized
derivation compatibility from Frobenius uniqueness.
-/

import P.PureShimura.F.FrobeniusLiftsOnPowerSeries
import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.AuxiliaryHypothesis
open Matrix MvPowerSeries TriBits
open Transfer4 (WeightedLieData)

variable {n l p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A : Type} [CommRing A]

theorem matrix_derivation_mul (d : Derivation ℤ A A) (M N : SquareMatrix n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem derivation_mulVec (d : Derivation ℤ A A) (M : SquareMatrix n A) (v : Vec2 n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem derivation_ad (d : Derivation ℤ A A) (v : Vec2 n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [ad_apply_eq_sum, mul_comm]
theorem mul_apply_mem {I : Ideal A} {M : SquareMatrix n A} (h : ∀ i j, M i j ∈ I) (P Q : SquareMatrix n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem map_mul_eq_leibniz (d : right2 A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem derivation_one (d : right2 A) : d 1 = 0 := d.map_one_eq_zero
theorem derivation_pow2 (d : right2 A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def toIntDerivation2 {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : right2 A := d.restrictScalars ℤ
variable (p H μ A) in
def weightPowerDiagonal : SquareMatrix n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem total_cost_mul_index (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : weightPowerDiagonal p H μ A * hCofWeight p H μ A = (p : A) ^ 2 • 1 := by
  rw [weightPowerDiagonal, hCofWeight, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def partialDeriv (i : Fin m) : right2 (FormalCoordinateData m A) := toIntDerivation2 (pderiv i)
theorem partial_deriv_C (i : Fin m) (c : A) : partialDeriv i (C c : FormalCoordinateData m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : FormalCoordinateData m A →+* FormalCoordinateData m A} (h : isPowerSeriesFrobeniusLift p φ₀ φ) (hp : p.Prime)
include h hp
theorem frobenius_X_mem_ideal (i) : φ (X i) ∈ varIdeal (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (X_mem_augmentationIdeal i) _ hp.pos
theorem frobenius_preserves_ideal_pow {k} {f : FormalCoordinateData m A} (a : f ∈ varIdeal (Fin m) A ^ k) : φ f ∈ varIdeal (Fin m) A ^ k :=
  map_mem_pow_of_le_comap (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact frobenius_X_mem_ideal h hp i)) a
theorem derivation_frobenius_chain (d : right2 (FormalCoordinateData m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (partialDeriv i f) :=
  chain_of_normal inferInstance φ (frobenius_X_mem_ideal h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem delta5 (fb : factorization3) : FrobeniusGaugeHorizontality := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ hLift34 h f f' stabilizer_proj_eq_of_cond_indep => by
  have hLift := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (mvPowerSeries h.1) hLift).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' hLift34 _ φ x' (mvPowerSeries h.1) hLift).2 G' f'
  let θ : right2 (FormalCoordinateData m'' A) → SquareMatrix n (FormalCoordinateData m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : right2 (FormalCoordinateData m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → FormalCoordinateData m'' A) (B : Fin k → Vec2 n (FormalCoordinateData m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, partialDeriv i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← ad_map_ringHom, ← L.ad_smul, ← L.ad_sum]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivation_frobenius_chain h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : right2 (FormalCoordinateData m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (partialDeriv i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) stabilizer_proj_eq_of_cond_indep
    have e2 := F d
    have hFd := F' d
    simp only [matrix_derivation_mul] at e1
    simp only [isGaugeCompatible, RingHom.comp_apply] at e2 hFd
    have hSumMap : ∑ i, d (φ (X i)) • (θ (partialDeriv i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (partialDeriv i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using derivation_frobenius_chain h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [hSumMap]
    simp only [θ]
    replace stabilizer_proj_eq_of_cond_indep : _ = _ := stabilizer_proj_eq_of_cond_indep
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + stabilizer_proj_eq_of_cond_indep * u + Γ.map φ * e2 - hFd * Γ - v * stabilizer_proj_eq_of_cond_indep
  have all : ∀ k, ∀ d : right2 (FormalCoordinateData m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ varIdeal (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => mem_varIdeal_pow_of_regular_mul (h.1.1.pow 2) ?_
      have := mul_apply_mem (I := varIdeal (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (partialDeriv i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => mul_mem_pow_succ ?_ (frobenius_preserves_ideal_pow h hp (ih _ (partial_deriv_C q) i j))
        rw [h.2.2.1, derivation_pow2]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (X_mem_augmentationIdeal q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * weightPowerDiagonal p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (weightPowerDiagonal p H μ _), total_cost_mul_index w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (bounded_det2 hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* FormalCoordinateData m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_dvd_all_pow inferInstance fun k => all k d h0 i j)⟩

end PureShimura2.LatticeModel.AuxiliaryHypothesis
