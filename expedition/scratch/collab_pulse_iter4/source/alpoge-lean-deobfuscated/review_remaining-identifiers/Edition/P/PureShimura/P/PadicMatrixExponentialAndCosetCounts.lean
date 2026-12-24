/- Reading edition
Builds the ℓ-adic matrix exponential as a factorial-weighted power series, proves
convergence, multiplicativity and automorphism preservation for small matrices, then uses
approximate stabilizers to count separated automorphisms and centralizer cosets.
-/

import Mathlib
import P.PureShimura.G.GeometricStabilizerLieReduction
import P.PureShimura.P.PadicTangentLocusOfSubmonoid
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Filter Topology IsUltrametricDist
open PureShimura2.E (FormAlgebra)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura2.E.TorsionApproximation

abbrev primeNorm2 (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem primeNorm_pos : 0 < primeNorm2 l := hrZeroCond
theorem primeNorm_lt_one : primeNorm2 l < 1 := trace_duality_and_real_span

theorem primeNorm_pow_le_norm_factorial (k : ℕ) : primeNorm2 l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : primeNorm2 l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : primeNorm2 l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have hPadicLe := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hPadicLe
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def expTerm2 (A : SquareMatrix n ℚ_[l]) (k : ℕ) : SquareMatrix n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def matrixExp (A : SquareMatrix n ℚ_[l]) : SquareMatrix n ℚ_[l] := ∑' k, expTerm2 A k

theorem norm_one_le_one : ‖(1 : SquareMatrix n ℚ_[l])‖ ≤ 1 :=
  (matrix_norm_le_iff zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_pow_le_norm_pow (A : SquareMatrix n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact norm_one_le_one
  · exact norm_pow_le' A hk

theorem norm_expTerm_le (A : SquareMatrix n ℚ_[l]) (k : ℕ) : ‖expTerm2 A k‖ ≤ (primeNorm2 l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold expTerm2
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (norm_pow_le_norm_pow A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos primeNorm_pos k) (primeNorm_pow_le_norm_factorial k)

theorem norm_expTerm_le_of_small {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) (k : ℕ) : ‖expTerm2 A k‖ ≤ primeNorm2 l ^ k := by
  refine (norm_expTerm_le A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ primeNorm_pos, ← sq]
  exact h

theorem summable_norm_expTerm {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) : Summable fun k => ‖expTerm2 A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_expTerm_le_of_small h) (summable_geometric_of_lt_one primeNorm_pos.le primeNorm_lt_one)

theorem summable_expTerm {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) : Summable (expTerm2 A) := (summable_norm_expTerm h).of_norm

theorem norm_tsum_le_of_bound {f : ℕ → SquareMatrix n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem expTerm_zero (A : SquareMatrix n ℚ_[l]) : expTerm2 A 0 = 1 := by simp [expTerm2]
theorem expTerm_one (A : SquareMatrix n ℚ_[l]) : expTerm2 A 1 = A := by simp [expTerm2]

theorem norm_matrixExp_le_one {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) : ‖matrixExp A‖ ≤ 1 :=
  norm_tsum_le_of_bound (summable_expTerm h) zero_le_one fun k => (norm_expTerm_le_of_small h k).trans (pow_le_one₀ primeNorm_pos.le primeNorm_lt_one.le)

theorem norm_matrixExp_sub_linear_le {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) :
    ‖matrixExp A - 1 - A‖ ≤ (primeNorm2 l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := summable_expTerm h
  have e : matrixExp A - 1 - A = ∑' k, expTerm2 A (k + 2) := by
    rw [matrixExp, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, expTerm_zero, expTerm_one]
    abel
  rw [e]
  have h1 : (primeNorm2 l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ primeNorm_pos, mul_one]
    exact h.trans (pow_le_of_le_one primeNorm_pos.le primeNorm_lt_one.le two_ne_zero)
  refine norm_tsum_le_of_bound ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (norm_expTerm_le A (k + 2)).trans ?_
  calc (primeNorm2 l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((primeNorm2 l)⁻¹ * ‖A‖) ^ k * ((primeNorm2 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((primeNorm2 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem inv_factorial_mul_choose4 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem sum_antidiagonal_expTerm_eq {A B : SquareMatrix n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ pq2 ∈ Finset.HasAntidiagonal.antidiagonal k, expTerm2 A pq2.1 * expTerm2 B pq2.2 = expTerm2 (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun pq2 hpq => ?_
  obtain ⟨p, q⟩ := pq2
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [expTerm2]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_factorial_mul_choose4]

theorem matrixExp_add_of_commute {A B : SquareMatrix n ℚ_[l]} (hA : ‖A‖ ≤ primeNorm2 l ^ 2) (hB : ‖B‖ ≤ primeNorm2 l ^ 2) (c : Commute A B) :
    matrixExp A * matrixExp B = matrixExp (A + B) := by
  show (∑' k, expTerm2 A k) * (∑' k, expTerm2 B k) = ∑' k, expTerm2 (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_expTerm hA) (summable_norm_expTerm hB)).trans
    (tsum_congr (sum_antidiagonal_expTerm_eq c))

theorem matrixExp_zero : matrixExp (0 : SquareMatrix n ℚ_[l]) = 1 := by
  rw [matrixExp, tsum_eq_single 0 fun k hk => by simp [expTerm2, zero_pow hk], expTerm_zero]

theorem matrixExp_mul_neg {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) : matrixExp A * matrixExp (-A) = 1 := by
  rw [matrixExp_add_of_commute h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, matrixExp_zero]

def adLinearMap3 (L : LieLattice2 n) : Vec2 n ℚ_[l] →ₗ[ℚ_[l]] SquareMatrix n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def applyVecLinear (x : Vec2 n ℚ_[l]) : SquareMatrix n ℚ_[l] →ₗ[ℚ_[l]] Vec2 n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem norm_mulVec_le3 (M : SquareMatrix n ℚ_[l]) (v : Vec2 n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem norm_ad_le2 (L : LieLattice2 n) (v : Vec2 n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (matrix_norm_le_iff zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem pow_mul_ad_eq_sum (L : LieLattice2 n) {D : SquareMatrix n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : Vec2 n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ pq2 ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose pq2.1 • (ad L ℚ_[l] (D ^ pq2.1 *ᵥ x) * D ^ pq2.2) := by
  set mulLeftMap := LinearMap.mulLeft ℚ_[l] D
  set mulRightMap := LinearMap.mulRight ℚ_[l] D
  set δ := mulLeftMap - mulRightMap
  have hc : Commute δ mulRightMap := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl mulRightMap)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : mulLeftMap = δ + mulRightMap := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (mulLeftMap ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun pq2 _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow pq2.1 pq2.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem matrixExp_mul_ad (L : LieLattice2 n) {D : SquareMatrix n ℚ_[l]} (h : ‖D‖ ≤ primeNorm2 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : Vec2 n ℚ_[l]) :
    matrixExp D * ad L ℚ_[l] x = ad L ℚ_[l] (matrixExp D *ᵥ x) * matrixExp D := by
  let ψ : SquareMatrix n ℚ_[l] →ₗ[ℚ_[l]] SquareMatrix n ℚ_[l] := (adLinearMap3 L).comp (applyVecLinear x)
  let psiContinuous := LinearMap.toContinuousLinearMap ψ
  have hs := summable_expTerm h
  have hf : Summable fun p => ‖ψ (expTerm2 D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (norm_ad_le2 L _).trans (norm_mulVec_le3 _ _)) ((summable_norm_expTerm h).mul_right ‖x‖)
  calc matrixExp D * ad L ℚ_[l] x = ∑' k, expTerm2 D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ pq2 ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (expTerm2 D pq2.1) * expTerm2 D pq2.2 := tsum_congr fun k => by
      rw [expTerm2, smul_mul_assoc, pow_mul_ad_eq_sum L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun pq2 hpq => ?_
      obtain ⟨p, q⟩ := pq2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [expTerm2, expTerm2, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_factorial_mul_choose4]
      rfl
    _ = (∑' p, ψ (expTerm2 D p)) * ∑' q, expTerm2 D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (summable_norm_expTerm h)).symm
    _ = ψ (matrixExp D) * matrixExp D := by
      rw [matrixExp]
      congr 1
      exact (psiContinuous.map_tsum hs).symm
    _ = _ := rfl

theorem matrixExp_isAutomorphism (L : LieLattice2 n) {D : SquareMatrix n ℚ_[l]} (h : ‖D‖ ≤ primeNorm2 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : PureShimura2.Lie.isAutomorphismMatrix L (matrixExp D) := by
  have h' : ‖-D‖ ≤ primeNorm2 l ^ 2 := by rwa [norm_neg]
  have hNeg := matrixExp_mul_neg h'
  rw [neg_neg] at hNeg
  exact ⟨⟨⟨matrixExp D, matrixExp (-D), matrixExp_mul_neg h, hNeg⟩, rfl⟩, matrixExp_mul_ad L h hD⟩

theorem smul_ad_derivation (L : LieLattice2 n) (c : ℚ_[l]) (y x : Vec2 n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, PureShimura2.L.ad_smul, PureShimura2.L.ad_bracket_eq_commutator]

theorem matrixExp_integral_and_inv (L : LieLattice2 n) {X : SquareMatrix n ℚ_[l]} (h : ‖X‖ ≤ primeNorm2 l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    hHeightAux4 L (matrixExp X) ∧ (matrixExp X)⁻¹ = matrixExp (-X) := by
  have h' : ‖-X‖ ≤ primeNorm2 l ^ 2 := by rwa [norm_neg]
  have e : (matrixExp X)⁻¹ = matrixExp (-X) := Matrix.inv_eq_right_inv (matrixExp_mul_neg h)
  refine ⟨⟨matrixExp_isAutomorphism L h hD, (matrix_norm_le_iff zero_le_one).1 (norm_matrixExp_le_one h), ?_⟩, e⟩
  rw [e]; exact (matrix_norm_le_iff zero_le_one).1 (norm_matrixExp_le_one h')

theorem matrixExp_preserves_submodule {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) (V : Submodule ℚ_[l] (Vec2 n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, matrixExp A *ᵥ v ∈ V := by
  intro v hWitness
  have hk : ∀ k, expTerm2 A k *ᵥ v ∈ V := fun k => by
    rw [expTerm2, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using hWitness
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => expTerm2 A k *ᵥ v) (matrixExp A *ᵥ v) :=
    (summable_expTerm h).hasSum.mapL (LinearMap.toContinuousLinearMap (applyVecLinear v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem matrixExp_commute {A T : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) (c : Commute A T) : Commute (matrixExp A) T := by
  have hs := summable_expTerm h
  show matrixExp A * T = T * matrixExp A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show expTerm2 A k * T = T * expTerm2 A k
    rw [expTerm2, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem prime_zpow_neg_eq_primeNorm_pow (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = primeNorm2 l ^ m := by
  rw [primeNorm2, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem approxStab_one (𝔥 : centralizerSet n ℚ_[l]) (m : ℕ) : ApproxPreserves 𝔥 m (1 : SquareMatrix n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem approxStab_of_near_one (𝔥 : centralizerSet n ℚ_[l]) {m : ℕ} {g : SquareMatrix n ℚ_[l]} (h : ‖g - 1‖ ≤ primeNorm2 l ^ m) : ApproxPreserves 𝔥 m g :=
  fun a ha add7 => ⟨a, ha, by
    rw [prime_zpow_neg_eq_primeNorm_pow]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((norm_mulVec_le3 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) add7)).trans h⟩

theorem approxStab_of_preserves (𝔥 : centralizerSet n ℚ_[l]) (m : ℕ) {g : SquareMatrix n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : ApproxPreserves 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem approxStab_mul {𝔥 : centralizerSet n ℚ_[l]} {m : ℕ} {u v : SquareMatrix n ℚ_[l]} (hu : ‖u‖ ≤ 1) (hWitness : ‖v‖ ≤ 1)
    (pu : ApproxPreserves 𝔥 m u) (hvProj : ApproxPreserves 𝔥 m v) : ApproxPreserves 𝔥 m (u * v) := fun a ha add7 => by
  obtain ⟨b, hb, hbSpec18⟩ := hvProj a ha add7
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mulVec_le3 _ _).trans (mul_le_one₀ hWitness (norm_nonneg _) add7)
    · rw [norm_neg]
      rw [prime_zpow_neg_eq_primeNorm_pow] at hbSpec18
      exact hbSpec18.trans (pow_le_one₀ primeNorm_pos.le primeNorm_lt_one.le)
  obtain ⟨b', hb', hBPrime⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ hBPrime)
  exact ((norm_mulVec_le3 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans hbSpec18

theorem norm_pow_sub_pow_le4 (X X' : SquareMatrix n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (matrix_norm_mul_le _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (matrix_norm_mul_le _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((norm_pow_le_norm_pow X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem matrixExp_sub_linear_lipschitz {X X' : SquareMatrix n ℚ_[l]} {r : ℝ} (hr : r ≤ primeNorm2 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖matrixExp X' - matrixExp X - (X' - X)‖ ≤ (primeNorm2 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have hrZeroCond : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := summable_expTerm (hX.trans hr)
  have s2 := summable_expTerm (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : matrixExp X' - matrixExp X - (X' - X) = ∑' k, (expTerm2 X' (k + 2) - expTerm2 X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expTerm_zero, expTerm_one] at a1 a2
    rw [matrixExp, matrixExp, ← a1, ← a2]
    abel
  rw [e]
  have hq : (primeNorm2 l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ primeNorm_pos, mul_one]
    exact hr.trans (pow_le_of_le_one primeNorm_pos.le primeNorm_lt_one.le two_ne_zero)
  refine norm_tsum_le_of_bound (t2.sub t1) (by positivity) fun k => ?_
  have e2 : expTerm2 X' (k + 2) - expTerm2 X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [expTerm2, expTerm2, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := primeNorm_pow_le_norm_factorial (l := l) (k + 2)
  have p := norm_pow_sub_pow_le4 X X' hrZeroCond hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((primeNorm2 l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos primeNorm_pos _) f) p (norm_nonneg _) (by positivity)
    _ = ((primeNorm2 l)⁻¹ * r) ^ k * ((primeNorm2 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((primeNorm2 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem matrixExp_neg_mul_sub_le {X X' : SquareMatrix n ℚ_[l]} {r : ℝ} (hr : r ≤ primeNorm2 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖matrixExp (-X) * matrixExp X' - 1 - (X' - X)‖ ≤ (primeNorm2 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have hrZeroCond : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ primeNorm2 l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : matrixExp (-X) * matrixExp X = 1 := by
    have := matrixExp_mul_neg h1
    rwa [neg_neg] at this
  have e : matrixExp (-X) * matrixExp X' - 1 - (X' - X) =
      matrixExp (-X) * (matrixExp X' - matrixExp X - (X' - X)) + (matrixExp (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have hScaledRLe : (primeNorm2 l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos primeNorm_pos 2), mul_one]; exact hr
  have n1 : ‖matrixExp (-X) - 1‖ ≤ r := by
    have h2 := norm_matrixExp_sub_linear_le h1
    have e2 : matrixExp (-X) - 1 = (matrixExp (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (primeNorm2 l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (primeNorm2 l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((primeNorm2 l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (primeNorm2 l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ primeNorm_pos).2 primeNorm_lt_one.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (matrix_norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_matrixExp_le_one h1)).trans (matrixExp_sub_linear_lipschitz hr hX hX'))
  · refine (matrix_norm_mul_le _ _).trans ?_
    calc ‖matrixExp (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (primeNorm2 l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hrZeroCond one_le) (norm_nonneg _)

theorem norm_matrixExp_sub_one_le {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ primeNorm2 l ^ 2) : ‖matrixExp A - 1‖ ≤ ‖A‖ := by
  have e : matrixExp A - 1 = (matrixExp A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((norm_matrixExp_sub_linear_le h).trans ?_) le_rfl)
  have q : (primeNorm2 l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos primeNorm_pos 2), mul_one]; exact h
  calc (primeNorm2 l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((primeNorm2 l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section ProjectionBounds
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura2.E.TorsionApproximation

theorem complement_norm_control (L : LieLattice2 n) (𝔥 : centralizerSet n ℚ_[l]) (C : Submodule ℚ_[l] (Vec2 n ℚ_[l])) (hC : C ⊓ lieNormalizer L 𝔥 = ⊥) :
    ∃ (S : Finset (Vec2 n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : SquareMatrix n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have TaggedSlotIndex : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, primeNorm2 l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (primeNorm_lt_one (l := l))
    refine ⟨N, ?_⟩
    calc primeNorm2 l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hScaledNormLe5 : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : Vec2 n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : Vec2 n ℚ_[l] →ₗ[ℚ_[l]] Vec2 n ℚ_[l] := H'.projection 𝔥 hc.symm
  have hProjZeroIff : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let piContinuous := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → Vec2 n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (applyVecLinear ((l : ℚ_[l]) ^ N • (s : Vec2 n ℚ_[l]))) ∘ₗ (adLinearMap3 L) ∘ₗ C.subtype
  have hPhiApply : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : Vec2 n ℚ_[l]))) := fun _ _ => rfl
  have hKerBot : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (hProjZeroIff _).1 ((hPhiApply y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ relativeMass), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (Vec2 n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : Vec2 n ℚ_[l]) ∈ lieNormalizer L 𝔥 := by
      simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [PureShimura2.L.ad_mul_vec_antisymm]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : Vec2 n ℚ_[l]) ∈ C ⊓ lieNormalizer L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, hKZeroPos2, hK0⟩ := Φ.exists_antilipschitzWith hKerBot
  refine ⟨S, N, K0 * (2 * ‖piContinuous‖) + 1, by positivity, TaggedSlotIndex, hScaledNormLe5, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖piContinuous‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, hBMem, hbSpec18⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : Vec2 n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (hProjZeroIff b).2 hBMem, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖piContinuous‖ * δ :=
      (piContinuous.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbSpec18 (norm_nonneg _))
    have hNormLe : ‖π (F *ᵥ w)‖ ≤ ‖piContinuous‖ * ‖F‖ :=
      (piContinuous.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_mulVec_le3 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hScaledNormLe5 s s.2))) (norm_nonneg _))
    calc _ ≤ ‖piContinuous‖ * δ + ‖piContinuous‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 hNormLe)
      _ ≤ ‖piContinuous‖ * max δ ‖F‖ + ‖piContinuous‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖piContinuous‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖piContinuous‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖piContinuous‖) + 1) * max δ ‖F‖ := by nlinarith

end ProjectionBounds

section CoordinateBounds
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura2.E.TorsionApproximation

theorem norm_natCast_le_one8 (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem primeNorm_pow_lt_norm_sub {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    primeNorm2 l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← prime_zpow_neg_eq_primeNorm_pow] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem many_separated_automorphisms (L : LieLattice2 n) (𝔥 : centralizerSet n ℚ_[l]) (C : Submodule ℚ_[l] (Vec2 n ℚ_[l])) (hC : C ⊓ lieNormalizer L 𝔥 = ⊥)
    {r : ℝ} (hrZeroCond : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (SquareMatrix n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, hHeightAux4 L g ∧ FormAlgebra r g 1 ∧ ∀ g' ∈ s, ApproxPreserves 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, TaggedSlotIndex, hScaledNormLe5, hsep⟩ := complement_norm_control L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let finBasis2 := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] Vec2 n ℚ_[l] := C.subtype ∘ₗ finBasis2.equivFun.symm.toLinearMap
  have hBetaMem : ∀ t, β t ∈ C := fun t => (finBasis2.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp finBasis2.equivFun.symm.injective
  obtain ⟨antiLipConst, hLipConstPos, hAntiLip⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(finBasis2 i : Vec2 n ℚ_[l])‖
  have hBNonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBetaBound : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (finBasis2 i : Vec2 n ℚ_[l]) := by
      show ((finBasis2.equivFun.symm t : C) : Vec2 n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg hBNonneg fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(finBasis2 j : Vec2 n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have hNormSqPos : 0 < primeNorm2 l ^ 2 := pow_pos primeNorm_pos 2
  set μ := min (primeNorm2 l ^ 2) (min r (primeNorm2 l ^ 2 / K))
  have hMuPos : 0 < μ := lt_min hNormSqPos (lt_min hrZeroCond (div_pos hNormSqPos K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hMuPos (by linarith : (0 : ℝ) < B + 1)) (primeNorm_lt_one (l := l))
  set R := primeNorm2 l ^ k * B
  have hR : R < μ := by
    have selectByKeyOrder : 0 ≤ primeNorm2 l ^ k := pow_nonneg primeNorm_pos.le k
    calc R ≤ primeNorm2 l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) selectByKeyOrder
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have hRLeSq : R ≤ primeNorm2 l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have hRLt : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (primeNorm2 l)⁻¹ ^ 2 * R with hqBound
  have hKqLt : K * q < 1 := by
    have h1 : R < primeNorm2 l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (primeNorm2 l ^ 2)⁻¹ := by rw [hqBound, inv_pow]; ring
      _ < primeNorm2 l ^ 2 * (primeNorm2 l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hNormSqPos.ne'
  have hLipConstRealPos : (0 : ℝ) < antiLipConst := NNReal.coe_pos.2 hLipConstPos
  obtain ⟨M0, hPowLt⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * antiLipConst + 1)) (primeNorm_lt_one (l := l))
  have hM : primeNorm2 l ^ M0 * (K * antiLipConst) ≤ 1 := by
    have p0 : 0 ≤ primeNorm2 l ^ M0 := pow_nonneg primeNorm_pos.le M0
    calc primeNorm2 l ^ M0 * (K * antiLipConst) ≤ primeNorm2 l ^ M0 * (K * antiLipConst + 1) := by gcongr; linarith
      _ ≤ (K * antiLipConst + 1)⁻¹ * (K * antiLipConst + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let digitEmbed : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have hDigitNormLe : ∀ t, ‖digitEmbed t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_natCast_le_one8 _
  let X : (Fin d → Fin (l ^ m')) → SquareMatrix n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (digitEmbed t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (digitEmbed t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_ad_le2 L _).trans (hBetaBound _ (hDigitNormLe t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → SquareMatrix n ℚ_[l] := fun t => matrixExp (X t)
  have hGroupElem : ∀ t, hHeightAux4 L (g t) ∧ (g t)⁻¹ = matrixExp (-X t) := fun t => matrixExp_integral_and_inv L ((hX t).trans hRLeSq) (fun x => smul_ad_derivation L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ ApproxPreserves 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' hNe hP
    set y := (l : ℚ_[l]) ^ k • (β (digitEmbed t') - β (digitEmbed t)) with hyStep
    have hYMem : y ∈ C := C.smul_mem _ (C.sub_mem (hBetaMem _) (hBetaMem _))
    have hAdEq : ad L ℚ_[l] y = X t' - X t := by
      rw [hyStep, PureShimura2.L.ad_smul, PureShimura2.L.ad_sub, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with hDiff
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := matrixExp_neg_mul_sub_le hRLeSq (hX t) (hX t')
      rw [← hAdEq] at hb
      calc ‖F‖ = ‖matrixExp (-X t) * matrixExp (X t') - 1 - ad L ℚ_[l] y‖ := by rw [hDiff, (hGroupElem t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact norm_ad_le2 L y
    have hy := hsep y hYMem F (primeNorm2 l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, hbSpec18⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (TaggedSlotIndex s hs)) (hScaledNormLe5 s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (TaggedSlotIndex s hs)), ?_⟩
      rw [prime_zpow_neg_eq_primeNorm_pow] at hbSpec18
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [hDiff, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * primeNorm2 l ^ m := by
      rcases le_total (primeNorm2 l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hNe
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have hNormGt := primeNorm_pow_lt_norm_sub hi
    have d1 : primeNorm2 l ^ m' < ‖digitEmbed t' - digitEmbed t‖ := hNormGt.trans_le (norm_le_pi_norm (digitEmbed t' - digitEmbed t) i)
    have d2 : ‖digitEmbed t' - digitEmbed t‖ ≤ antiLipConst * ‖β (digitEmbed t') - β (digitEmbed t)‖ := by
      have := hAntiLip.le_mul_dist (digitEmbed t') (digitEmbed t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = primeNorm2 l ^ k * ‖β (digitEmbed t') - β (digitEmbed t)‖ := by
      rw [hyStep, norm_smul, norm_pow]
    have low : K * primeNorm2 l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have selectByKeyOrder : 0 < primeNorm2 l ^ k := pow_pos primeNorm_pos k
      have h5 : primeNorm2 l ^ m' < antiLipConst * ‖β (digitEmbed t') - β (digitEmbed t)‖ := d1.trans_le d2
      calc K * (primeNorm2 l ^ m' * primeNorm2 l ^ k * primeNorm2 l ^ M0)
          = primeNorm2 l ^ k * primeNorm2 l ^ m' * (primeNorm2 l ^ M0 * K) := by ring
        _ ≤ primeNorm2 l ^ k * primeNorm2 l ^ m' * (1 / antiLipConst) := by
          gcongr
          rw [le_div_iff₀ hLipConstRealPos]
          linarith [hM]
        _ < primeNorm2 l ^ k * (antiLipConst * ‖β (digitEmbed t') - β (digitEmbed t)‖) * (1 / antiLipConst) := by gcongr
        _ = primeNorm2 l ^ k * ‖β (digitEmbed t') - β (digitEmbed t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hGroupElem t).1.1.1)]
    exact approxStab_one 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro gElem hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(hGroupElem t).1, (norm_lt_iff_entries hrZeroCond).1 ((norm_matrixExp_sub_one_le ((hX t).trans hRLeSq)).trans_lt ((hX t).trans_lt hRLt)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end CoordinateBounds

def CentralizerCosetCountBound : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (𝔥 : centralizerSet n ℚ_[l]) (T : SquareMatrix n ℚ_[l]), (periodPoints2 L).Nonempty →
  PureShimura2.Lie.isAutomorphismMatrix L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ lieNormalizer L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (SquareMatrix n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ lieNormalizer L 𝔥) - 1)) ∧
      ∀ g, hHeightAux4 L g → g * T = T * g → ∃ g' ∈ s, hHeightAux4 L g' ∧ ApproxPreserves 𝔥 m (g'⁻¹ * g)

theorem pointCountingAssembly (h2 : CentralizerCosetCountBound) : PadicPackingAndCentralizerCovering := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, hC2⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (lieNormalizer L 𝔥)
  have hFinrankEq : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ lieNormalizer L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : lieNormalizer L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := many_separated_automorphisms L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := hC2 m
    refine ⟨s, ?_, hs'⟩
    rw [hFinrankEq]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section PadicLie
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem mulVec_mem_normalizer (L : LieLattice2 n) {T : SquareMatrix n ℚ_[l]} (hT : PureShimura2.Lie.isAutomorphismMatrix L T) {𝔥 : centralizerSet n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ lieNormalizer L 𝔥, T *ᵥ x ∈ lieNormalizer L 𝔥 := by
  intro x hx
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem fixed_space_codim_le (L : LieLattice2 n) {T : SquareMatrix n ℚ_[l]} (hT : PureShimura2.Lie.isAutomorphismMatrix L T) {𝔥 : centralizerSet n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ lieNormalizer L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ lieNormalizer L 𝔥) ≤
      Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ lieNormalizer L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := lieNormalizer L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (mulVec_mem_normalizer L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (Vec2 n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (Vec2 n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ 𝔫) - 1
  omega

end PadicLie

end PureShimura2.GeometricPointStabilizers
