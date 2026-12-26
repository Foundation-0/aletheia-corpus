/- Reading edition
Shows that a function within bounded rank distance of analytic generators is analytic on
the domain and its directional derivatives stay within an additively larger rank distance,
then derives a weight bound.
-/

import P.AdditionalResults.D.DirectionalDerivativeCalculus
import P.AdditionalResults.I.IteratedExponentialTowerCalculus

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ}

theorem analytic_rank_distance_deriv {ν : Type} [Fintype ν] {φ : ν → Point3 g → ℂ} {b b' : ℕ} {X : Point3 g → Point3 g} {f : Point3 g → ℂ} (op : IsOpen (LevelFunction g))
    (hAnalytic2 : ∀ a, AnalyticOnNhd ℂ (φ a) (LevelFunction g)) (hX : ∀ a, Place2 φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : Place2 φ b f) :
    AnalyticOnNhd ℂ f (LevelFunction g) ∧ Place2 φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ LevelFunction g, HasDirectionalDeriv v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v hWitness
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using HasDirectionalDeriv.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨hAnalytic2 a v hWitness, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v hWitness => (k P v hWitness).congr (h := f) (mem_of_superset (op.mem_nhds hWitness) fun u hu => (h2 u hu).symm)
  refine ⟨fun v hWitness => (k' v hWitness).1, (Place2.sum2 Finset.univ fun a => Place2.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v hWitness => (k' v hWitness).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem weight_bound_proof : ThetaSystemFromInputs := by
  intro profileMoment hNegS shiftDerivation alg g M b hWeightedBound
  classical
  have hM : BoxInputIndex g M := ⟨hWeightedBound.low, dvd_trans ⟨16, rfl⟩ hWeightedBound.dvd⟩
  obtain ⟨e1, e2, hNegSpec⟩ := hNegS g M hM
  obtain ⟨hAnalytic2, d⟩ := shiftDerivation g M hM
  have op : IsOpen (LevelFunction g) := (profileMoment g).2.2.2.2.1
  have hHundredLeLam := hWeightedBound.hundred_le_lam
  have gb := hWeightedBound.le_bound
  set N := Fintype.card (archimedeanSum g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have hNMulLeB : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ slotDegree 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (tower_mono_height (show 2 ≤ 3 by norm_num) (g + 8)).trans (hWeightedBound.low.trans hWeightedBound.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have hSmallLeE : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (le_E_one_of_Le hHundredLeLam (((Le.pairSub le_rfl).mul Le.discriminant_estimates_le_bound).of_le2 h))
  have hBLarge : 65536 ≤ b := hHundredLeLam
  let φ : Option (hPos13 g M) → Point3 g → ℂ := fun o => o.elim (fun v => (perturbedDerivativeMatrix M v).det⁻¹) (twistedBlock M)
  have hRankLift : ∀ {k f}, Place2 (twistedBlock M) k f → Place2 φ k f := fun h => h.rename some fun _ => rfl
  have pd : Place2 (twistedBlock M) (N * 200) fun v => (perturbedDerivativeMatrix M v).det := Place2.det fun p k => (d p).2.1 k
  have hDetNe2 : ∀ v ∈ LevelFunction g, (perturbedDerivativeMatrix M v).det ≠ 0 := fun v hWitness => (hNegSpec v hWitness).2.2.1
  have hInvRank : ∀ k p, Place2 φ (1 + N * 200) fun v => (perturbedDerivativeMatrix M v)⁻¹ k p := fun k p =>
    ((Place2.coord3 (φ := φ) none).mul (hRankLift (Place2.det (A := fun v => (perturbedDerivativeMatrix M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [Place2.const _, (d i).2.1 j]))).congr fun v _ => inv_apply_eq_det_updateRow _ k p
  let δ : archimedeanSum g → Point3 g → Point3 g := fun k v => ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p • mul_apply4 M p v
  have fd : ∀ (f : Point3 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p * fderiv ℂ f v (mul_apply4 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_rank_distance_deriv (X := 0) (b' := 0) op hAnalytic2 (fun a => (Place2.const 0).congr fun _ _ => by simp) pd).1
  choose Ω hMapAux10 hPos22 using fun p => (d p).2.2
  refine ⟨Option (hPos13 g M), inferInstance, φ, energy M, δ, periodDeterminant M, fun v => (zeroCharTheta M v)⁻¹, ?_, ?_, e1, fun k v hWitness => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v hWitness i j => ?_⟩, fun v hWitness => ?_,
    fun i j v hWitness => ?_, ?_, fun c => ⟨some (.inl c), fun v hWitness => ⟨inv_ne_zero (theta_char_ne_zero hNegS hM hWitness 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact hWeightedBound.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (le_E_one_of_Le hHundredLeLam ?_)
    repeat' first | exact Le.pairSub hm | exact Le.pairSub gb | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v hWitness => (ad v hWitness).fun_inv (hDetNe2 v hWitness), hAnalytic2 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (hDetNe2 v hWitness).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, Place2 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (mul_apply4 M p v) := fun p => by
      rcases a with _ | a
      · refine (((hRankLift (analytic_rank_distance_deriv op hAnalytic2 (d p).1 pd).2).mul ((Place2.coord3 none).mul (Place2.coord3 none))).neg2).congr fun v hWitness => ?_
        exact (HasDirectionalDeriv.comp ⟨ad v hWitness, rfl⟩ (analyticAt_inv (hDetNe2 v hWitness)) (hasDerivAt_inv (hDetNe2 v hWitness))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (hRankLift ((d p).1 a)).mono (by omega)
    exact ((Place2.sum2 Finset.univ fun p => (hInvRank k p).mul (this p)).mono (hSmallLeE (by omega))).congr fun v _ => fd _ k v
  · exact ((Place2.sum2 Finset.univ fun p => (hInvRank k p).mul (hRankLift (hMapAux10 p i j))).mono (hSmallLeE (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [hPos22 p v hWitness, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have hDetNe := (hNegSpec v hWitness).2.1
    have h2 := mul_nonsing_inv _ hDetNe.isUnit
    have h3 : (firstMomentMatrix M v)⁻¹ᵀ * (firstMomentMatrix M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (mul_supported M v)ᵀ = mul_supported M v := by ext i j; simp [mul_supported, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_transpose]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [periodDeterminant, fromBlocks_multiply]
    · simpa [periodDeterminant, fromBlocks_multiply] using hDetNe
  · obtain ⟨k1_2, k2, hLower8⟩ := e2 i j v hWitness
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast hSmallLeE (a := 4) (by omega)
    exact ⟨k1_2, k2.trans this, fun Δ => (hLower8 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, k1_2, k2, hLower8⟩ := alg g M b hWeightedBound _ _ (Place2.const 1) (pd.mono hNMulLeB) hDetNe2
      exact ⟨P, k1_2, up k2, fun v hWitness => by have := hLower8 v hWitness; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, k1_2, k2, hLower8⟩ := alg g M b hWeightedBound _ _ ((Place2.coord3 a).mono (by omega)) (Place2.const 1) fun _ _ => one_ne_zero
      exact ⟨P, k1_2, up k2, fun v hWitness => by have := hLower8 v hWitness; simp only [div_one] at this; exact this⟩
  · rw [← ((profileMoment g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end GrowthBounds.P
