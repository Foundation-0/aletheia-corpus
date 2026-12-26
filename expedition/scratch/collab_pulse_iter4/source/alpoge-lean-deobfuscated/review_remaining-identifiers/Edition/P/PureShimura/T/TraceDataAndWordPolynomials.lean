/- Reading edition
Defines trace data of a matrix and its representation, shows conjugation invariance and
polynomial expressibility, studies the matrix (1 + (z−1)P₊ + (z⁻¹−1)P₋) and assembles the
local parameter result.
-/

import P.PureShimura.A.AdjointCubeOrbitChains
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open AdicBranch (ArithmeticCompatibleForms CombinedMaskIndex)
open hasTranslationInvariantSize (Invariant2 One)
variable {D : Datum2} {μ : Vec2 D.n ℂ} {n k d : ℕ} {R : SquareMatrix d (ArithmeticCompatibleForms D.n ℂ)} {rep3 : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix d ℂ} {P P' W W' : SquareMatrix D.n ℂ}

def traceMoments (R : SquareMatrix d (ArithmeticCompatibleForms n ℂ)) (g : SquareMatrix n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (evalEntries · g) ^ j).trace
def powerSumGenerators (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem exists_poly_of_trace_data (R : SquareMatrix d (ArithmeticCompatibleForms n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, evalEntries Q g = F.eval (traceMoments R g) :=
  have k : ∀ {d} (M : SquareMatrix d (ArithmeticCompatibleForms n ℂ)) g (j : ℕ), evalEntries (M ^ j).trace g = (M.map (evalEntries · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : SquareMatrix n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [evalEntries])), k R g⟩)))⟩
theorem wordPolynomial_intertwine {A : SquareMatrix n ℂ} {B : SquareMatrix d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : tripotentPow A z * G = G * tripotentPow B z := by
  simp only [tripotentPow, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, pow_mul_intertwine h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem wordPolynomial_neg (A : SquareMatrix n ℂ) (z : ℂ) : tripotentPow (-A) z = tripotentPow A z⁻¹ := by
  simp only [tripotentPow, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : IsCompatibleRepresentation D.L μ k R rep3)
include r
theorem map_evalEntries_one : R.map (evalEntries · 1) = 1 := by simpa only [ad_zero, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem traceData_conj_invariant (m : W ∈ expAdSubmonoid D.L) (m' : W' ∈ expAdSubmonoid D.L) (w : W * W' = 1) {g : SquareMatrix D.n ℂ} (a : g ∈ expAdSubmonoid D.L) : traceMoments R (W' * g * W) = traceMoments R g := by
  have k : ∀ {d} {W W' : SquareMatrix d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [traceMoments, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ map_evalEntries_one r)) _ j
variable (u : P' * P = 1) {g : Vec2 D.n ℂ} (m : P * diagonal g * P' ∈ expAdSubmonoid D.L)
include u m
theorem norm_charpoly_root_le : ∃ (S S' : SquareMatrix d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (evalEntries · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (powerSumGenerators J s) = traceMoments R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := diagonalizable_of_aeval_prod_eq_zero (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (ad_zero.trans (map_zero (degree4 u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero rep3))
  choose J _ hIndexJ using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext hIndexJ
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [traceMoments, powerSumGenerators, e, conj_diagonal_pow u, conj_diagonal_pow v, trace_conj_diagonal u, trace_conj_diagonal v]
theorem binaryValuation {S S' : SquareMatrix d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (evalEntries · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : Vec2 D.n ℤ} {h : Vec2 D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (rep3 h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have hFactors : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (degree_le_of_bounded_shear J).trans ((f _ _ ((degree_le_of_bounded_shear J).symm.trans (e.trans (degree_le_of_bounded_shear J')))).trans (degree_le_of_bounded_shear J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [exp_intCast_injective this]
  obtain ⟨q, hq⟩ := exists_interpolating_polynomial .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l))
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (hFactors.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, aeval_conj_diagonal v, spectrum_conj_diagonal v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (exp_intCast_injective e)⟩
theorem change_support_weight_bound (a : ValuationFieldModels D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (powerSumGenerators J s) = traceMoments R (P * diagonal g * P') s) ∧ ∀ x : Vec2 D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (powerSumGenerators J s) = traceMoments R (exp (ad D.L ℂ μ)) s) → ∃ h, HasBoundedDuplicationModel (monoElt D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, evalEntries Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → evalEntries Q (W * tripotentPow (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := norm_charpoly_root_le r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, rightSum, w, u₀, e₀, hWidthBound⟩ := exists_signed_diagonalization_of_cube a
  have m₀ := exp_ad_mem_expMonoid μ
  rw [e₀, exp_conj_diagonal u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := norm_charpoly_root_le r u₀ m₀
  obtain ⟨p1, p2⟩ := sum_eq_of_powerSum_eq (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [powerSumGenerators] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    exp_intCast_injective (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, hTor⟩ := tor u (c := fun i => w (π i)) (inner_frame_apply_eq_matrix_sum m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((binaryValuation r u m v e hTor.symm b).2 ?_), fun W W' Q k y hYMem => ?_⟩
  · rw [ValuationFieldModels, ← hTor, conj_diagonal_pow u]
    exact congrArg (degree4 u) (funext fun i => by rcases hWidthBound (π i) with e | e | e <;> norm_num [e])
  · rw [← hTor, e₀, conj_diagonal_pow u, conj_diagonal_pow u₀, trace_conj_diagonal u, trace_conj_diagonal u₀]
    simpa only [exp_intCast_injective.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (binaryValuation r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (sum_eq_of_powerSum_eq (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [powerSumGenerators] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : tripotentPow (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← hTor, show P * _ * P' = degree4 u fun i => w (π i) from rfl, tripotentPow, ← map_one (degree4 u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (degree4 u) (funext fun i => by
      rcases hWidthBound (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log hYMem] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine hull2 (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [conj_diagonal_pow u] at k; simpa only [mul_assoc, evalEntries] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def padicMatrixToComplex {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : SquareMatrix n ℤ_[p] →+* SquareMatrix n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem intertwine_ad_map {A : Type} [CommRing A] (φ : A →+* ℂ) {L : LieLattice2 n} {L' : LieLattice2 d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : Vec2 n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, ad_sum, ad_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem eval_aeval14 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem automorphism_complexify {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : SquareMatrix D.n ℤ_[p]} (h : isAutomorphismMatrix D.L a) : isAutomorphismMatrix D.L (complexPadicMatrix j a) :=
  show isAutomorphismMatrix D.L (padicMatrixToComplex j a) from ⟨h.1.map _, intertwine_ad_map _ h.2⟩
theorem mainReduction_holds : localParametersAssembly := fun fin ty unipotentCriterion_holds tan hAdapted ex rep inr cls hDerivKernel S period_matrices_of_integral_pairing hCeilLtSize D selectionMatrix r₀ _ r2 y k scaleChain hk l fl hJacobian => by
  classical
  obtain ⟨c, r, k₁, hK1Pos, f1, period_matrices_of_integral_pairing⟩ := period_matrices_of_integral_pairing D selectionMatrix r₀ r2 y k scaleChain hk
  obtain ⟨p, hPBound, j, θ, ε, -, h1, h2⟩ := hCeilLtSize D selectionMatrix y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos hPBound.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := hDerivKernel D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := hDerivKernel D _ k y l hk
  have hkMid := hk.2.1
  have c0 := duplicationModel_symm ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, hMuEq, sg⟩ : ∃ μ, ε • Complex.I • permutationTags D.y₀ = μ ∧ ValuationFieldModels D.L μ ∧ (μ = segmentProfile D.y₀ ∨ -μ = segmentProfile D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [segmentProfile], tripotentAd_neg (cube_condition_of_real_mem D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [segmentProfile], cube_condition_of_real_mem D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, HasBoundedDuplicationModel (monoElt D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, Invariant2 k σ → CombinedMaskIndex (S.C D) σ y y a → evalEntries Q (complexPadicMatrix hJacobian a) = 0) → ∀ z, z ≠ 0 →
      evalEntries Q (tripotentPow (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ chainRelated_neg a), fun Q q z z0 => by rw [ad_neg, wordPolynomial_neg]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, rep3, hRepSpec⟩ := rep D μ hMuEq
  by_contra neg_pow_three_of_tripotent
  choose F pairedRowProduct BinaryField using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (traceMoments R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (powerSumGenerators τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (powerSumGenerators τ.2 s) = traceMoments R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (hAdapted _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := exists_poly_of_trace_data R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : Transfer4.RulePiece q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → evalEntries Q (complexPadicMatrix j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, hNPos, d1, d2, d3, hWidthTwice⟩ := period_matrices_of_integral_pairing q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).perm_apply_eq_of_fixes_torsion
    obtain ⟨hScaledLe, hTagCapacity, -, -⟩ := a1 _ fx
    obtain ⟨W, hWidthBound, hGeodesic⟩ := hWidthTwice p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((hScaledLe _).2 rfl)
    obtain ⟨V, v1, v2⟩ := hWidthTwice l hJacobian _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', hWMem, w⟩, -⟩ := inner_frame_apply_eq_matrix_sum hWidthBound
    obtain ⟨v3, ⟨V', -, hVMem⟩, hV3Spec⟩ := inner_frame_apply_eq_matrix_sum v1
    have unipotentCriterion_holds := unipotentCriterion_holds _ p j (ρ v.σ) fun a b => (two_mul_prime_dvd_sq p).trans (by
      obtain ⟨u, m, c⟩ := (hScaledLe _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).perm_apply_eq_of_fixes_torsion m a b)))
    have m := inr D _ (automorphism_complexify j hTagCapacity) unipotentCriterion_holds
    generalize complexPadicMatrix j (ρ v.σ) = γ at *
    obtain ⟨P₀, rightSum, a, u₀, e₀, hU0Spec⟩ := hDiagPrime (A := ratMatrixToComplex δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (spectrum_conj_diagonal u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = ratMatrixToComplex δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← hGeodesic, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := exists_root_of_pow_eq u₀ hNPos a0 (e1.trans (e₀ ▸ conj_diagonal_pow u₀ a e))
    choose π hπ using pa
    have hgNeZero : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow hNPos.ne']))
    have hSpectrumLe := prod_zpow_eq_one_of_torsion_free unipotentCriterion_holds hgNeZero fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((spectrum_conj_diagonal u g).ge ⟨i, rfl⟩))
    have hPowProd : ∀ (g : Vec2 D.n ℂ) (ν : Vec2 D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have hFinOrderIff : ∀ ν : Vec2 D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [hPowProd, hπ]
      ⟨fun h => hSpectrumLe ν (.of_pow (e ▸ h.pow) hNPos.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, hFirstCond, hSum⟩ := change_support_weight_bound hRepSpec u (e2 ▸ mul_mem (mul_mem hWMem m) hWidthBound) hMuEq (N := N) fun s s' h => (zpow_prod_eq_one_iff hgNeZero s s').1 (hSpectrumLe _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hNPos, (hPowProd _ _ _).trans ((zpow_prod_eq_one_iff (fun i => pow_ne_zero N (hgNeZero i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← traceData_conj_invariant hRepSpec hWidthBound hWMem w m, e2, ← funext hFirstCond, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (hU0Spec _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases BinaryField ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, hXSpec13⟩
    · rw [← eval_aeval14]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (zpow_prod_eq_one_iff hgNeZero s s').1 ((hFinOrderIff _).1 h)
    obtain ⟨h, c1, c2⟩ := hSum x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (hFinOrderIff _).2 ((zpow_prod_eq_one_iff hgNeZero s s').2 h), rfl⟩)) hXSpec13
    refine (neg_pow_three_of_tripotent ⟨_, c1.trans (hV3Spec h (chainRelated_preserves_cube_and_trace c1 hMuEq).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (tripotentPow _ z), ← hVMem, ← mul_assoc, wordPolynomial_intertwine (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← pow_mul_intertwine v2.symm, mul_assoc, hVMem, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (padicMatrixToComplex hJacobian) _ _).symm).trans (q _ _ ((hasTranslationInvariantSize.fixingSubgroup k).pow_mem fx _)
      (((a3 _ ((hasTranslationInvariantSize.fixingSubgroup k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, Invariant2 (k ⊔ k₁ ⊔ E) σ ∧ CombinedMaskIndex (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | evalEntries Q (complexPadicMatrix j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, hScaledLe, hTagCapacity, hQSpec34⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos hK1Pos hPBound.1.pos) fl.1.pos) f
      ⟨_, A q v hScaledLe hTagCapacity, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ hQSpec34⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show traceMoments R _ = traceMoments R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => pairedRowProduct τ) B
  · simpa only [traceMoments, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, ad_eq_ad_linear] using cls D _ (adLinear D.L ℂ) θ μ ad_bracket_eq_commutator h1 i
  simpa only [traceMoments, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, hRepSpec.ex] using cls D _ rep3 θ μ hRepSpec.lie h1 i

end PureShimura2.HasPairedFlagTransfer.K
