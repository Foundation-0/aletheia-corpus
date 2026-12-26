/- Reading edition
Shows that compatible sequences of integer matrices converge ℓ-adically to invertible
integral limits, transfers congruences to limits of vectors, and derives intertwining
relations for the limiting matrices.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations
import P.PureShimura.R.RationalDenominatorsAndBaseChange

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.PadicLimits
open Matrix BinaryPolynomial2 Filter Topology IntermediateField
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 intToRat)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def RationalPeriodMap (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => intMatrixToPadic l (u (d * l ^ k))) atTop (𝓝 V)
theorem RationalPeriodMap.tendsto_pow {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : RationalPeriodMap u V) :
    Tendsto (fun k => intMatrixToPadic l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem exists_padic_unit_limit {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ padicIntMatrices l ∧ V⁻¹.1 ∈ padicIntMatrices l) ∧ RationalPeriodMap u V.1 ∧ RationalPeriodMap u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := exists_padic_limit_of_compatible2 l h
  obtain ⟨V', m', a'⟩ := exists_padic_limit_of_compatible2 l h'
  have e1 : V' * V = 1 := eq_of_tendsto_congr_mod_pow (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (RationalPeriodMap.tendsto_pow a').mul (RationalPeriodMap.tendsto_pow a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem tendsto_of_congr_mod_pow {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => intMatrixToPadic l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => intMatrixToPadic l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => intMatrixToPadic l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_zero_of_pow_dvd fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem tendsto_mul_vec_of_congr {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => intMatrixToPadic l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (tendsto_zero_of_pow_dvd fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem embed2 (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * auxWidth _ a = auxWidth _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := exists_rational_approx (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← map_mul_cast2, k, map_cast_mul]⟩

variable {D : Datum2} {g : ℕ} {U U' : RationalSubspace D.n} {u : ℕ → SquareMatrix D.n ℤ} {v : ℕ → MatrixFamily g ℤ} {w : SquareMatrix D.n ℚ_[l]} {V : MatrixFamily g ℚ_[l]}
theorem hIgnore (h : RationalPeriodMap v V) {a b : MatrixFamily g ℚ} (k : Siegel2.IsRationallyIntertwined v v a b) : V * auxWidth _ a = auxWidth _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * intMatrixToPadic l A = intMatrixToPadic l B * V := eq_of_tendsto_congr_mod_pow (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.tendsto_pow.mul_const _) (by simp only [map_mul]; exact h.tendsto_pow.const_mul _) fun k => c _ (pp k)
  rw [← ratCast_intCast_eq_padicCast, ← ratCast_intCast_eq_padicCast, show height_mul2 A = _ from e1, show height_mul2 B = _ from e2, cast_smul5, cast_smul5, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem lieCenter {σ : ℂ ≃+* ℂ} {τ τ' : CoordinateFamily g} (m : Siegel2.GaloisCompatibleData σ τ τ' v) (h : RationalPeriodMap v V) (X : MatrixFamily g ℚ_[l]) :
    degree4 V * V * X = X * (degree4 V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have hMapJ : intMatrixToPadic l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => intMatrixToPadic l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, hMapJ]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.tendsto_pow).mul_const _).mul h.tendsto_pow
  have t2 := (tendsto_of_congr_mod_pow t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * intMatrixToPadic l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, hMapJ, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show degree4 V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [degree4, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem isActiveSlot (h : RationalPeriodMap u w) (c : IsModularlyIntertwined u U U') : ∀ x ∈ scalarExtensionSpan U ℚ_[l], w *ᵥ x ∈ scalarExtensionSpan U' ℚ_[l] := by
  refine intertwines_iff_on_span (P := (scalarExtensionSpan U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b b1 b2 using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (scalarExtensionSpan U' ℚ_[l])).mem_of_tendsto (tendsto_mul_vec_of_congr (h 1 one_pos) b2)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, b1 k, funext fun i => Rat.cast_intCast _⟩)
theorem padic_cast_eq_smul_rep {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {A : MatrixFamily g ℤ} {d : ℕ} {a : Vec2 D.n ℤ} (h : intToRat A = (d : ℚ) • ρ (matrixCentralizer a)) :
    intMatrixToPadic l A = (d : ℚ_[l]) • guardedPhi ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← ratCast_intCast_eq_padicCast, show height_mul2 A = _ from h, cast_smul5, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (matrixCentralizer a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, linearExtension_ratCast]
  rfl
theorem exists_valuation_lt_one (hw : RationalPeriodMap u w) (hV : RationalPeriodMap v V) {ρ ρ' : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} (c : IsModularlyIntertwined u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : MatrixFamily g ℤ), matrixCentralizer a ∈ U → matrixCentralizer b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      intToRat A = (d : ℚ) • ρ (matrixCentralizer a) → intToRat B = (d : ℚ) • ρ' (matrixCentralizer b) → Siegel2.CongruentMod N (v N * A) (B * v N)) :
    ∀ x ∈ scalarExtensionSpan U ℚ_[l], V * guardedPhi ρ _ x = guardedPhi ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := exists_uniform_denominator_multiple ρ
  obtain ⟨e', q', R'⟩ := exists_uniform_denominator_multiple ρ'
  refine intertwines_iff_on_span (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ guardedPhi ρ _) (LinearMap.mulRight _ V ∘ₗ guardedPhi ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * guardedPhi ρ _ _ = guardedPhi ρ' _ (w *ᵥ _) * V
  choose b b1 b2 using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have hDvd : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (b2 k i).mul_left _
  have t := ((((guardedPhi ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (tendsto_mul_vec_of_congr (hw d p) hDvd)).const_smul (d : ℚ_[l])).mul hV.tendsto_pow
  have := eq_of_tendsto_congr_mod_pow (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.tendsto_pow.mul_const _) (t.congr fun k => by rw [map_mul, padic_cast_eq_smul_rep (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [matrixCentralizer_nsmul]; exact U.smul_mem _ m) (by rw [matrixCentralizer_nsmul]; exact U'.smul_mem _ (b1 k)) (hDvd k) hA (hB k)
  rw [padic_cast_eq_smul_rep hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem powAct (a1 : Siegel2.NormalizedThetaGaloisExistence) (a3 : Siegel2.GaloisInverseAndCommutantTransport) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (hFlatRep : GaloisTransportOfRealizations) (hAuxGen4 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hControl5 : uniformImpliesSemisimpleData) (S : Scheme2) : BoundedFieldOfDefinition S := fun D g => by
  obtain ⟨ζ, hZeta, mk⟩ := exists_integral_galois_fixed a1 g
  obtain ⟨_, hControl5⟩ := hControl5 D g
  have := adjoin.finiteDimensional hZeta
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, hTau⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, hRe, d, p, H⟩ := hFlatRep S D g U ρ σ y y u τ τ' v un.re mu mv hTau
  obtain ⟨u', mu', hInv⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', hvPrimeMem, hvPrimeSpec⟩, en⟩ := a3 g σ τ τ' v mv
  choose V UniformBoundStatement ValuationDenominatorBound _ using fun (l : ℕ) (_ : Fact l.Prime) => exists_padic_unit_limit l mv.action_entry_compatible hvPrimeMem.action_entry_compatible hvPrimeSpec
  choose w hWidthBound periodVector3 cube_apply_eq_zero using fun (l : ℕ) (_ : Fact l.Prime) =>
    exists_padic_unit_limit l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 hInv
  have c1 := hAuxGen4 _ _ _ _ _ _ mu un.re.1
  have c2 := hAuxGen4 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_of_mem_span_baseChange (K := ℚ_[2]) (by
    have := isActiveSlot (periodVector3 2 f) hRe _ (isActiveSlot (cube_apply_eq_zero 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := embed2 (V 2 f)
  have k : ∀ b ∈ centralizerAlgebra U ρ i, (∀ l h, (V l h).1 * auxWidth _ b = auxWidth _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      auxWidth ℝ (γ.1 * b * γ⁻¹.1) * hcLe2 τ' = hcLe2 τ' * auxWidth ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', hB2, hBAux⟩ := en b ((hControl5 y U ρ τ i un).hCommute27 b m).1.symm
    rw [hγ b b' (hIgnore (ValuationDenominatorBound 2 f) hB2)]
    exact ⟨fun l h => hIgnore (ValuationDenominatorBound l h) hB2, hBAux.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨UniformBoundStatement l h, hWidthBound l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨isActiveSlot (periodVector3 l h) c1 x m, isActiveSlot (cube_apply_eq_zero l h) c2 x m⟩, exists_valuation_lt_one (periodVector3 l h) (ValuationDenominatorBound l h) hRe p H x m⟩⟩, v, mv⟩
  have e : degree4 (V 2 f)⁻¹.1 * degree4 (V 2 f).1 = 1 := by rw [← degree_mul4, Units.mul_inv, degree_basis]
  rw [cast_adjoint, cast_adjoint, ← one_mul ((V 2 f).1 * _), ← one_mul (degree4 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (degree4 (V 2 f).1),
    lieCenter mv (ValuationDenominatorBound 2 f), ← mul_assoc (degree4 (V 2 f).1), adjoint_intertwine ((k b m).1 2 f) rfl rfl, mul_assoc]

end PureShimura2.HasPermutationExpansion.PadicLimits
