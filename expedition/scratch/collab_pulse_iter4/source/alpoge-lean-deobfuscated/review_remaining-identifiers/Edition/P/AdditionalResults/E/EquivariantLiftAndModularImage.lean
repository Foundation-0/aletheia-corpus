/- Reading edition
Defines an equivariant lift of a uniformization, constructs a rational frame change
matching theta coordinates, and deduces modularity of the Galois image over a
bounded-degree field.
-/

import P.AdditionalResults.S.SiegelPeriodDescentAndProfiniteLifts
import P.AdditionalResults.C.CompatibleThetaModelsForLinearFamilies
import P.AdditionalResults.S.SymplecticLatticeEquivAndRetract
import P.AdditionalResults.T.TorsionAndRootOfUnityFields
import P.PureShimura.I.IntegralRationalMatrices

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SymplecticLift
open Matrix Torsion5 Transcendence.K Jacobian2 AbelianVarietyArithmetic Hypotheses diagonalEqualizer diagonalEqualizer.stepFiber Module
open Siegel2 (SymplecticIndex)
variable {K M : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ KernelTestBounds A e} {t : (α → ℚ) →+ Hypotheses.GeometricPoint2 A}

variable (P j v t) in
structure IsTorsionUniformization : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, CoordinateFamily.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ KernelTestBounds A e), IsNormalizedExponential (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem exists_rational_frame_change (b : TorsionUniformization A X π) (y : IsTorsionUniformization P j v t) : ∃ (T : RatCharSpace (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ remaining_condition X.Ω (withTensor a) := by
  obtain ⟨j', tr, hπ⟩ := b.hAnalytic2
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ remaining_condition X.Ω (withTensor a)) = CoordinateFamily.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ remaining_condition X.Ω (withTensor a) := fun a => by
    obtain ⟨d, d0, hd⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ remaining_condition X.Ω (withTensor a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [remaining_condition, withTensor, Transcendence.K.hcLe2, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => map_injective_of_field A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ Torsion5.intLattice _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, coordSwap_mem_lattice_iff] at this
  obtain ⟨m, hm⟩ := this
  exact cellsFromWires n _ (congrFun hm i)

theorem hasSiegelModel_of_isLevelStructure_and_torsionUniformization [NumberField K] [NumberField M] (base_input_of_profinite_integers : ProfiniteIntegerLaws) {W : Siegel2.CoordinateFamily h} {φ : Fin 8 → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)}
    (z : IsLevelStructure X π W φ l) {k : Siegel2.ThetaAndLieBounds.ComplexSubfield} (L : LatticeRepresentationData (TorsionPoints2.FixingAutomorphisms k) α) (y : IsTorsionUniformization P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : TorsionPoints2.FixingAutomorphisms k → absoluteGaloisGroup K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (hasCompatibleGaloisLift : ∀ σ, HasCompatibleGaloisLift ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      reduceMod4 N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : HasSiegelModel k L := by
  obtain ⟨T, N₀, hT⟩ := exists_rational_frame_change z.exists_model_with_given_periods y
  obtain ⟨c, θ, hSpec, lw⟩ := z.extendedGroupLaw
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, hD, hDInt⟩ := PureShimura2.HasPermutationExpansion.exists_nat_smul_is_integral (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := hDInt.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (SymplecticIndex h) ℤ, ∀ i x, intMatrixCast4 ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : intMatrixCast4 ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB hDInt
  obtain ⟨S, hS⟩ : ∃ S : Matrix (SymplecticIndex g) α ℚ, ∀ i x, co ((S * intMatrixCast4 ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact sum_symplectic_pullback_eq fun x x' => by simpa only [← symp_coordSwap, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact ratio_scalar_descends z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, periodMap_coordSwap, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (hasCompatibleGaloisLift σ)
  obtain ⟨u, mk, hu⟩ := exists_positivePowerValues_lift hSpec (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (LatticeResidues.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift base_input_of_profinite_integers mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => intCast_mul_eq_of_torsion hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (nsmul_coordSwap_mem_lattice dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : SymplecticIndex h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← mulVec_div_eq]
  rw [← hu N N.2.ne', ← mulVec_div_eq, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : Hypotheses.dim A = g) : ∃ k : Siegel2.ThetaAndLieBounds.ComplexSubfield, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : absoluteGaloisGroup K, (∀ x, e x ∈ k → γ.1 x = x) → diagonalEqualizer.stepFiber.FixingAutomorphisms A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, hK1Aux, -⟩ := FieldOfDefinitionBounds.exists_root_of_unity_field (K := K) (by norm_num) one
  have hEightNe : 8 ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A hEightNe
  obtain ⟨K₂, _, le₂, hFieldProp, hSpec2⟩ := FieldOfDefinitionBounds.exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin (d ▸ (Torsion5.geometric_divisibility_and_torsion _ A _ hEightNe).2.le)
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact hFieldProp.trans (Nat.mul_le_mul_left _ hK1Aux)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(hSpec2 ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end TorsionPoints2.P.SymplecticLift
