/- Reading edition
Establishes ℓ-adic integrality of representation images and conjugations for primes not
dividing a level, yielding integral representation structures and an inverse construction
inside a subring of matrices.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations
import P.PureShimura.M.MatrixVectorizationAndIntegralIntertwiners

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.FactorNormBound
open Matrix PureShimura2.L BinaryPolynomial2
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem cast_rat_self (x : Matrix ι ι ℚ) : auxWidth ℚ x = x := by ext; simp
theorem exists_central_inverse_in_subring {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : IsTraceDualBasisPair B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, hTraceBounds, topGram, hThreeTermRatio⟩ := d.exists_central_inv_casimir
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← hThreeTermRatio, mul_assoc, e, mul_zero]
  obtain ⟨w, hWidthBound, -, cube_apply_eq_zero⟩ := exists_inverse_on_image (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.quarterMin (K := ℂ)).domainActionMatrix t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact boundedDenom_factorial_scale ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 hThreeTermRatio, ← mul_assoc, ← sub_eq_zero.1 (c _ cube_apply_eq_zero), one_mul]
  exact ⟨w, hWidthBound, hTraceBounds, topGram, hThreeTermRatio⟩

end
theorem rep_mem_padic_matrix_of_integral (h : IntegralLevelStructure y U ρ τ i m M) (n : ¬l ∣ m) {x : Vec2 D.n ℚ_[l]} (a : x ∈ scalarExtensionSpan U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    guardedPhi ρ _ x ∈ padicIntMatrices l := by
  have := smul_mem_matrix (Subring.mem_comap.1 (inv_natCast_mem_padicSubring n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem stepFamily3 (c : HasBoundedDuplicationModel y U ρ i) {b} (m : b ∈ centralizerAlgebra U ρ i) : auxWidth ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * auxWidth _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem exists_valuation_lt_one (c : HasBoundedDuplicationModel y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ scalarExtensionSpan U ℚ_[l], ((∀ j, x j ∈ localIntegers l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    auxWidth ℚ_[l] (c.ρ' x) = (c.V l).1 * guardedPhi ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.exists_valuation_lt_one l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => mulVec_mem3 (c.int l).2.2 h, ?_⟩
  rw [(c.exists_valuation_lt_one l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (linearExtension_ratCast _ _ x).symm
theorem stabilizer_proj_eq_of_cond_indep (c : HasBoundedDuplicationModel y U ρ i) {b} (m : b ∈ centralizerAlgebra U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := ratVecEmbed_injective (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := exists_valuation_lt_one (l := 2) c p
  have : auxWidth ℚ_[2] b * guardedPhi ρ _ z = guardedPhi ρ _ z * auxWidth ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (auxWidth ℚ_[2] b) ∘ₗ guardedPhi ρ _) (g := LinearMap.mulRight _ (auxWidth ℚ_[2] b) ∘ₗ guardedPhi ρ _)
    (Set.forall_mem_image.2 fun x p => show auxWidth ℚ_[2] b * guardedPhi ρ _ _ = guardedPhi ρ _ _ * auxWidth ℚ_[2] b by
      rw [linearExtension_ratCast]
      exact (map_mul (auxWidth ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), stepFamily3 c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (auxWidth _ b), this, mul_assoc])
theorem shifted_power_root_bound (l1 : Siegel2.coefficientNorm2) (hrZeroCond : hodgeCompatibilityStatement) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    IntegralRepresentationData y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (hrZeroCond D g U ρ y τ h x e).1⟩, m⟩

theorem local_rules (l1 : Siegel2.coefficientNorm2) (hrZeroCond : hodgeCompatibilityStatement) (h : IntegralLevelStructure y U ρ τ i m M) (n : ¬l ∣ m) (c : HasBoundedDuplicationModel y U ρ i) : IntegralRepresentationData y U (localIntegers l) c.ρ' :=
  shifted_power_root_bound l1 hrZeroCond c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := exists_valuation_lt_one (l := l) c e
    show auxWidth ℚ_[l] _ ∈ padicIntMatrices l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (rep_mem_padic_matrix_of_integral h n a (b o))) (c.int l).1.2
theorem hNonneg34 (l1 : Siegel2.coefficientNorm2) (hrZeroCond : hodgeCompatibilityStatement) (h : IntegralLevelStructure y U ρ τ i m M) (n : ¬l ∣ m) : IntegralRepresentationData y U (localIntegers l) ρ := shifted_power_root_bound l1 hrZeroCond h.un.re fun x e o =>
  (congrArg (· ∈ padicIntMatrices l) (linearExtension_ratCast ρ _ x)).mp (rep_mem_padic_matrix_of_integral h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem conj_mem_localIntegers (c : HasBoundedDuplicationModel y U ρ i) {b} (e : b ∈ centralizerAlgebra U ρ i) (o : b ∈ (localIntegers l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (localIntegers l).matrix := by
  show auxWidth ℚ_[l] _ ∈ padicIntMatrices l
  rw [stepFamily3 c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem fourPermutations (a2 : Siegel2.F.GaloisTransitivity) (l1 : Siegel2.coefficientNorm2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) : QuadraticFieldExtensionBound := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨combinedFactorialBound D.n (Fintype.card (SymplecticIndex g × SymplecticIndex g)) + Fintype.card (SymplecticIndex g) ^ 2 * (Fintype.card (SymplecticIndex g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((killingMatrix2 D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h hH2 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ localIntegers l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inv_natCast_mem_padicSubring fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @cellsFromWires (SymplecticIndex g) _ _ D y U (localIntegers l) (fun c => scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2) overflow_le_bucket_capacity minLie h.un.re.1 N hH2 (inv_natCast_mem_padicSubring fun d => n (d.mul_left _))
    (mem_matrix_of_inv_den_mem _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (hNonneg34 l1 hrZeroCond h nm) (hNonneg34 l1 hrZeroCond h nm)
  obtain ⟨π, q⟩ := hf (local_rules l1 hrZeroCond h nm c₁) (local_rules l1 hrZeroCond h nm c₂)
  obtain ⟨b, b', d, bi⟩ := exists_traceDualBasisPair_mem (Γ := localIntegers l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).hNondeg36 p
  obtain ⟨w, hWidthBound, hGeodesic, cube_apply_eq_zero, hScaleLe⟩ := exists_central_inverse_in_subring d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨hQT, hQTAux, hTProp⟩ := q T
  obtain ⟨f1, f2, hFactor⟩ := mean2 d hGeodesic cube_apply_eq_zero hScaleLe c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => hFactor _ _ (hQTAux x e) (fun a o => stabilizer_proj_eq_of_cond_indep c₁ o e) fun a o => stabilizer_proj_eq_of_cond_indep c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (hTProp ψ k.1)⟩, ?_⟩
  have t : T ∈ (localIntegers l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (localIntegers l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (localIntegers l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (conj_mem_localIntegers c₂ (d.m' j).1 (bi j).1) (hQT t))
      (conj_mem_localIntegers c₁ (Subalgebra.mul_mem _ (d.m' j).2 hGeodesic) (Subring.mul_mem _ (bi j).2 hWidthBound))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end PureShimura2.HasPermutationExpansion.FactorNormBound
