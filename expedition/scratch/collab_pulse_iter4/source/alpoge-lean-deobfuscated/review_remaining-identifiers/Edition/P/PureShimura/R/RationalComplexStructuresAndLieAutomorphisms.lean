/- Reading edition
Shows that a Lie algebra automorphism of the symplectic algebra preserving rational
complex structures and integrality is conjugation by a symplectic matrix, giving matrices
realizing arithmetic automorphisms.
-/

import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod coefficientNorm2 GramDeterminantBounds LocalUniformization)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : SymplecticIndex g → R) : MatrixFamily g R →ₗ[R] SymplecticIndex g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem exists_conjugator_of_lie_hom (φ : MatrixFamily g R →ₗ[R] MatrixFamily g R) (h1 : ∀ A, IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic (φ A))
    (h2 : ∀ A B, IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : SymplecticIndex g → R} {c : R} (hPairingOne2 : logDeriv2 e f = 1)
    (c0 : c ≠ 0) (w0 : w ≠ 0) (hw : φ (exists_lattice_matrix_factorization e e) = c • exists_lattice_matrix_factorization w w) : ∃ β : MatrixFamily g R, (∀ A, IsInfinitesimallySymplectic A → φ A * β = β * A) ∧
      (∀ u, φ (exists_lattice_matrix_factorization u u) = c • exists_lattice_matrix_factorization (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * logDeriv2 (β *ᵥ u) (β *ᵥ v) = logDeriv2 u v := by
  have hPairFENegOne : logDeriv2 f e = -1 := by rw [pairing_antisymm2, hPairingOne2]
  have hScaledMatrixZeroImp : ∀ r, c • exists_lattice_matrix_factorization r w = 0 → r = 0 := fun r h => eq_zero_of_symProd_eq_zero w0 ((smul_eq_zero.1 h).resolve_left c0)
  have hPhiMatrixAtE : ∀ A, IsInfinitesimallySymplectic A → φ (exists_lattice_matrix_factorization (A *ᵥ e) e) = c • exists_lattice_matrix_factorization (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (symProd_isInfinitesimallySymplectic e e)
    rw [bracket_symProd_eq_add a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, bracket_symProd_eq_add (h1 A a), sym_comm e, sym_comm w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have hExistsMatrixSendingE : ∀ v, ∃ A, IsInfinitesimallySymplectic A ∧ A *ᵥ e = v := fun v => ⟨-exists_lattice_matrix_factorization v f - (logDeriv2 v e / 2) • exists_lattice_matrix_factorization f f,
    (symplecticLieAlgebra g R).sub_mem ((symplecticLieAlgebra g R).neg_mem (symProd_isInfinitesimallySymplectic v f)) ((symplecticLieAlgebra g R).smul_mem _ (symProd_isInfinitesimallySymplectic f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, symProd_mulVec, symProd_mulVec, hPairFENegOne]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (symplecticLieAlgebra g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := hExistsMatrixSendingE v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : MatrixFamily g R, ∀ A, IsInfinitesimallySymplectic A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (symplecticLieAlgebra g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := hPhiMatrixAtE _ ((symplecticLieAlgebra g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, sub_left2, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (hScaledMatrixZeroImp _ this.symm)⟩
  have S1 : ∀ v, φ (exists_lattice_matrix_factorization v e) = c • exists_lattice_matrix_factorization (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := hExistsMatrixSendingE v
    rw [hPhiMatrixAtE A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (hScaledMatrixZeroImp _ (by rw [sub_left2, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : MatrixFamily g R → (SymplecticIndex g → R) → SymplecticIndex g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have hPhiMatrixExpansion : ∀ A, IsInfinitesimallySymplectic A → ∀ v, φ (exists_lattice_matrix_factorization (A *ᵥ e) v) = c • exists_lattice_matrix_factorization (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • exists_lattice_matrix_factorization (d A v) w := fun A a v => by
    have := h2 A _ a (symProd_isInfinitesimallySymplectic v e)
    rw [bracket_symProd_eq_add a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, bracket_symProd_eq_add (h1 A a), K A a, sym_comm v,
      sym_comm (β *ᵥ v)] at this
    rw [hd, sub_left2]
    linear_combination (norm := module) this
  have a : ∀ A t, IsInfinitesimallySymplectic A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => hScaledMatrixZeroImp _ (by
    have := hPhiMatrixExpansion A a v
    rw [q, mulVec_smul, symProd_smul_left, symProd_smul_left, map_smul, sym_comm e, S1, be, sym_comm w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, IsInfinitesimallySymplectic A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, exists_lattice_matrix_factorization x e *ᵥ e = logDeriv2 x e • e := fun x => by rw [symProd_mulVec, form_self_eq_zero, zero_smul, zero_add]
  have st : ∀ x F B v, IsInfinitesimallySymplectic F → F *ᵥ e = x → IsInfinitesimallySymplectic B →
      φ (exists_lattice_matrix_factorization x e) *ᵥ d B v = logDeriv2 e (B *ᵥ e) • d F v + logDeriv2 e v • d B x + logDeriv2 e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (exists_lattice_matrix_factorization x e) *ᵥ β *ᵥ v = β *ᵥ exists_lattice_matrix_factorization x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (symProd_isInfinitesimallySymplectic x e) (he x) v)
    have := a (exists_lattice_matrix_factorization x e * B - B * exists_lattice_matrix_factorization x e + logDeriv2 x e • B - logDeriv2 e (B *ᵥ e) • F) (logDeriv2 x (B *ᵥ e)) ((symplecticLieAlgebra g R).sub_mem
      ((symplecticLieAlgebra g R).add_mem (commutator_mem4 (symProd_isInfinitesimallySymplectic x e) r) ((symplecticLieAlgebra g R).smul_mem _ r)) ((symplecticLieAlgebra g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, symProd_mulVec,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (symProd_isInfinitesimallySymplectic x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, symProd_mulVec,
      b B r, pairing_antisymm2 x e] at this ⊢
    linear_combination (norm := module) this
  have hScaledPairingEq : ∀ x, c * logDeriv2 (β *ᵥ x) w = logDeriv2 x e := fun x => smul_left_injective R w0 (by
    have := K _ (symProd_isInfinitesimallySymplectic x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, symProd_mulVec, form_self_eq_zero, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, IsInfinitesimallySymplectic B → logDeriv2 w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := hExistsMatrixSendingE e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, form_self_eq_zero, hw, smul_mulVec, symProd_mulVec, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, w0] using this
  have kill : ∀ z (k : ℕ), logDeriv2 w z = 0 → φ (exists_lattice_matrix_factorization f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, symProd_mulVec, p, zero_smul, zero_add] at q
    have := congrArg (logDeriv2 (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, hScaledPairingEq, hPairFENegOne] at this
    have t : logDeriv2 (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * logDeriv2 (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := hExistsMatrixSendingE f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, hPairingOne2]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, hPairingOne2, d1]; module)
  have d3 : ∀ B, IsInfinitesimallySymplectic B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, hPairingOne2, d1]; module)
  have hDZero : ∀ B, IsInfinitesimallySymplectic B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, hPairingOne2, d2, d3 B r]; module)
  refine ⟨β, fun A a => ext_of_mulVec fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, hDZero A a], fun u => ?_,
    fun u v => smul_left_injective R w0 ?_⟩
  · obtain ⟨A, a, q⟩ := hExistsMatrixSendingE u
    have := hPhiMatrixExpansion A a u
    rwa [hDZero A a, q, ← zero_smul R w, symProd_smul_left, zero_smul, smul_zero, add_zero] at this
  · have := hDZero _ (symProd_isInfinitesimallySymplectic u e) v
    rw [hd, S1, smul_mulVec, symProd_mulVec, symProd_mulVec, mulVec_add, mulVec_smul, mulVec_smul, be, pairing_antisymm2 w, pairing_antisymm2 e, ← hScaledPairingEq v] at this
    linear_combination (norm := module) this
end

def bigQp (Y : MatrixFamily g ℚ) : Prop := IsInfinitesimallySymplectic Y ∧ ∃ τ ∈ siegelProof g, hcLe2 τ = toR Y
theorem toR_mul (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_symplecticForm : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem bigQp.outputMatrix (l1 : coefficientNorm2) {Y : MatrixFamily g ℚ} (h : bigQp Y) : Y * Y = -1 ∧ ∀ u, logDeriv2 u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨ratToReal_injective (by rw [toR_mul, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, Siegel2.extendModuli, e, ← toR_symplecticForm, ← toR_mul, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [form_apply, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem isSymplectic_quadratic_perturbation (routing_lower_bound : GramDeterminantBounds) (e : SymplecticIndex g → ℚ) (t : ℚ) : bigQp (J (Fin g) ℚ + t • (exists_lattice_matrix_factorization e e * J (Fin g) ℚ - J (Fin g) ℚ * exists_lattice_matrix_factorization e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • exists_lattice_matrix_factorization e e) := by
  refine ⟨(symplecticLieAlgebra g ℚ).add_mem ((symplecticLieAlgebra g ℚ).add_mem symplecticMatrix ((symplecticLieAlgebra g ℚ).smul_mem _ (commutator_mem4 (symProd_isInfinitesimallySymplectic e e) symplecticMatrix)))
    ((symplecticLieAlgebra g ℚ).smul_mem _ (symProd_isInfinitesimallySymplectic e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := HermitianTransfer.ComplexStructureRigidity.exists_siegel_of_complex_structure (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • exists_lattice_matrix_factorization e e * t • exists_lattice_matrix_factorization e e = 0 := by
    have := symProd_sandwich_eq_smul e 1
    rw [mul_one, one_mulVec, form_self_eq_zero, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : IsInfinitesimallySymplectic (t • exists_lattice_matrix_factorization e e) := (symplecticLieAlgebra g ℚ).smul_mem _ (symProd_isInfinitesimallySymplectic e e)
  obtain ⟨m, q, -⟩ := ((routing_lower_bound g).2.2.2 (1 + t • exists_lattice_matrix_factorization e e) (SymplecticGroup.mem_iff'.2 (by
    unfold IsInfinitesimallySymplectic at s
    rw [transpose_add, transpose_one]
    generalize t • exists_lattice_matrix_factorization e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • exists_lattice_matrix_factorization e e)) (by
    rw [← toR_mul, show (1 + t • exists_lattice_matrix_factorization e e) * (1 - t • exists_lattice_matrix_factorization e e) = 1 by
      generalize t • exists_lattice_matrix_factorization e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← toR_symplecticForm, ← toR_mul, ← toR_mul]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, symProd_sandwich_eq_smul, form_symplecticMatrix_mulVec]
  module
theorem int_of_mul_self_eq_int {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem exists_scalar_mul_integral_poly {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem tripleUltrafilter (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (φ : MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ) (h1 : ∀ A, IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic (φ A))
    (h2 : ∀ A B, IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, IsInfinitesimallySymplectic B → ∃ A, IsInfinitesimallySymplectic A ∧ φ A = B)
    (h4 : ∀ A, IsInfinitesimallySymplectic A → φ A = 0 → A = 0) (h5 : ∀ Y, bigQp Y → bigQp (φ Y)) (hLiftExists6 : ∀ A, IsInfinitesimallySymplectic A → ∃ B, φ (intToRat A) = intToRat B) :
    ∃ β : SubFamily g, ∀ A, IsInfinitesimallySymplectic A → φ A * intToRat β.1 = intToRat β.1 * A := by
  rcases isEmpty_or_nonempty (SymplecticIndex g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, hDotSelfOne⟩ : ∃ e : SymplecticIndex g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at hDotSelfOne
  obtain ⟨f, hPairingOne2⟩ := exists_pairing_eq_one e0
  have hPhiSquareZero : φ (exists_lattice_matrix_factorization e e) * φ (exists_lattice_matrix_factorization e e) = 0 := by
    have k := fun t => ((h5 _ (isSymplectic_quadratic_perturbation routing_lower_bound e t)).outputMatrix l1).1
    simp only [hDotSelfOne, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, w0⟩ : ∃ u, φ (exists_lattice_matrix_factorization e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (eq_zero_of_symProd_eq_zero e0 (h4 _ (symProd_isInfinitesimallySymplectic e e) (ext_of_mulVec fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (exists_lattice_matrix_factorization e e) = c • exists_lattice_matrix_factorization (φ (exists_lattice_matrix_factorization e e) *ᵥ u) (φ (exists_lattice_matrix_factorization e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (symProd_isInfinitesimallySymplectic u u)
    have s := symProd_isInfinitesimallySymplectic e e
    have x0 := symProd_sandwich_eq_smul e 1
    rw [mul_one, one_mulVec, form_self_eq_zero, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (commutator_mem4 s a)
    rw [show exists_lattice_matrix_factorization e e * (exists_lattice_matrix_factorization e e * A - A * exists_lattice_matrix_factorization e e) - (exists_lattice_matrix_factorization e e * A - A * exists_lattice_matrix_factorization e e) * exists_lattice_matrix_factorization e e = -(exists_lattice_matrix_factorization e e * A * exists_lattice_matrix_factorization e e + exists_lattice_matrix_factorization e e * A * exists_lattice_matrix_factorization e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, symProd_sandwich_eq_smul, h2 _ _ s a, q, bracket_symProd_eq_add (h1 _ s), sym_comm u, mul_add,
      add_mul, add_sub_add_comm, bracket_symProd_eq_add (h1 _ s), mulVec_mulVec, hPhiSquareZero, zero_mulVec, ← zero_smul ℚ u, symProd_smul_left, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : exists_lattice_matrix_factorization (φ (exists_lattice_matrix_factorization e e) *ᵥ u) (φ (exists_lattice_matrix_factorization e e) *ᵥ u) = (-2 * logDeriv2 e (A *ᵥ e)) • φ (exists_lattice_matrix_factorization e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have hScaledPairNeZero : -2 * logDeriv2 e (A *ᵥ e) ≠ 0 := fun z => w0 (eq_zero_of_symProd_eq_zero w0 (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero hScaledPairNeZero, by rw [k', inv_smul_smul₀ hScaledPairNeZero]⟩
  obtain ⟨β, hBetaCondition, hAMulNOneLeTagCapacity, hFirstIndexCardLeTwoPowT⟩ := exists_conjugator_of_lie_hom φ h1 h2 hPairingOne2 c0 w0 hw
  have cp : 0 < c := by
    have := ((h5 _ (isSymplectic_quadratic_perturbation routing_lower_bound e 0)).outputMatrix l1).2 (β *ᵥ e)
    have q := hFirstIndexCardLeTwoPowT e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, hBetaCondition _ symplecticMatrix, ← mulVec_mulVec] at this
    rw [form_symplecticMatrix_mulVec, hDotSelfOne] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have hScaledBetaSqIntegral : ∀ a : SymplecticIndex g × SymplecticIndex g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have hJMap2 : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
    have s : exists_lattice_matrix_factorization (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • intToRat (single j j 1 * J (Fin g) ℤ) := by
      rw [Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, hJMap2, exists_lattice_matrix_factorization, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [intToRat, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := hLiftExists6 (single j j 1 * J (Fin g) ℤ) (of_cast (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (intToRat _), ← s]; exact (symplecticLieAlgebra g ℚ).smul_mem _ (symProd_isInfinitesimallySymplectic _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (hAMulNOneLeTagCapacity (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [exists_lattice_matrix_factorization, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← hJMap2, ← Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [intToRat, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 hScaledBetaSqIntegral using hScaledBetaSqIntegral
  choose rho_inv_mul_rho alpha_add_three_le_two_pow_I_two using fun a a' : SymplecticIndex g × SymplecticIndex g => int_of_mul_self_eq_int (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← hScaledBetaSqIntegral, ← hScaledBetaSqIntegral]; ring)
  obtain ⟨m, y, hy⟩ := exists_scalar_mul_integral_poly fun a : SymplecticIndex g × SymplecticIndex g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : SymplecticIndex g × SymplecticIndex g, β a.1 a.2 * m a) * ∑ a : SymplecticIndex g × SymplecticIndex g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', rho_inv_mul_rho a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← alpha_add_three_le_two_pow_I_two]; ring⟩
  generalize (∑ a : SymplecticIndex g × SymplecticIndex g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • intToRat (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : MatrixFamily g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := intToRat_injective (by
    have hJMap2 : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • intToRat _ = _
    rw [Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, hJMap2, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine matrix_ext_of_dot_mul_vec fun u v => ?_
    rw [← form_apply, ← hFirstIndexCardLeTwoPowT, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show intToRat Bᵀ = (intToRat B)ᵀ from rfl, vecMul_transpose, form_apply]
    simp only [smul_eq_mul]
    ring)
  have hKEqOne : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [hKEqOne, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, hKEqOne] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using hBetaCondition A a

theorem castReal_cast_mulVec_eq_action (γ : IntGL n) (a : Vec2 n ℚ) : countable_algebraicClosure_rat (castMap2 γ *ᵥ a) = act2 γ (countable_algebraicClosure_rat a) := funext fun i => by
  simp [countable_algebraicClosure_rat, castMap2, act2, mulVec, dotProduct]
theorem termModel.isAut_unipotent_real (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π} (h : termModel D b π) {γ} (a : IsAut2 D.L D.y₀ γ) :
    ∃ β : SubFamily g, ∀ x, taggedConsistencyRows ℚ b (castMap2 γ *ᵥ x) * intToRat β.1 = intToRat β.1 * taggedConsistencyRows ℚ b x := by
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
  obtain ⟨φ, e⟩ : ∃ φ : MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ, ∀ x, φ (taggedConsistencyRows ℚ b x) = taggedConsistencyRows ℚ b (hgZero2 ℚ γ *ᵥ x) :=
    ⟨taggedConsistencyRows ℚ b ∘ₗ (hgZero2 ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => taggedConsistencyRows ℚ b (hgZero2 ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (tripleUltrafilter l1 routing_lower_bound φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.repMatrix x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.hSurj13 A s
    exact ⟨taggedConsistencyRows ℤ b (γ.1 *ᵥ x), by
      rw [castRat_basisCombination, castRat_basisCombination, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.exists_coords_of_symplectic s
  · exact e x ▸ h.repMatrix _
  · obtain ⟨y, rfl⟩ := h.exists_coords_of_symplectic s'
    rw [← h.monoElt, e, e, e, ← h.monoElt, mulVec_mulVec, cast_matrix_intertwines_ad a, mulVec_mulVec]
  · exact ⟨_, h.repMatrix (hgZero2 ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, h.basisCombination_injective ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.hcLe2 τ t, toReal_basisCombination, ← map_smul] at c
    refine ⟨e x ▸ h.repMatrix _, τ', t', ?_⟩
    rw [h.hcLe2 τ' t', c', e, toReal_basisCombination, show countable_algebraicClosure_rat (hgZero2 ℚ γ *ᵥ x) = _ from castReal_cast_mulVec_eq_action γ x, ← h.basisCombination_injective c, act2, act2, mulVec_smul, map_smul]

theorem approximate_nilpotent_ad_exp (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : ArithmeticElementsLiftToSiegel := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  exact h.isAut_unipotent_real l1 routing_lower_bound a

end PureShimura2.LinearGroup.ResidueSubspaceFamily
