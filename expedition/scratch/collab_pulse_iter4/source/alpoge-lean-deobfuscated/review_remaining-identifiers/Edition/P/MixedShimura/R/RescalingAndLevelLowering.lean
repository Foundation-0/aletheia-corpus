/- Reading edition
Studies rational rescaling of the abelian coordinates of mixed Siegel points, its
interaction with group actions and coset representatives, and theta function
quasi-periodicity under integer translations.
-/

import P.MixedShimura.T.ThetaCoordinateTransport

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : ReducedFourVertexData r ℚ} {f : CoordinateFamily (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem proportional_symm4 {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem proportional_trans4 {κ : Type} {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem FiniteCoords.arithmetic_action_inv_cancel (H : FiniteCoords) {γ : SubFamily (g + r)} {T : CoordinateFamily (g + r)} (a : FixesLowVectors γ) (t : T ∈ siegelBlockMatrices g r) :
    act2 γ.1 (act2 γ⁻¹.1 T) = T ∧ act2 γ⁻¹.1 (act2 γ.1 T) = T :=
  ⟨by rw [← H.action_mul_apply3 (FixesLowVectors.inv2 a) a t, mul_inv_cancel, CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound],
    by rw [← H.action_mul_apply3 a (FixesLowVectors.inv2 a) t, inv_mul_cancel, CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound]⟩
def projectiveStabilizer (H : FiniteCoords) {κ : Type} (θ : CoordinateFamily (g + r) → κ → ℂ) : Subgroup (SubFamily (g + r)) where
  carrier := {γ | FixesLowVectors γ ∧ ∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (θ T) (θ (act2 γ.1 T))}
  one_mem' := ⟨FixesLowVectors.one2, fun T _ => by rw [CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound]; exact proportional_refl _⟩
  mul_mem' := fun a b => ⟨FixesLowVectors.mul a.1 b.1, fun T t => by
    rw [H.action_mul_apply3 b.1 a.1 t]; exact proportional_trans4 (b.2 T t) (a.2 _ (H.arithmetic_action_mem b.1 t))⟩
  inv_mem' := fun a => ⟨FixesLowVectors.inv2 a.1, fun T t => proportional_symm4 (by
    have := a.2 _ (H.arithmetic_action_mem (FixesLowVectors.inv2 a.1) t); rwa [(H.arithmetic_action_inv_cancel a.1 t).1] at this)⟩
theorem exists_finite_coset_reps_in_subgroup {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def blockScaleFactor (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def blockDilation (t : ℚ) (T : CoordinateFamily (g + r)) : CoordinateFamily (g + r) := Matrix.of fun i j => blockScaleFactor g t i * blockScaleFactor g t j * T i j
theorem complexify_smul2 {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : local_rules (t • A) = (t : ℂ) • local_rules A := by ext i j; simp [local_rules]
theorem realify_smul {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : realMatrix (t • A) = (t : ℝ) • realMatrix A := by ext i j; simp [realMatrix]
theorem rescale_pointToModel (t : ℚ) (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) :
    blockDilation t (point2 τ v s) = point2 τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [point2, e, complexify_smul2, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [blockDilation, blockScaleFactor, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem block_dilation_cancel {t u : ℚ} (h : t * u = 1) (T : CoordinateFamily (g + r)) : blockDilation t (blockDilation u T) = T := by
  have : ∀ i : Fin (g + r), blockScaleFactor g t i * blockScaleFactor g u i = 1 := fun i => by
    unfold blockScaleFactor; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [blockDilation, Matrix.of_apply]
  linear_combination (blockScaleFactor g t j * blockScaleFactor g u j * T i j) * this i + T i j * this j
theorem tailWitt_smul (t : ℚ) (μ : ReducedFourVertexData r ℚ) (S : CoordinateFamily r) : traceCharacter μ ((t : ℂ) • S) = traceCharacter (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [traceCharacter, traceCharacter, this, Matrix.mul_smul, Matrix.smul_mul]
theorem FiniteCoords.rescale_properties (H : FiniteCoords) (t : ℚ) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : blockDilation t T ∈ siegelBlockMatrices g r ∧ tau2 (blockDilation t T) = tau2 T ∧
    hSignSq (blockDilation t T) = ((t * t : ℚ) : ℂ) • hSignSq T ∧ blockDilation t T = pull (t • 1) T ∧
    ∀ S, blockDilation t (T + idempotent_combination_mul g S) = blockDilation t T + idempotent_combination_mul g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have hRealMatrixOne : local_rules (realMatrix (1 : ReducedFourVertexData r ℚ)) = 1 ∧ realMatrix (1 : ReducedFourVertexData r ℚ) = 1 := by simp [local_rules, realMatrix]
  rw [pull, rescale_pointToModel, H.tau_point_to_model hτ v hs, H.lowerUnit_pointToModel hτ v hs, H.subspaceBlock_pointToModel hτ v hs]
  refine ⟨H.mem_hom_iff_intertwines hτ _ (hs.smul _), H.tau_point_to_model hτ _ (hs.smul _), H.subspaceBlock_pointToModel hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [realify_smul, complexify_smul2, hRealMatrixOne.1, hRealMatrixOne.2]; simp [smul_smul]
  · rw [← H.point_to_model_add_corner hτ v hs, rescale_pointToModel, smul_add, H.point_to_model_add_corner hτ _ (hs.smul _)]
theorem IsBoundedFourierJacobiFunction.blockDilation (H : FiniteCoords) (t : ℚ) (h : IsBoundedFourierJacobiFunction M k μ f) : IsBoundedFourierJacobiFunction M k ((t * t) • μ) fun T => f (blockDilation t T) := by
  obtain ⟨C, p, b⟩ := h.rowSchedule
  refine ⟨h.holomorphic.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => blockScaleFactor g t i * blockScaleFactor g t j * T i j)
    (by fun_prop) fun T a => (H.rescale_properties t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.rescale_properties t a).2.2.2.2, h.idx _ (H.rescale_properties t a).1 _ (s.smul _), tailWitt_smul]
  · have := b _ (H.rescale_properties t a).1
    rwa [(H.rescale_properties t a).2.1, (H.rescale_properties t a).2.2.1, tailWitt_smul] at this
theorem FiniteCoords.rescale_action_pointToModel (H : FiniteCoords) (t : ℚ) {γ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift γ γ₀ b c) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g)
    (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r} (hs : s.IsSymm) : blockDilation t (act2 γ.1 (point2 τ v s)) = point2 (act2 γ₀.1 τ)
      (toR (intToRat γ₀.1) * ((t : ℝ) • v) + realMatrix (t • hBoxCompat b))
      (((t * t : ℚ) : ℂ) • s + local_rules (shift2 (intToRat γ₀.1) (t • hBoxCompat b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.action_on_grid_components hτ v hs d, rescale_pointToModel, smul_add, smul_add, realify_smul, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← complexify_smul2]
  congr 3
  simp only [shift2, scaledBoxBudget, realify_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem intCastVec_natSmul {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : hBoxCompat ((N : ℤ) • b) = (N : ℚ) • hBoxCompat b := by
  ext i j; simp only [hBoxCompat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem FiniteCoords.inv_dilation_arithmetic_action (H : FiniteCoords) {N : ℕ} (hPos13 : 0 < N) {γ δ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift δ γ₀ b c)
    (e : IsBlockLift γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  rw [H.rescale_action_pointToModel _ e hτ v hs, rescale_pointToModel, H.action_on_grid_components hτ _ (hs.smul _) d, intCastVec_natSmul, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem central_correction_smul (N : ℕ) (b : IsPowerProductForm g r ℤ) (c : ReducedFourVertexData r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((hBoxCompat ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    hBoxCompat ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((hBoxCompat b)ᵀ * J (Fin g) ℚ * hBoxCompat b)) := by
  simp only [intCastVec_natSmul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem FiniteCoords.lift (H : FiniteCoords) (N : ℕ) {δ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift δ γ₀ b c) :
    ∃ γ, IsBlockLift γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (CongruentMod N γ₀.1 1 → CongruentMod N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.exists_block_lift_of_integral_correction γ₀ ((N : ℤ) • b) (d.hyPolar.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))), by
      rw [central_correction_smul, Matrix.smul_apply, d.central_correction_eq_entry, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  have a : ((γ.1 (e3 g r i) (e3 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (e3 g r i) (e3 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [jacobiBlockMatrix, central_correction_smul, intCastVec_natSmul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [jacobiBlockMatrix] at b'
  simp only [matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (e3 g r i) (e3 g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (e3 g r i) (e3 g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [intToRat, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem FiniteCoords.drop (H : FiniteCoords) {N : ℕ} (hPos13 : 0 < N) {γ : SubFamily (g + r)} (p : FixesLowVectors γ) (h : CongruentMod (N * N) γ.1 1) :
    ∃ δ, FixesLowVectors δ ∧ ∀ T ∈ siegelBlockMatrices g r, blockDilation (N : ℚ)⁻¹ (act2 γ.1 T) = act2 δ.1 (blockDilation (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (e3 g r i) (e3 g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (e3 g r i) (e3 g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.exists_block_lift_of_integral_correction γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.hyPolar.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.central_correction_eq_entry i j
    rw [central_correction_smul, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.gammaValid, fun T t => H.inv_dilation_arithmetic_action hPos13 e d t⟩

def logDeriv2 (x y : SymplecticIndex g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem symplectic_pairing_eq_sum (x y : SymplecticIndex g → ℝ) : logDeriv2 x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [logDeriv2, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem symplecticPairing_antisymm (x y : SymplecticIndex g → ℝ) : logDeriv2 y x = -logDeriv2 x y := by
  rw [symplectic_pairing_eq_sum, symplectic_pairing_eq_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem theta_add_integer (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) (m : SymplecticIndex g → ℤ) : realOrder τ (y + fun i => (m i : ℝ)) =
    ex ((logDeriv2 (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * realOrder τ y := by
  unfold realOrder
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← CongruenceAndGaloisLifting.ex_add, ← mul_one (ex (_ + (_ - _))), ← CongruenceAndGaloisLifting.ex_eq_of_integer_shift (∑ j, n j * m (.inl j)), ← CongruenceAndGaloisLifting.ex_add, symplectic_pairing_eq_sum]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem fiber_bound_of_surj (hM : 0 < M) (w : SymplecticIndex g → ℤ) (x : LayeredIndex g M) : ∃ (x' : LayeredIndex g M) (ζ : ℂ), ∀ (τ : CoordinateFamily g) y,
    eval2 M τ (y + fun i => (w i : ℝ) / M) x * ex (-(logDeriv2 (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * eval2 M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : LayeredIndex g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : SymplecticIndex g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold eval2 lowerTail
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((logDeriv2 (fun i => l i) q - logDeriv2 p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, theta_add_integer, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← CongruenceAndGaloisLifting.ex_add, ← CongruenceAndGaloisLifting.ex_add, ← CongruenceAndGaloisLifting.ex_add]
  congr 2
  simp only [logDeriv2, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem tailWitt_segment_pairing (o : UpperIndex r) (β v : IsPowerProductForm g r ℝ) : traceCharacter (segmentProfile o) (local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget β v)) =
    ex (-(logDeriv2 (β *ᵥ fun j => pairIndicator o j) (v *ᵥ fun j => pairIndicator o j) : ℂ) / 2) := by
  have a : ∀ A : ReducedFourVertexData r ℝ, (fun j => (pairIndicator o j : ℂ)) ⬝ᵥ local_rules A *ᵥ (fun j => (pairIndicator o j : ℂ)) =
      ((fun j => (pairIndicator o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (pairIndicator o j : ℝ)) : ℝ) := fun A => by
    simp [local_rules, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : IsPowerProductForm g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = logDeriv2 (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [logDeriv2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [tailWitt_segmentProfile, a, scaledBoxBudget, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, symplecticPairing_antisymm]
  congr 2; simp; ring

end MixedShimura2.ProjectiveTransfer
