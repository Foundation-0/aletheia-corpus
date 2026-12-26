/- Reading edition
Collects compatibility of rational-to-adelic coercions with scaling and adjoint maps,
commutation and fixing results, minimal polynomial degree bounds, and an arithmetic
toolkit for power-bounded real quantities.
-/

import P.PureShimura.F.FrobeniusLiftAndBoundLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2 coordWeight)
variable {D : Datum2} {C : D.ThetaFamilyData} {p n : ℕ}
theorem rat_cast_int_matrix_mulVec (α β : SquareMatrix n ℚ) : normProduct.ratMatrixToComplex (α * β) = normProduct.ratMatrixToComplex α * normProduct.ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem rat_cast_single_one : normProduct.ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem complexify_natCast_smul (k : ℕ) (α : SquareMatrix n ℚ) : auxWidth p ((k : ℚ) • α) = (k : HasBoundedProjectiveCoords p) • auxWidth p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (diagonalRatCastHom p).mapMatrix k α
theorem boundedOne_iff_forall_prime {a : SquareMatrix n (HasBoundedProjectiveCoords p)} : congruentModAwayFromP 1 a 0 ↔ ∀ q, densityProperty q 1 a := by simp [congruentMod_iff_entry_bounds]
theorem ad_combinedOffset (t : Vec2 D.n ℚ) : ad D.L (HasBoundedProjectiveCoords p) (alpha_coroot p t) = auxWidth p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, alpha_coroot, auxWidth, Matrix.sum_apply]
theorem commute_of_fixes_offset {t : Vec2 D.n ℚ} {θ : SquareMatrix D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (a : Lie.isAutomorphismMatrix D.L g)
    (f : g *ᵥ alpha_coroot p t = alpha_coroot p t) : g * auxWidth p θ = auxWidth p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← ad_combinedOffset, a.2, f]
  | algebraMap r =>
    rw [show auxWidth p (algebraMap ℚ (SquareMatrix D.n ℚ) r) = scalar _ (diagonalRatCastHom p r) from diagonal_map (map_zero (diagonalRatCastHom p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show auxWidth p (x + y) = auxWidth p x + auxWidth p y from map_add (diagonalRatCastHom p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [adelic_map_mul, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem translate_eq_self_of_fixes_span {U : RationalSubspace D.n} {θ : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} (hy : y ∈ project2 U) (h : ∀ a ∈ U, θ *ᵥ a = a) : normProduct.translateWitt θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem ad_mulVec_comm_zero {a b : Vec2 D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem limit_fixes_of_congruence (hp : p.Prime) (h3 : 3 < p) {u : ℕ → SquareMatrix n ℤ} {γ : SquareMatrix n (HasBoundedProjectiveCoords p)} (hu : HasTaggedMatrixLimit u γ) {t : Vec2 n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) := by
  let Z : SquareMatrix n ℤ := .of fun i _ => t i
  have : γ * auxWidth p (queryKey Z) = auxWidth p (queryKey Z) := eq_of_congruent_all_levels hp h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => by
    refine ((congruentMod_iff_entry_bounds.1 (hu M l.1 l.2.2) q).computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (int_matrix_entries_norm_le_one _) (int_matrix_entries_norm_le_one Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine adelic_map_mul _ _ ▸ castIntMatrix_mul _ _ ▸ congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [queryKey, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem exists_int_matrix_of_coprime_smul {α : SquareMatrix n ℚ} {A : SquareMatrix n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : queryKey A = (d : ℚ) • α)
    (h : ∀ q : PrimesAwayFromP p, densityProperty q 1 (auxWidth p α)) : ∃ B, queryKey B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => not_dvd_den_of_norm_le_one (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem castIntMatrix_natCast_smul (k : ℕ) (A : SquareMatrix n ℤ) : queryKey ((k : ℤ) • A) = (k : ℚ) • queryKey A := Matrix.ext fun i j => by
  simp only [queryKey, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem Lower2.lower_mul {N N' : ℕ} {α β : SquareMatrix n ℚ} (h : Lower2 N α) (h' : Lower2 N' β) : Lower2 (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨hPos, hDetNeZero, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 hPos, det_mul α β ▸ mul_ne_zero a1 hDetNeZero, A * A', B' * B,
    by rw [castIntMatrix_mul, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [castIntMatrix_mul, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem Lower2.inv2 {N : ℕ} {α β : SquareMatrix n ℚ} (h : Lower2 N α) (e : β * α = 1) : Lower2 N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem hasDenominatorBound.pow {N : ℕ} {η : SquareMatrix n (HasBoundedProjectiveCoords p)} (h : hasDenominatorBound N η) (m : ℕ) : hasDenominatorBound (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (boundedOne_iff_forall_prime.1 h.2.2.1 q).pow m,
    boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (boundedOne_iff_forall_prime.1 h.2.2.2 q).pow m⟩
theorem absHeight_of_lower {d N : ℕ} {δ : SquareMatrix D.n ℚ} (h : normProduct.IsBoundedIsogeny D D d δ) (h' : Lower2 N δ) : normProduct.IsBoundedIsogeny D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : SquareMatrix n (HasBoundedProjectiveCoords p)} {δ : SquareMatrix n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, densityProperty q 1 a ∧ densityProperty q 1 a') (hd : d.Coprime p)
  (down2 : Lower2 d δ) (h : auxWidth p δ * a = a * η)
include e h in
theorem complexify_eq_conj : auxWidth p δ = powAct e (mul_eq_one_comm.1 e) η := by
  rw [show powAct e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd down2 h
theorem lower_of_level_bound (hη : hasDenominatorBound N η) : Lower2 N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := down2
  have k : ∀ {α : SquareMatrix n ℚ} {A z}, queryKey A = (d : ℚ) • α → auxWidth p α = a * z * a' → congruentModAwayFromP 1 ((N : HasBoundedProjectiveCoords p) • z) 0 →
      ∃ B, queryKey B = (N : ℚ) • α := fun hA e' c => exists_int_matrix_of_coprime_smul hd h0 (by rw [castIntMatrix_natCast_smul, hA, smul_comm]) fun q => by
    rw [complexify_natCast_smul, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.densityOne_mul (boundedOne_iff_forall_prime.1 c q)).densityOne_mul (ha q).2
  obtain ⟨A', hA'⟩ := k hA (complexify_eq_conj e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (adelic_map_inv_eq h1 (by
    rw [complexify_eq_conj e h]
    exact (map_mul (powAct e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem integral_of_monic_relation (hη : scaledPowersIntegral N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := down2
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : SquareMatrix n ℤ →ₗ[ℤ] SquareMatrix n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := exists_int_matrix_of_coprime_smul (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [castIntMatrix_natCast_smul, int_matrix_cast_pow, castIntMatrix_natCast_smul, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [complexify_natCast_smul, adelic_map_pow, complexify_natCast_smul, complexify_eq_conj e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (HasBoundedProjectiveCoords p), ← Nat.cast_smul_eq_nsmul (HasBoundedProjectiveCoords p)]
      exact ((ha q).1.densityOne_mul (boundedOne_iff_forall_prime.1 (h2 k) q)).densityOne_mul (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • queryKey B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd down2 in
theorem minpoly_degree_le_rational (q : PrimesAwayFromP p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : SquareMatrix n ℚ →+* SquareMatrix n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((powAct (mul_eq_one_comm.1 e) e).comp (diagonalRatCastHom p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * auxWidth p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem scaledPowersIntegral.pow {N : ℕ} {η : SquareMatrix n (HasBoundedProjectiveCoords p)} (h : scaledPowersIntegral N η) (m : ℕ) : scaledPowersIntegral (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : Environment D C p}
theorem IntegralChangeOfBasis.eventual_base_mem {P : CoordinateFamily e} {y a E} (h : IntegralChangeOfBasis P ⟨y, a, E⟩) (E' : EnvironmentMatrix e) : IntegralChangeOfBasis P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, e3, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * normProduct.ratMatrixToComplex β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, e3, rat_cast_single_one, Matrix.mul_one]⟩, a2⟩
theorem exists_conjugating_frobenius {Z : CoordinateFamily e} {η j} {𝔱 : RationalSubspace D.n} (h : Eq (Z.rightMulA η) (Z.survives j)) (z : Z.a * Z.a⁻¹ = 1) (ta : FixesCombinedOffsets Z.a 𝔱 η) :
    ∃ β, isFixedTorusConjugate D 𝔱 β ∧ auxWidth p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have e3 : auxWidth p β * Z.a = Z.a * η := (congrArg (auxWidth p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← adelic_map_mul, e1, adelic_map_one, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => adelic_vec_injective (p := p) ?_⟩, e3⟩
  have := ta x hx
  rwa [← e3, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, adelic_map_mulVec] at this
omit [Fact p.Prime] in
theorem diagonalTorsion_top {e : Loc p} {Λ ϱ} (h : e.DiagonalTorsion Λ ϱ) : e.DiagonalTorsion ⊤ ϱ :=
  ⟨G_mono2 le_top le_rfl h.1, h.2.1, fun τ a => ⟨G_mono2 le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.of_dist_le2 (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.of_nat_le {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.of_dist_le2 b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.digitIndex {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.add7 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.hNormLeR {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem log_pow_le_mul (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end PureShimura2.LatticeModel
