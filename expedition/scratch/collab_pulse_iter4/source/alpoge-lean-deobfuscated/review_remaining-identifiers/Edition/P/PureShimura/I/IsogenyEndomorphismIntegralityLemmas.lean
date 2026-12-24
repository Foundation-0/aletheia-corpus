/- Reading edition
Proves composition and identity rules for isogeny actions, adjoint compatibility,
integrality from powers, adelic inverses, and combines congruence, denominator and degree
estimates into a Frobenius level bound.
-/

import P.PureShimura.A.AdelicMatrixCongruencesAwayFromP

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2)
variable {D : Datum2} {p n : ℕ}
theorem rational_action_mul (α β : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : normProduct.translateWitt (α * β) y = normProduct.translateWitt α (normProduct.translateWitt β y) := by
  unfold normProduct.translateWitt
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem rational_action_one (y : Vec2 D.n ℝ) : normProduct.translateWitt (1 : SquareMatrix D.n ℚ) y = y := by
  unfold normProduct.translateWitt
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem hom_one : D.Hom D 1 := ⟨fun x => by simp, fun y h => show normProduct.translateWitt 1 y ∈ D.X by rwa [rational_action_one]⟩
theorem hom_mul {α β : SquareMatrix D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show normProduct.translateWitt (α * β) y ∈ D.X by rw [rational_action_mul]; exact a.2 _ (b.2 y h)⟩
theorem absoluteHeight_self : normProduct.IsBoundedIsogeny D D 1 1 := ⟨one_pos, hom_one, 1, hom_one, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem ad_mulVec_of_hom {α : SquareMatrix D.n ℚ} (a : D.Hom D α) (x z : Vec2 D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem map_real_span_mem (β : SquareMatrix D.n ℚ) {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} (h : y ∈ project2 U) : normProduct.translateWitt β y ∈ project2 (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (project2 (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : SquareMatrix D.n ℚ} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ}
theorem isAdmissibleTorusPoint.map (h : isAdmissibleTorusPoint D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    isAdmissibleTorusPoint D (𝔱.map β.mulVecLin) (normProduct.translateWitt β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, map_real_span_mem β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (ad_mulVec_of_hom b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (ad_mulVec_of_hom b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := ad_mulVec_of_hom b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem isFixedTorusConjugate.map (h : isFixedTorusConjugate D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    isFixedTorusConjugate D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨hom_mul (hom_mul b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem isFixedTorusConjugate.mul (h : isFixedTorusConjugate D 𝔱 δ) (h' : isFixedTorusConjugate D 𝔱 δ') : isFixedTorusConjugate D 𝔱 (δ * δ') := ⟨hom_mul h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem isFixedTorusConjugate.pow (h : isFixedTorusConjugate D 𝔱 δ) (k : ℕ) : isFixedTorusConjugate D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨hom_one, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def powAct {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem isIntegral_of_pow {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem Lower2.mul {N : ℕ} {γ : SquareMatrix n ℚ} (h : Lower2 N γ) {k : ℕ} (hk : 0 < k) : Lower2 (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : SquareMatrix n ℤ, queryKey ((k : ℤ) • A) = (k : ℚ) • queryKey A := fun A => Matrix.ext fun i j => by
    simp only [queryKey, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem exists_int_eq_prime_smul_of_limit (hp : p.Prime) {N E : ℕ} {γ : SquareMatrix n ℚ} {A : SquareMatrix n ℤ} (h0 : 0 < N) (a : queryKey A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : PrimesAwayFromP p, densityProperty q 1 (auxWidth p γ)) : ∃ B, queryKey B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      not_dvd_den_of_norm_le_one (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [queryKey, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem adelic_map_inv_eq {γ : SquareMatrix n ℚ} (h : γ.det ≠ 0) {a : SquareMatrix n (HasBoundedProjectiveCoords p)} (e : auxWidth p γ * a = 1) : auxWidth p γ⁻¹ = a := by
  rw [← Matrix.mul_one (auxWidth p γ⁻¹), ← e, ← Matrix.mul_assoc, ← adelic_map_mul, nonsing_inv_mul _ (Ne.isUnit h), adelic_map_one, Matrix.one_mul]

theorem frobenius_level_bound_of_estimates {C : D.ThetaFamilyData} {v : RulePiece p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : Vec2 D.n ℝ} {u : ℕ → SquareMatrix D.n ℤ} {w : ℕ → IntGL D.n}
    {γ γ' a w' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {δ₀ : SquareMatrix D.n ℚ} (hr : logT p (3 * r₀)) (hu : HasTaggedMatrixLimit u γ) (hw : HasTaggedMatrixLimit (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, densityProperty q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, densityProperty q 1 a) (m : isAdmissibleTorusPoint D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ alpha_coroot p z = w' *ᵥ alpha_coroot p z) (i₀ : isFixedTorusConjugate D 𝔱 δ₀) (n₀ : Lower2 N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), isFixedTorusConjugate D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, Lower2 (d * N) δ)
    (i : isFixedTorusConjugate D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (hConjEq7 : w' * auxWidth p (δ ^ F) = γ ^ (c * F) * w')
    (e3 : ∀ q : PrimesAwayFromP p, q.1.1 ∣ 3 * r₀ → (w' * auxWidth p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, logT p M → w M ∈ D.level2 3 ∧ Transfer4.ForwardStep C v E M y (act2 (w M) x) ∧ Transfer4.ForwardStep C v E M (act2 (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : SourceHypotheses.shareChannel C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : SquareMatrix D.n ℚ) (q : PrimesAwayFromP p), logT p M → (w' * auxWidth p z).map (· q) = (γ ^ k * w').map (· q) →
      densityProperty q 1 (auxWidth p z) ∧ densityProperty q ‖(M : ℚ_[q.1.1])‖ (auxWidth p (queryKey (w M).1 * z) - auxWidth p (queryKey (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : densityProperty q ‖(M : ℚ_[q.1.1])‖ (w' * auxWidth p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : densityProperty q 1 (auxWidth p z) := by
      rw [← Matrix.one_mul (auxWidth p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).densityOne_mul (h0.entry_bound_one_of_close (norm_natCast_le_one5 q M) ((hu.int.pow k).densityOne_mul hw.int))
    have h2 := congruentMod_iff_entry_bounds.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [castIntMatrix_mul, int_matrix_cast_pow, adelic_map_mul, adelic_map_mul, adelic_map_pow]
    exact ((h2.computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (int_matrix_entries_norm_le_one _) h1).trans h0).trans
      (((congruentMod_iff_entry_bounds.1 (hu M l.1 l.2.2) q).pow7 (norm_nonneg _) (int_matrix_entries_norm_le_one _) hu.int k).computable_nat_mul h2 (norm_nonneg _)
        ((int_matrix_entries_norm_le_one _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => eqv_of_congr l.1 (congruentMod_iff_entry_bounds.2 fun q => (key M _ _ q l (by rw [hConjEq7])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact sameValueAt_of_congr l.1 l.2.2 (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 (hw M l.1 l.2.2) q).trans
      ((congruentMod_iff_entry_bounds.1 (hw M' l'.1 l'.2.2) q).mono (norm_natCast_le_of_dvd q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := exists_int_eq_prime_smul_of_limit hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [hConjEq7])).1
    obtain ⟨B', hB'⟩ := exists_int_eq_prime_smul_of_limit hp h2 hB h4 fun q => by
      rw [adelic_map_inv_eq h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, hConjEq7, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).densityOne_mul ((hγ q).pow _)).densityOne_mul hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : logT p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := exists_int_matrix_of_local_bound {q : PrimesAwayFromP p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => adelic_map_sub _ _ ▸ (key _ c δ q l (e3 q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : SquareMatrix D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * auxWidth p (queryKey Z)) = w' * auxWidth p (queryKey Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine sameValueAt_of_congr (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (congruentMod_iff_entry_bounds.2 fun q => ?_) k k
    have h2 := (congruentMod_iff_entry_bounds.1 (hw M l.1 l.2.2) q).computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (int_matrix_entries_norm_le_one _) (int_matrix_entries_norm_le_one Z)
    rw [castIntMatrix_mul, castIntMatrix_mul, adelic_map_mul, adelic_map_mul]
    exact ((congruentMod_iff_entry_bounds.1 (hu M l.1 l.2.2) q).computable_nat_mul h2 (norm_nonneg _) (int_matrix_entries_norm_le_one _) (hw.int.densityOne_mul (int_matrix_entries_norm_le_one Z))).trans (h1.symm ▸ h2.symm)

end PureShimura2.LatticeModel
