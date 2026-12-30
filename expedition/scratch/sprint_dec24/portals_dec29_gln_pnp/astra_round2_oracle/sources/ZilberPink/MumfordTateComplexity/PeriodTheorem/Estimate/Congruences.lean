import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Casts

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem cong_iff {N : ℤ} {x y : Matrix ι ι ℤ} : Cong N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem cong_mul {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : Cong N (v * x) (y * v)) (h' : Cong N (u * y) (z * u)) :
    Cong N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := cong_iff.1 h
  obtain ⟨m', h'⟩ := cong_iff.1 h'
  refine cong_iff.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem dual_closure {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * zq a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * zq a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [zq]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [intMatrixToRat_add, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [intMatrixToRat_neg, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem intMatrixToRat_single (i j : ι) : zq (single i j 1) = single i j 1 := by
  ext a b
  simp [zq, single]

theorem dn_of {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : TraceProjectorDenominator (U : Set (Matrix ι ι ℚ)) q) (R0 : 0 < R)
    (H : ∀ x, zq x ∈ U → (∀ y, zq y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    TraceProjectorDenominator (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨R0, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_zq, trace_zq, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : zq (of m) = ((R : ℚ) / q) • zq B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [zq, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • zq A = ((R : ℚ) / q) • (q : ℚ) • zq A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem small_of {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (m2 : ∀ x ∈ C, pr x = x)
    (m4 : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : Small (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← m2 x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (m4 i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem e5 (c0 : C0) (z1 : Z1) (z2 : Z2) (lN : TraceDivisibilityBound) (e2 : E2) (e3 : E3) (e4 : E4) : E5 := by
  intro ι _ _
  obtain ⟨a1, z1⟩ := z1 ι
  obtain ⟨a2, z2⟩ := z2 ι
  obtain ⟨c, lN⟩ := lN ι
  obtain ⟨a3, e3⟩ := e3 ι
  obtain ⟨a4, e4⟩ := e4 ι
  refine ⟨(a3 + a4 + 2) * a2 + (c.factorial + (a3 + (a3 + a4 + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE X0 hJ pf mt dn G
  obtain ⟨C, env⟩ := e2 ι E J T.pol
  obtain ⟨pr, e, e0, m1, m2, m3, m4, m5, m6⟩ := e4 E J X C T.pol hE X0 hJ env
  have q0 := dn.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    NormMod (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ CommEnd J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE X0 hJ env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N N0 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, cu, u1, u2⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.pol.uni cu).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N N0).1 _ p cu, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hv | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hv
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => cong_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := u2 y hy
        exact ⟨z, hz, cong_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3 e4 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • zq l))ᵀ * zq E * zq a).trace = z := fun l r rq hl => dual_closure fun a ha => by
    have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos rq q0).ne'
    have rq' : (r : ℤ) ∣ q := by exact_mod_cast rq
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (zq a) = zq b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := m6 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((rq'.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := m5 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, cast_smul_compat, cast_smul_compat, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact rq'.mul_right _
    refine ⟨z, ?_⟩
    rw [m3, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (zq l)ᵀ = zq lᵀ from rfl,
      ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_zq, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (zq x * pr (zq y)).trace = r * z := fun x r rq hx y => by
    have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos rq q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r rq fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [m3, m2 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (zq (-(x * E))ᵀ)ᵀ = zq (-(x * E))ᵀᵀ from rfl, ← intMatrixToRat_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have η0 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have pX : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 pX hδ ⊢
  have sC := small_of (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a4)) δ0 m1 m2 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((m4 i j a b).trans (pow_le_pow_left₀ (by linarith) pX _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [intMatrixToRat_single, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have pY : ∀ n, (p ^ (a3 + a4) + 2) ^ n ≤ p ^ ((a3 + a4 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a4) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, dC, hN⟩ := (z1 _ _ (by positivity) sC).2 env.nd
  have N0 := dC.1
  refine ⟨(z2 _ (by positivity)).1 _ _ ((pY a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, dn_of (U := 𝔫.toSubmodule) dn (by positivity)
      (lN 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r rq x hx h i j => ?_), ?_⟩
  · rw [env.cen]
    exact ((z2 _ (by positivity)).2.2 _ ⊥ sC fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := dC.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r rq h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, intMatrixToRat_single, trace_single_mul, sub_eq_zero] at this
    rw [m2 _ hB, trace_mul_comm, ← this] at hz
    simp only [zq, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow p2 _) (mul_le_mul hδ (hN.trans (pY a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MumfordTateComplexity
