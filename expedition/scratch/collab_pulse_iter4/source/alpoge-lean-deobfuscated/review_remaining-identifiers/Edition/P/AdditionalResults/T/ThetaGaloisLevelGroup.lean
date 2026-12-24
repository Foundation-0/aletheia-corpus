/- Reading edition
Constructs a group of Galois automorphisms paired with linear maps on residues modulo 2N²
that permute level theta values up to unit scalars, combining modular compatibility and
periodicity inputs.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex

section Basic
variable {ι : Type}

private lemma expTwoPiI_add (s t : ℝ) : hIdem4 (s + t) = hIdem4 s * hIdem4 t := by
  unfold hIdem4; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma norm_expTwoPiI2 (t : ℝ) : ‖hIdem4 t‖ = 1 := by
  unfold hIdem4
  rw [Complex.norm_exp]
  simp

private lemma expTwoPiI_intCast (z : ℤ) : hIdem4 z = 1 := by
  unfold hIdem4
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma expTwoPiI_int_mul (z : ℤ) (t : ℝ) : hIdem4 (z * t) = hIdem4 t ^ z := by
  unfold hIdem4
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma pairing_add_left5 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : logDeriv2 E (x + y) z = logDeriv2 E x z + logDeriv2 E y z := by
  simp [logDeriv2, add_dotProduct]

private lemma pairing_add_right3 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : logDeriv2 E x (y + z) = logDeriv2 E x y + logDeriv2 E x z := by
  simp [logDeriv2, mulVec_add, dotProduct_add]

private lemma blockVector_scaled_eq [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    logDeriv2 E (survives M x) (survives N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [logDeriv2, survives, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma survives_add (N : ℕ) (x y : ι → ℤ) : survives N (x + y) = survives N x + survives N y := by
  ext i; simp [survives, add_div]

private lemma scaledPoint_mul_eq_half {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    survives N ((n : ℤ) • x) = survives 2 x := by
  have hNNe : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [survives, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma norm_theta_translate [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : thetaChar E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + augmentedCoords d)‖ = ‖θ p‖ := by
  have h2 : ‖hIdem4 (logDeriv2 E (augmentedCoords d) p / 2) * θ (p + augmentedCoords d)‖ = ‖θ p‖ := by
    have e : hIdem4 (logDeriv2 E (augmentedCoords d) p / 2) * θ (p + augmentedCoords d) = twistedTranslate E (augmentedCoords d) θ p := rfl
    rcases hθ.remaining_condition d with h' | h' <;> simp [e, h']
  rwa [norm_mul, norm_expTwoPiI2, one_mul] at h2

private lemma norm_theta_half_of_mod_two_eq [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : thetaChar E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (survives 2 a)‖ = ‖θ (survives 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : survives 2 a = survives 2 a' + augmentedCoords d := by
    ext i; simp only [survives, augmentedCoords, Pi.add_apply, hd i]; push_cast; ring
  rw [this, norm_theta_translate hθ]

private lemma expTwoPiI_div_mem_of_dvd (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : hIdem4 (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : hIdem4 (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have hQNeZero9 : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, expTwoPiI_int_mul]
  exact zpow_mem hK _

private lemma norm_galois_root_of_unity (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = hIdem4 (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← expTwoPiI_int_mul]
    have hQNeZero9 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, expTwoPiI_intCast]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma isUnit_zmod_of_isCoprime {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma intCast_mulVec2 [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma zmod_val_cast_eq (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma mulVec_injective_of_isUnit_det [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma galois_action_on_half_values [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (survives N a)) = κ * twistedTranslate E (survives 2 e) θ (survives N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (survives 2 a)) = κ * hIdem4 (logDeriv2 E (survives 2 e) (survives 2 (u *ᵥ a)) / 2) * θ (survives 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [scaledPoint_mul_eq_half hn hN, mulVec_smul, scaledPoint_mul_eq_half hn hN] at h
  rw [h, twistedTranslate, survives_add]; ring

private lemma norm_scalar_eq_one [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : thetaChar E J θ) (hNonzero : ∃ a, θ (survives 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (survives 2 a)‖ = ‖κ‖ * ‖θ (survives 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact isUnit_zmod_of_isCoprime hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (survives 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (survives 2 a)‖ := fun a =>
    norm_theta_half_of_mod_two_eq hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => mulVec_injective_of_isUnit_det U hU ?_
    simpa [f] using hxy
  have hGScale : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (intCast_mulVec2 2 u _) i, zmod_val_cast_eq]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => hGScale x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := hNonzero
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma expTwoPiI_pairing_scaled [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    hIdem4 (logDeriv2 E (survives M x) (survives N y) / 2) = hIdem4 (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [blockVector_scaled_eq]; push_cast; ring_nf

private lemma inv_mem_submonoid_of_finite {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, constrainedValue E θ N a b ∈ K)

private def FixesSubfield (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def Good (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  FixesSubfield k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (reduce2 N (m • a)) = reduce2 N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, FixesSubfield k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def compatibleGaloisSubmonoid :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | Good E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have hFixes : FixesSubfield k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ hFixes, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma reduce_mulVec3 (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    reduce2 N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ reduce2 N x :=
  intCast_mulVec2 _ u x

private lemma exists_galois_lift_growth (h0 : ArithmeticComputability) (hAux58 : LevelFourPeriodicVectorsFixed) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : thetaChar E J θ)
    (hD : IntegralBoundedRelation k θ η) (hN : 0 < N) (hEven4 : Even N) (hKLe21 : k ≤ K) (hK : hIdem4 (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (hLift43 : absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : FixesSubfield k K σ) :
    ∃ v, Good E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := hEven4; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have hFixesK : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, hKLe21 hx⟩, hσ ⟨x, hKLe21 hx⟩ hx]
  obtain ⟨u, hcomp, hU2⟩ := hLift43 σ' hFixesK N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.right_base_of_compatible_forms.wittVariables hcomp
  obtain ⟨⟨κ, e, hc1⟩, hCompSpec⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact isUnit_zmod_of_isCoprime hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have hV : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (survives 2 a) = κ * hIdem4 (logDeriv2 E (survives 2 e) (survives 2 (u *ᵥ a)) / 2) * θ (survives 2 (u *ᵥ a + e)) :=
    fun a => by rw [← galois_action_on_half_values hn hN hc1, hFixesK _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine norm_scalar_eq_one hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, norm_expTwoPiI2, mul_one]
  have hEightDvd : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨zVal, hZetaDef⟩ : ∃ z, hIdem4 (logDeriv2 E (survives 2 e) (survives 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [hZetaDef] at hh₀
  have hZetaEq2 : zVal = hIdem4 (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← hZetaDef, expTwoPiI_pairing_scaled]
  have hMem : zVal ∈ K := by rw [hZetaEq2]; exact expTwoPiI_div_mem_of_dvd K hK hN _ _ hEightDvd
  have hNonzero : zVal * θ (survives 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro hZero; apply ha₀; rw [hh₀, mul_assoc, hZero, mul_zero]
  have hKappaMem : κ ∈ K := by
    have : κ = θ (survives 2 a₀) * (zVal * θ (survives 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ hNonzero]
    rw [this]
    exact mul_mem (hKLe21 (hD.mem a₀)) (inv_mem (mul_mem hMem (hKLe21 (hD.mem _))))
  have hNormOne : ∀ τ : K ≃ₐ[ℚ] K, FixesSubfield k K τ → ‖(τ ⟨κ, hKappaMem⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (survives 2 a₀), hKLe21 (hD.mem a₀)⟩ : K) =
        ⟨κ, hKappaMem⟩ * (⟨zVal, hMem⟩ * ⟨θ (survives 2 (u *ᵥ a₀ + e)), hKLe21 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (survives 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (survives 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      norm_galois_root_of_unity K τ ⟨zVal, hMem⟩ 8 (by norm_num) _ hZetaEq2] at this
    have h1 : ‖θ (survives 2 a₀)‖ = ‖θ (survives 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, norm_expTwoPiI2, hκ]; ring
    have h2 : ‖θ (survives 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, hKappaMem⟩ : K) : ℂ)‖ - 1) * ‖θ (survives 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, hU2 a ha, ?_⟩, fun a => ?_⟩
  · rw [hV, ← reduce_mulVec3, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have hExpEq : hIdem4 (logDeriv2 E (survives 2 e) (survives N (u *ᵥ x)) / 2) =
      hIdem4 (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := expTwoPiI_pairing_scaled _ _ _ _ _
  have hExpMemK : hIdem4 (logDeriv2 E (survives 2 e) (survives N (u *ᵥ x)) / 2) ∈ K := by
    rw [hExpEq]; exact expTwoPiI_div_mem_of_dvd K hK hN _ _ h4
  refine ⟨reduce2 N (u *ᵥ x + (n : ℤ) • e), ⟨κ, hKappaMem⟩ * ⟨_, hExpMemK⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, hNormOne τ hτ,
      norm_galois_root_of_unity K τ _ (2 * 2 * N) (by positivity) _ hExpEq, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = reduce2 N (u *ᵥ y) := by
    rw [hV, reduce_mulVec3, hy]; congr 1; exact (zmod_val_cast_eq _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (hAux58 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (survives N y + survives N x)) = κ * twistedTranslate E (survives 2 e) θ (survives N (u *ᵥ y) + survives N (u *ᵥ x)) := by
    rw [← survives_add, hc1, mulVec_add, survives_add]
  have hShiftAdd : survives N (u *ᵥ x + (n : ℤ) • e) = survives N (u *ᵥ x) + survives 2 e := by rw [survives_add, scaledPoint_mul_eq_half hn hN]
  have hP : constrainedValue E θ N a b = hIdem4 (logDeriv2 E (survives N x) (survives N y) / 2) * θ (survives N y + survives N x) := by
    rw [hx, hy]; rfl
  change σ' (constrainedValue E θ N a b) = _
  rw [hP, map_mul, hCompSpec, L1, hShiftAdd]
  simp only [twistedTranslate, pairing_add_left5, pairing_add_right3, add_div, expTwoPiI_add, add_assoc]
  ring

end Group

theorem CoverSurjectiveFromConnected : ArithmeticComputability → LevelFourPeriodicVectorsFixed → recursive_bound_spec := by
  intro h0 hAux58 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN hEven4 hKLe21 hK hlift hLift43
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ compatibleGaloisSubmonoid E θ k K N m L hΦ with inv_mem' := fun hx => inv_mem_submonoid_of_finite _ hx },
    fun σ hσ => exists_galois_lift_growth E θ k K N m L hΦ h0 hAux58 hθ hD hN hEven4 hKLe21 hK hlift hLift43 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end ThetaMatrixArithmetic
