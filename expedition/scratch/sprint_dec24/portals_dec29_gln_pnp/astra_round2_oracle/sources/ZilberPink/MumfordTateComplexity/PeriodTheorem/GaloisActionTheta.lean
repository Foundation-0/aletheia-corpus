import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex

section Basic
variable {ι : Type}

private lemma expTwoPiI_add₉ (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma norm_expTwoPiI₈ (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

private lemma expChar_intCast (z : ℤ) : ee z = 1 := by
  unfold ee
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma expChar_int_mul_eq_zpow (z : ℤ) (t : ℝ) : ee (z * t) = ee t ^ z := by
  unfold ee
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma omegaForm_add_left [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : om E (x + y) z = om E x z + om E y z := by
  simp [om, add_dotProduct]

private lemma omegaForm_add_right [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : om E x (y + z) = om E x y + om E x z := by
  simp [om, mulVec_add, dotProduct_add]

private lemma omegaForm_torsion_eq_div [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    om E (fr M x) (fr N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [om, fr, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma fr_add (N : ℕ) (x y : ι → ℤ) : fr N (x + y) = fr N x + fr N y := by
  ext i; simp [fr, add_div]

private lemma fr_half {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    fr N ((n : ℤ) • x) = fr 2 x := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [fr, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma norm_theta_add [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : IsNormalThetaFunction E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + zv d)‖ = ‖θ p‖ := by
  have h2 : ‖ee (om E (zv d) p / 2) * θ (p + zv d)‖ = ‖θ p‖ := by
    have e : ee (om E (zv d) p / 2) * θ (p + zv d) = Tr E (zv d) θ p := rfl
    rcases hθ.per d with h' | h' <;> simp [e, h']
  rwa [norm_mul, norm_expTwoPiI₈, one_mul] at h2

private lemma norm_theta_half [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : IsNormalThetaFunction E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (fr 2 a)‖ = ‖θ (fr 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : fr 2 a = fr 2 a' + zv d := by
    ext i; simp only [fr, zv, Pi.add_apply, hd i]; push_cast; ring
  rw [this, norm_theta_add hθ]

private lemma ee_div_mem_of_dvd (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : ee (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : ee (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have hq0 : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, expChar_int_mul_eq_zpow]
  exact zpow_mem hK _

private lemma norm_aut_root (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = ee (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← expChar_int_mul_eq_zpow]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, expChar_intCast]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma isUnit_cast_of_coprime {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma cast_mulVec [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma cast_val_lift (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma mulVec_injective [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma theta_half [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (fr N a)) = κ * Tr E (fr 2 e) θ (fr N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (fr 2 a)) = κ * ee (om E (fr 2 e) (fr 2 (u *ᵥ a)) / 2) * θ (fr 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [fr_half hn hN, mulVec_smul, fr_half hn hN] at h
  rw [h, Tr, fr_add]; ring

private lemma norm_kappa [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : IsNormalThetaFunction E J θ) (hne : ∃ a, θ (fr 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (fr 2 a)‖ = ‖κ‖ * ‖θ (fr 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact isUnit_cast_of_coprime hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (fr 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (fr 2 a)‖ := fun a =>
    norm_theta_half hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => mulVec_injective U hU ?_
    simpa [f] using hxy
  have hstep : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (cast_mulVec 2 u _) i, cast_val_lift]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => hstep x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := hne
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma expChar_omegaForm_torsion_div_two [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    ee (om E (fr M x) (fr N y) / 2) = ee (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [omegaForm_torsion_eq_div]; push_cast; ring_nf

private lemma inv_mem_of_finite {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, Phi E θ N a b ∈ K)

private def Fixes (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def Good (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  Fixes k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (red N (m • a)) = red N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, Fixes k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def goodMonoid :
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
      · have hτσ : Fixes k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ hτσ, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma red_mulVec (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    red N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ red N x :=
  cast_mulVec _ u x

private lemma exists_good (h0 : C0) (h2a : C2a) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : IsNormalThetaFunction E J θ)
    (hD : Dom k θ η) (hN : 0 < N) (hev : Even N) (hkK : k ≤ K) (hK : ee (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (hgal : Gal E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : Fixes k K σ) :
    ∃ v, Good E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := hev; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have hfixk : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, hkK hx⟩, hσ ⟨x, hkK hx⟩ hx]
  obtain ⟨u, hcomp, huL⟩ := hgal σ' hfixk N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.pol.uni hcomp
  obtain ⟨⟨κ, e, hc1⟩, hc2⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact isUnit_cast_of_coprime hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have hv : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (fr 2 a) = κ * ee (om E (fr 2 e) (fr 2 (u *ᵥ a)) / 2) * θ (fr 2 (u *ᵥ a + e)) :=
    fun a => by rw [← theta_half hn hN hc1, hfixk _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine norm_kappa hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, norm_expTwoPiI₈, mul_one]
  have h8 : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨ζ₀, hζ₀e⟩ : ∃ z, ee (om E (fr 2 e) (fr 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [hζ₀e] at hh₀
  have hζ₀' : ζ₀ = ee (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← hζ₀e, expChar_omegaForm_torsion_div_two]
  have hζ₀ : ζ₀ ∈ K := by rw [hζ₀']; exact ee_div_mem_of_dvd K hK hN _ _ h8
  have hne : ζ₀ * θ (fr 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro h0'; apply ha₀; rw [hh₀, mul_assoc, h0', mul_zero]
  have hκK : κ ∈ K := by
    have : κ = θ (fr 2 a₀) * (ζ₀ * θ (fr 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ hne]
    rw [this]
    exact mul_mem (hkK (hD.mem a₀)) (inv_mem (mul_mem hζ₀ (hkK (hD.mem _))))
  have hτκ : ∀ τ : K ≃ₐ[ℚ] K, Fixes k K τ → ‖(τ ⟨κ, hκK⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (fr 2 a₀), hkK (hD.mem a₀)⟩ : K) =
        ⟨κ, hκK⟩ * (⟨ζ₀, hζ₀⟩ * ⟨θ (fr 2 (u *ᵥ a₀ + e)), hkK (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (fr 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (fr 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      norm_aut_root K τ ⟨ζ₀, hζ₀⟩ 8 (by norm_num) _ hζ₀'] at this
    have h1 : ‖θ (fr 2 a₀)‖ = ‖θ (fr 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, norm_expTwoPiI₈, hκ]; ring
    have h2 : ‖θ (fr 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, hκK⟩ : K) : ℂ)‖ - 1) * ‖θ (fr 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, huL a ha, ?_⟩, fun a => ?_⟩
  · rw [hv, ← red_mulVec, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have hζa : ee (om E (fr 2 e) (fr N (u *ᵥ x)) / 2) =
      ee (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := expChar_omegaForm_torsion_div_two _ _ _ _ _
  have hζaK : ee (om E (fr 2 e) (fr N (u *ᵥ x)) / 2) ∈ K := by
    rw [hζa]; exact ee_div_mem_of_dvd K hK hN _ _ h4
  refine ⟨red N (u *ᵥ x + (n : ℤ) • e), ⟨κ, hκK⟩ * ⟨_, hζaK⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, hτκ τ hτ,
      norm_aut_root K τ _ (2 * 2 * N) (by positivity) _ hζa, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = red N (u *ᵥ y) := by
    rw [hv, red_mulVec, hy]; congr 1; exact (cast_val_lift _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h2a ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (fr N y + fr N x)) = κ * Tr E (fr 2 e) θ (fr N (u *ᵥ y) + fr N (u *ᵥ x)) := by
    rw [← fr_add, hc1, mulVec_add, fr_add]
  have R1 : fr N (u *ᵥ x + (n : ℤ) • e) = fr N (u *ᵥ x) + fr 2 e := by rw [fr_add, fr_half hn hN]
  have hP : Phi E θ N a b = ee (om E (fr N x) (fr N y) / 2) * θ (fr N y + fr N x) := by
    rw [hx, hy]; rfl
  change σ' (Phi E θ N a b) = _
  rw [hP, map_mul, hc2, L1, R1]
  simp only [Tr, omegaForm_add_left, omegaForm_add_right, add_div, expTwoPiI_add₉, add_assoc]
  ring

end Group

theorem C2b_of : C0 → C2a → C2b := by
  intro h0 h2a ι _ _ E J θ k K _ η N m L hΦ hθ hD hN hev hkK hK hlift hgal
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ goodMonoid E θ k K N m L hΦ with inv_mem' := fun hx => inv_mem_of_finite _ hx },
    fun σ hσ => exists_good E θ k K N m L hΦ h0 h2a hθ hD hN hev hkK hK hlift hgal σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end MumfordTateComplexity
