import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eval_smul_of_isHomogeneous {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem norm_eval_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem norm_eq_of_perm {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem par_refl {κ : Type} (x : κ → ℂ) : Par x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem par_symm {κ : Type} {x y : κ → ℂ} (h : Par x y) : Par y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem par_trans {κ : Type} {x y z : κ → ℂ} (h : Par x y) (h' : Par y z) : Par x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem toQ_one : toQ (1 : Mat g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem act_mem (hL : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem act_mul (hL : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, toQ_mul]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem act_one (hL : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(hL g).1, show (1 : Sp g).1 = 1 from rfl, toQ_one]
  exact ((hL g).2.2.1 τ).1

private theorem act_act_inv (hL : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 (act γ⁻¹.1 τ) = τ := by
  rw [← act_mul hL _ _ hτ, mul_inv_cancel, act_one hL]

private theorem act_inv_act (hL : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ⁻¹.1 (act γ.1 τ) = τ := by
  rw [← act_mul hL _ _ hτ, inv_mul_cancel, act_one hL]

private theorem mem_stab (hL : L2) {M : ℕ} (γ : Sp g) :
    γ ∈ stab g M ↔ ∀ τ ∈ siegel g, Par (thetaNull₂ M τ) (thetaNull₂ M (act γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [act_one hL]; exact par_refl _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [act_mul hL _ _ hτ]
    exact par_trans (hy τ hτ) (hx _ (act_mem hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (act_mem hL x⁻¹ hτ)
    rw [act_act_inv hL x hτ] at h
    exact par_symm h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}

private theorem mono_scal (hM : 0 < M) (hB : Base g M c 𝒯) (hL : L2) (γ : Sp g) :
    ∃ (π : LevelCharacteristic g M ≃ LevelCharacteristic g M) (ζ : LevelCharacteristic g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ siegel g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, thetaNull₂ M (act γ.1 τ) (π i) = s * ζ i * thetaNull₂ M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem par_act (hM : 0 < M) (hB : Base g M c 𝒯) (hL : L2) (γ : Sp g) {τ₁ τ₂ : Pt g}
    (h₁ : τ₁ ∈ siegel g) (h₂ : τ₂ ∈ siegel g) (h : Par (thetaNull₂ M τ₁) (thetaNull₂ M τ₂)) :
    Par (thetaNull₂ M (act γ.1 τ₁)) (thetaNull₂ M (act γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := mono_scal hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem zero_transport (hM : 0 < M) (hB : Base g M c 𝒯) (hL : L2) (γ : Sp g)
    {f : Pt g → ℂ} (hf : f ∈ thForms (g := g) M) :
    ∃ f' ∈ thForms (g := g) M, ∀ τ ∈ siegel g, (f' τ = 0 ↔ f (act γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := mono_scal hM hB hL γ
  let q : LevelCharacteristic g M → MvPolynomial (LevelCharacteristic g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (thetaNull₂ M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : thetaNull₂ M (act γ.1 τ) = s • fun j => ζ (π.symm j) * thetaNull₂ M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have hev : eval (thetaNull₂ M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * thetaNull₂ M τ (π.symm j)) P := by
    change aeval (thetaNull₂ M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * thetaNull₂ M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (thetaNull₂ M τ) (bind₁ q P) = 0 ↔ eval (thetaNull₂ M (act γ.1 τ)) P = 0
  rw [hact, eval_smul_of_isHomogeneous hP, hev, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem holomorphicOnSiegel_eval_thetaNull (hB : Base g M c 𝒯) (P : MvPolynomial (LevelCharacteristic g M) ℂ) :
    HolomorphicOnSiegel fun τ => eval (thetaNull₂ M τ) P := by
  unfold HolomorphicOnSiegel
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.hol i)

end Base

theorem A2_holds : A2 := by
  intro g M 𝒯 hLvl
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := hLvl
  have hL := L2_holds
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (stab g M).Normal := ⟨fun n hn γ => by
    rw [mem_stab hL] at hn ⊢
    intro τ hτ
    have h₁ := act_mem hL γ⁻¹ hτ
    have h := par_act hM hB hL γ h₁ (act_mem hL n h₁) (hn _ h₁)
    rwa [act_act_inv hL γ hτ, ← act_mul hL _ _ h₁, ← act_mul hL _ _ hτ] at h⟩
  refine ⟨mem_stab hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : Sp g, ∃ p : (LevelCharacteristic g M ≃ LevelCharacteristic g M) × (LevelCharacteristic g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ siegel g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, thetaNull₂ M (act γ.1 τ) (p.1 i) = s * p.2 i * thetaNull₂ M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := mono_scal hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := LevelCharacteristic g M ≃ LevelCharacteristic g M)).prod
        (Set.Finite.pi (t := fun _ : LevelCharacteristic g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have hsame : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ stab g M := by
      intro γ δ e
      rw [mem_stab hL]
      intro τ hτ
      have h₁ := act_mem hL γ⁻¹ hτ
      obtain ⟨s, hs, es⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, et⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, thetaNull₂ M τ ((Φ δ).1 i) = s * (Φ δ).2 i * thetaNull₂ M (act γ⁻¹.1 τ) i := by
        intro i
        have h := es i
        rwa [e, act_act_inv hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, hT0⟩ := hB.chi _ (act_mem hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact hT0 (Finset.prod_eq_zero hi (by rw [et, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [act_mul hL _ _ hτ, et, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (Sp g ⧸ stab g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : Sp g ⧸ stab g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : Sp g ⧸ stab g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (hsame _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, hT0⟩ := hB.chi τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact hT0 (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ thForms M ∧ ∃ f ∈ T, ∀ τ ∈ siegel g, (f' τ = 0 ↔ f (act γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨act_mem hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (act_mem hL γ hσ)).2 ?_⟩
      rw [act_inv_act hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨act γ⁻¹.1 τ, ⟨act_mem hL _ hτ, fun f hf => ?_⟩, act_act_inv hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := zero_transport hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨act_mem hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (mem_stab hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (thetaNull₂ M (act γ.1 τ')) P = 0
      have h0' : eval (thetaNull₂ M τ') P = 0 := h0
      rw [e, eval_smul_of_isHomogeneous hP, h0', mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (act_one hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := mono_scal hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖thetaNull₂ M (act γ.1 τ)‖ = ‖s‖ * ‖thetaNull₂ M τ‖ := by
      rw [← norm_smul]
      refine norm_eq_of_perm π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨holomorphicOnSiegel_eval_thetaNull hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (thetaNull₂ M τ') P = s ^ k * eval (thetaNull₂ M τ) P
      rw [e, eval_smul_of_isHomogeneous hP]
    · exact norm_eval_le hP _

end SiegelZilberPink
