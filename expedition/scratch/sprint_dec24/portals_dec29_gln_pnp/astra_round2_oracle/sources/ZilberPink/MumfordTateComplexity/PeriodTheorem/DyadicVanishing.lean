import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma expChar_intCast (z : ℤ) : ee z = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma expTwoPiI_pow (t : ℝ) (q : ℕ) : ee t ^ q = ee (q * t) := by
  rw [ee, ee, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_expTwoPiI₇ (t : ℝ) : ‖ee t‖ = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma normSq_smul₂ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    nsq E J (c • x) = c ^ 2 * nsq E J x := by
  simp only [nsq, om, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma Tr_fr_eq (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ Tr E (fr N a) θ (fr N b) = ζ * θ (fr N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, fr N c = (1 / (N : ℝ)) • zv c := by
    intro c; funext i; simp only [fr, zv, Pi.smul_apply, smul_eq_mul]; ring
  have hint : zv a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ zv b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [zv, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : om E (fr N a) (fr N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [om, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨ee (om E (fr N a) (fr N b) / 2), ?_, ?_⟩
  · rw [expTwoPiI_pow, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, expChar_intCast]
  · rw [Tr, add_comm (fr N b)]
    congr 2
    funext i
    simp only [fr, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma norm_Tr_le {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : Dom k θ η) (y x : ι → ℝ) : ‖Tr E y θ x‖ ≤ Real.exp η := by
  rw [Tr, norm_mul, norm_expTwoPiI₇, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma isIntegral_Tr_fr {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : Dom k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (Tr E (fr N a) θ (fr N b)) := by
  obtain ⟨ζ, hζ, he⟩ := Tr_fr_eq E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma norm_conj_Tr_fr_le {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : Dom k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (Tr E (fr N a) θ (fr N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := Tr_fr_eq E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrank_le_mul_card (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (hkK : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict hkK
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv hkK).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict hkK x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma norm_sum_Tr_le (hA1 : A1) (hA3 : A3) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (hTh : IsNormalThetaFunction E J θ) (hD : Dom k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < nsq E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * Tr E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * Tr E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * nsq E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, hTr, hsum⟩ := hA1 ι E J
  have hf : Hol E J fun x => ∑ i, ξ i * Tr E (Y i) θ x :=
    hsum r ξ (fun i => Tr E (Y i) θ) fun i => hTr (Y i) θ hTh.hol
  have hβ : ∀ x, ‖∑ i, ξ i * Tr E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * Tr E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * Tr E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_Tr_le hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * Tr E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * nsq E J w)) :=
        hA3 ι E J (fun x => ∑ i, ξ i * Tr E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma red_add (N : ℕ) (a b : ι → ℤ) : red N (a + b) = red N a + red N b := by
  funext i; simp [red]

omit [Fintype ι] [DecidableEq ι] in
private lemma red_zsmul (N : ℕ) (z : ℤ) (a : ι → ℤ) : red N (z • a) = z • red N a := by
  funext i; simp [red]

omit [Fintype ι] [DecidableEq ι] in
private lemma red_nsmul (N c : ℕ) (a : ι → ℤ) : red N (c • a) = c • red N a := by
  funext i; simp [red]

omit [Fintype ι] [DecidableEq ι] in
private lemma red_val (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    red N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [red]

theorem C2_of : A1 → A3 → B5 → C1 → C2a → C2b → C2c → C2 := by
  intro hA1 hA3 hB5 hC1 firstComplexityImplication secondComplexityImplication thirdComplexityCondition ι _ _ E J θ k _ η L N' M ω y hTh hD hN' hL hω hω0 hGal hM
    hy hineq n
  obtain ⟨hPhi, hshift, hdual⟩ := firstComplexityImplication ι E J θ hTh
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have hNeven : Even N := ⟨2 ^ n * M * N', by rw [hNdef]; ring⟩
  have hNR : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [hNdef]; push_cast; ring
  have hmR : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [hmdef]; push_cast; ring
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun ab : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    Phi E θ N ab.1 ab.2) ∪ {ee (1 / (2 * N ^ 2))} with hV
  have hVfin : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have hVint : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (isIntegral_Tr_fr (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [expTwoPiI_pow, h1, expChar_intCast]
      exact isIntegral_one
  obtain ⟨K, hKfd, hKgal, hkK, hVK, hext⟩ := hC1 k V hVfin hVint
  have := hKfd
  have := hKgal
  have hΦK : ∀ a b, Phi E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have heeK : ee (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, h𝒢k, h𝒢⟩ := secondComplexityImplication ι E J θ k K η N m L hΦK hTh hD hN hNeven hkK heeK hext hGal
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let redm : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => red N (m • a)
      map_zero' := by funext i; simp [red]
      map_add' := fun a b => by rw [smul_add, red_add] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map redm
  let w : ι → ZMod (2 * N ^ 2) := red N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨Phi E θ N a b, hΦK a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (red N a) (red N c) : ℂ) = Tr E (fr N a) θ (fr N c) :=
    fun a c => hPhi N hN a c
  choose b hb using fun i => hdual L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => red N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (red N c) : ℂ) = Tr E (y i) θ (fr N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [fr, Pi.smul_apply, nsmul_eq_mul]
    rw [hNR]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • zv ω
  have hω' : 0 < nsq E J ω' := by
    rw [normSq_smul₂]
    refine mul_pos (by positivity) (hTh.pol.pos _ fun h => hω0 ?_)
    funext l; simpa [zv] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * nsq E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show red N (m • ω) = 2 ^ n • red N ((2 * N') • ω)
    rw [red_nsmul, red_nsmul, smul_smul, hmdef]
    congr 1; ring
  have hdeg : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrank_le_mul_card k K hkK _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := h𝒢k σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := isIntegral_Tr_fr (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := hext σ
    rw [← hσ']
    exact norm_conj_Tr_fr_le hD hN σ' _ _
  have hgal : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have hzero : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + red N c) : ℂ) =
        ∑ i, ξ i * Tr E (fr N fun l => ((a i l).val : ℤ)) θ (fr N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, red_add, red_val, red_val]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * Tr E (fr N fun l => ((a i l).val : ℤ)) θ
        (fr N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (red N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [fr, zv, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [hNR, hmR]; field_simp
    have hbound := norm_sum_Tr_le hA1 hA3 hTh hD (fun i => fr N fun l => ((a i l).val : ℤ)) ξ
      (fr N fun l => ((q l).val : ℤ)) ω' hω' h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + red N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • red N ((2 * N') • ω) = _
      rw [red_zsmul, red_nsmul, ← natCast_zsmul, ← mul_smul]
    have hpt : fr N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        fr N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [fr, zv, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [hNR]; field_simp; ring
    rw [hq, key, hpt]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, hP₀card, hP₀⟩ := (thirdComplexityCondition ι).1 L M hM
    refine ⟨P₀.image redm, Finset.card_image_le.trans hP₀card, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (fr N (m • p)) b' hb'
    refine ⟨redm p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (red N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (red N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [fr, zv, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [hNR, hmR]; field_simp
  have hlog : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < nsq E J (zv ω) := by
      have h := hω'
      rw [normSq_smul₂] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * nsq E J (zv ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * nsq E J ((1 / M : ℝ) • zv ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, normSq_smul₂]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, hξ0, hξ⟩ := hB5 K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((thirdComplexityCondition ι).2 N hN) hdeg
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj hgal hzero hP hlog
  refine ⟨ξ, hξ0, fun j a ha => ?_⟩
  have h := hξ (redm (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : redm (M • a) + (j * M) • w = red N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show red N (m • M • a) + (j * M) • red N ((2 * N') • ω) = _
    rw [red_add]
    congr 1
    rw [red_zsmul, red_nsmul, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [fr, zv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [hNR, hmR]; field_simp; ring

end MumfordTateComplexity
