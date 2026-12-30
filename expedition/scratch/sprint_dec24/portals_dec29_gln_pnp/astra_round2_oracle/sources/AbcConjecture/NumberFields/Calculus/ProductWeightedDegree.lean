import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section arith

theorem two_le_sizeBound (k : ℕ) : 2 ≤ szC k := by
  unfold szC
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem cube_le_sizeBound (k : ℕ) : 36 * k ^ 3 ≤ szC k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have h16 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold szC
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem sizeBound_cast_pos (k : ℕ) : (0 : ℝ) < szC k := by
  have := two_le_sizeBound k
  exact_mod_cast (show 0 < szC k by omega)

theorem three_div_le {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / szC k ≤ eC k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ szC k := by exact_mod_cast cube_le_sizeBound k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hRpos := sizeBound_cast_pos k
  have hk2 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eC, div_le_div_iff₀ hRpos hk2]
  nlinarith

theorem theta_pos₂ {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < thC k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < qC k := by unfold qC; positivity
  have he : 0 < eC k := by unfold eC; positivity
  have hc : 0 < cC k s 1 := by
    unfold cC
    rw [if_neg one_ne_zero]
    positivity
  unfold thC
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem mainTowerWeight_le_one (x : Idx ι φ s k) (l : ι) : (mainTowerWeight x l : ℝ) ≤ 1 := by
  have h2 := two_le_sizeBound k
  have hx : (x.1 l : ℕ) < szC k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ szC k := max_le h2 hx.le
  simp only [mainTowerWeight, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sizeBound_cast_pos k)]
  exact_mod_cast hle

private theorem coe_templateWeight_le_one (x : Idx ι φ s k) (l : TemplateTower ι κ φ s) : (templateWeight x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact mainTowerWeight_le_one x l
  · simp [templateWeight]
  · simp [templateWeight]
  · exact mainTowerWeight_le_one x l
  · simp [templateWeight]

theorem stageWeight_inl (x : Idx ι φ s k) (i : Fin s) (l : ι) : (omT κ x i (.inl l) : ℝ) = mainTowerWeight x l := by
  have hT : (Sum.inl l : TemplateTower ι κ φ s) ∈ StageTowers κ i := by simp [StageTowers]
  simp only [omT, hT, ↓reduceIte]
  rfl

theorem stageWeight_le_indicator (x : Idx ι φ s k) (i : Fin s) (l : TemplateTower ι κ φ s) :
    (omT κ x i l : ℝ) ≤ towerIndicator (StageTowers κ i) l := by
  by_cases h : l ∈ StageTowers κ i
  · simp only [omT, towerIndicator, h, ↓reduceIte]
    exact coe_templateWeight_le_one x l
  · simp [omT, towerIndicator, h]

theorem deg_add_const {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : Mon dep) :
    deg p (fun l => τ l + c) b = deg p τ b + c * deg p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb =>
    rw [deg_add, deg_add, deg_add, ha, hb]; ring
  | single v e =>
    simp only [deg, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem mainTowerVarEmbedding_injective : Function.Injective (mainTowerVarEmbedding (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : Var (templateDepth ι κ φ n s) => u.1) h
  simp only [mainTowerVarEmbedding, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem deg_mapDomain_mainTowerVarEmbedding (ω : TemplateTower ι κ φ s → ℝ) (b : Mon (fun _ : ι => n)) :
    deg p ω (Finsupp.mapDomain (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n) b) = deg p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [Finsupp.mapDomain_add, deg_add, deg_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [deg, Finsupp.weight_single]
    rfl

theorem emb_mem_dLe {ω : TemplateTower ι κ φ s → ℝ} {γ : ℝ} {P : O (JetTheory.Kb p) (fun _ : ι => n)}
    (h : P ∈ weightedDegreeLE p _ (JetTheory.Kb p) (fun l => ω (.inl l)) γ) :
    emb (κ := κ) (φ := φ) (s := s) p n P ∈ weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) ω γ := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  change a ∈ (rename (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective mainTowerVarEmbedding_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [deg_mapDomain_mainTowerVarEmbedding]
  exact mem_dLe.1 h b hb

theorem prod_mem_dLe {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → O K dep), (∀ a, Q a ∈ weightedDegreeLE p dep K ω γ) → ∏ a, Q a ∈ weightedDegreeLE p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := dLe_mul (h 0) (prod_mem_dLe m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem c9c : C9c := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N hfit hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hfγ⟩ := hfit
  have hgam0 : 0 ≤ stageCutParameter x i := by unfold stageCutParameter; positivity
  have he3 := three_div_le hk
  have he : 0 ≤ eC k := by unfold eC; positivity
  have hfac : ∀ a, emb (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) (fun l => (omT κ x i l : ℝ)) (stageCutParameter x i) := by
    intro a
    apply emb_mem_dLe
    refine mem_dLe.2 fun b hb => ?_
    have h1 : deg p 1 b ≤ k := mem_dLe.1 (hP a).1 b hb
    have h2 : deg p τ b ≤ γ i := mem_dLe.1 (hP a).2 b hb
    have hc : 0 ≤ eC k / k + 3 / szC k := by unfold eC; positivity
    have h3 : (eC k / k + 3 / szC k) * deg p 1 b ≤ (eC k / k + 3 / szC k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h4a : eC k / k * k = eC k := by field_simp
    have h4b : 3 / (szC k : ℝ) * k = 3 * k / szC k := by ring
    have h4 : (eC k / k + 3 / szC k) * k = eC k + 3 * k / szC k := by rw [add_mul, h4a, h4b]
    have h5 := hfγ i
    have key : deg p (fun l => τ l + (eC k / k + 3 / szC k)) b ≤ stageCutParameter x i := by
      rw [deg_add_const]
      linarith
    refine (deg_mono (fun l => ?_) b).trans key
    show (omT κ x i (.inl l) : ℝ) ≤ _
    rw [stageWeight_inl]
    linarith [(hfτ l).2]
  have hprod := prod_mem_dLe m (fun a => emb (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := DiagonalLocus.dLe_of_le (stageWeight_le_indicator (κ := κ) x i) le_rfl hR
  have hmul := dLe_mul hprod hR'
  have hθ := theta_pos₂ s hk
  have hNpos : 0 < N := lt_of_lt_of_le (sizeBound_cast_pos k) hN
  have hmg := mul_le_mul_of_nonneg_right hm hgam0
  have hθN := mul_pos hθ hNpos
  refine mem_dLt.2 fun a ha => ?_
  have hd := mem_dLe.1 hmul a ha
  unfold cutLetterExponent
  nlinarith

end AbcNumberFields.BlockC
